#!/usr/bin/env bash
#
# Move the Logos pin to a new revision and redo everything that depends on it,
# the steps CI checks, in order:
#
#   1. pick the revision: the argument, or by default the newest commit of
#      Logos's main for which Logos's CI published its proofs (build-<commit>,
#      which scripts/get-logos-proofs.sh downloads); --head takes main's head
#      whether or not it has one;
#   2. write it into the four pins (lakefile.toml, verification/lakefile.toml
#      and their lake-manifest.json, through `lake update`), and copy Logos's
#      lean-toolchain if it moved;
#   3. install/get-eo-compiler.sh: the pinned Logos, its Ethos, kairos-eoc;
#   4. install/install-cpc.sh: regenerate Kairos/Gen/ and its proofs;
#   5. lake build; lake build kairos Cpc/logos; scripts/compare-logos.sh;
#      scripts/test-kairos.sh;
#   6. unless --skip-verification: scripts/get-logos-proofs.sh, lake build in
#      verification/, and the axioms of the soundness theorems.
#
# It stops at the first step that fails, leaving the tree as that step left it
# (`git checkout -- . && git clean -fd Kairos/Gen verification/KairosVerification/Gen`
# undoes it). A failure after step 4 usually means Logos made a change that
# Kairos's hand-written code or proofs must follow.
#
#   scripts/bump-logos.sh [REV] [--head] [--skip-verification] [--commit]
#
#   REV                  a commit (or branch/tag) of cvc5/logos
#   --head               without REV: main's head, not the newest published build
#   --skip-verification  stop after step 5 (no Mathlib, no proofs)
#   --commit             commit the result: "Bump Logos to <short rev>"

set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "${root}"
repo="cvc5/logos"
url="https://github.com/${repo}"

target=""
head=false
verify=true
commit=false
while [ $# -gt 0 ]; do
  case "$1" in
    --head) head=true ;;
    --skip-verification) verify=false ;;
    --commit) commit=true ;;
    -h|--help) sed -n '2,31p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    -*) echo "unknown option: $1" >&2; exit 2 ;;
    *) [ -z "${target}" ] || { echo "one revision only" >&2; exit 2; }; target="$1" ;;
  esac
  shift
done

step() { printf '\n==> %s\n' "$*"; }

# The files the bump writes must not hold uncommitted changes of their own.
pinned_files=(lakefile.toml lake-manifest.json lean-toolchain
  verification/lakefile.toml verification/lake-manifest.json verification/lean-toolchain
  Kairos/Gen verification/KairosVerification/Gen README.md docs)
if ! git diff --quiet HEAD -- "${pinned_files[@]}"; then
  echo "error: uncommitted changes in files the bump rewrites:" >&2
  git diff --stat HEAD -- "${pinned_files[@]}" >&2
  exit 1
fi

# --- 1. the revision -------------------------------------------------------
step "[1/6] Choosing the Logos revision"
if [ -n "${target}" ]; then
  rev="$(git ls-remote "${url}" "${target}" | awk 'NR==1{print $1}')"
  # Not a ref: take it as a commit hash.
  [ -n "${rev}" ] || rev="${target}"
  [[ "${rev}" =~ ^[0-9a-f]{40}$ ]] || {
    echo "error: ${target} is neither a ref of ${repo} nor a full commit hash" >&2; exit 1; }
elif [ "${head}" = true ]; then
  rev="$(git ls-remote "${url}" refs/heads/main | awk '{print $1}')"
else
  # The newest build-<commit> pre-release, i.e. the newest commit of main whose
  # proofs Logos's CI has built.
  rev="$(curl -sSfL "https://api.github.com/repos/${repo}/releases?per_page=50" \
    | jq -r '[.[] | select(.tag_name | startswith("build-"))] | sort_by(.created_at) | last | .tag_name' \
    | sed 's/^build-//')"
  [[ "${rev}" =~ ^[0-9a-f]{40}$ ]] || {
    echo "error: found no build-<commit> release of ${repo}; pass a revision or --head" >&2; exit 1; }
  main="$(git ls-remote "${url}" refs/heads/main | awk '{print $1}')"
  [ "${rev}" = "${main}" ] || echo "    (main's head ${main:0:8} has no published build yet)"
fi
old="$(scripts/logos-rev.sh)"
echo "    ${old:0:8} -> ${rev:0:8}"
if [ "${old}" = "${rev}" ]; then
  echo "Already pinned to ${rev}; nothing to do."
  exit 0
fi
if [ "${verify}" = true ] && ! curl -sfI -o /dev/null \
    "${url}/releases/download/build-${rev}/SHA256SUMS"; then
  echo "warning: ${rev:0:8} has no published build of Logos's proofs;" >&2
  echo "         step 6 will fail (use --skip-verification, or another revision)." >&2
fi

# --- 2. the pins -----------------------------------------------------------
step "[2/6] Writing the pins"
for f in lakefile.toml verification/lakefile.toml; do
  n="$(grep -c "^rev = \"${old}\"" "${f}")"
  [ "${n}" = 1 ] || { echo "error: ${f} does not pin ${old} exactly once" >&2; exit 1; }
  sed -i "s/^rev = \"${old}\"/rev = \"${rev}\"/" "${f}"
done
# Logos's toolchain, if it moved (both of Logos's projects use the same one).
logos_tc="$(curl -sSfL "https://raw.githubusercontent.com/${repo}/${rev}/lean-toolchain")"
if [ "${logos_tc}" != "$(cat lean-toolchain)" ]; then
  echo "    toolchain: $(cat lean-toolchain) -> ${logos_tc}"
  echo "${logos_tc}" > lean-toolchain
  echo "${logos_tc}" > verification/lean-toolchain
fi
lake update Cpc
# LogosVerification brings Mathlib and the rest at the revisions Logos pins.
(cd verification && lake update LogosVerification)
[ "$(scripts/logos-rev.sh)" = "${rev}" ] || { echo "error: lake-manifest.json not updated" >&2; exit 1; }
[ "$(jq -r '.packages[] | select(.name=="LogosVerification") | .rev' verification/lake-manifest.json)" = "${rev}" ] \
  || { echo "error: verification/lake-manifest.json not updated" >&2; exit 1; }

# --- 3, 4. the compilers and Kairos/Gen/ -----------------------------------
step "[3/6] install/get-eo-compiler.sh"
bash install/get-eo-compiler.sh
step "[4/6] install/install-cpc.sh"
bash install/install-cpc.sh
python3 scripts/doc-counts.py --check
bash scripts/fork-drift.sh

# --- 5. the checker --------------------------------------------------------
step "[5/6] Building and testing the checker"
lake build
lake build kairos Cpc/logos
# Memory and time caps on running kairos and logos on proofs.
( ulimit -v 16000000; timeout 3600 scripts/compare-logos.sh )
scripts/test-kairos.sh

# --- 6. the proofs ---------------------------------------------------------
if [ "${verify}" = true ]; then
  step "[6/6] Building the proofs"
  bash scripts/get-logos-proofs.sh
  (
    cd verification
    lake build
    tmp="$(mktemp --suffix=.lean -p . BumpAxioms.XXXXXX)"
    trap 'rm -f "${tmp}"' EXIT
    cat > "${tmp}" <<'EOF'
import KairosVerification.Soundness
#print axioms Kairos.Soundness.correct___kairos_is_refutation
#print axioms Kairos.Soundness.correct___kairos_check
#print axioms Kairos.Soundness.correct___kairos_check_reference
EOF
    axioms="$(lake lean "${tmp}" 2>&1 | grep "depends on axioms")"
    echo "${axioms}"
    [ "$(echo "${axioms}" | wc -l)" -eq 3 ] \
      && ! echo "${axioms}" | grep -qv 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' \
      || { echo "error: a soundness theorem depends on a nonstandard axiom" >&2; exit 1; }
  )
else
  step "[6/6] Skipped the proofs (--skip-verification)"
fi

# --- done ------------------------------------------------------------------
if [ "${commit}" = true ]; then
  git add -A -- "${pinned_files[@]}"
  git commit -q -m "Bump Logos to ${rev:0:8}" -m "${url}/compare/${old}...${rev}"
  echo "Committed: $(git log --oneline -1)"
else
  echo
  git status --short -- "${pinned_files[@]}"
fi
echo "Logos bumped ${old:0:8} -> ${rev:0:8}."
