#!/usr/bin/env bash

set -euo pipefail

usage() {
  cat <<'USAGE'
Usage: scripts/bump-logos.sh [OPTION]... [REV]

Move the Logos pin to a new revision and regenerate the code that depends on it:

  scripts/bump-logos.sh             # the newest Logos with published proofs
  scripts/bump-logos.sh REV         # a commit, branch or tag of cvc5/logos

This updates the code only. It compiles the Eunoia compilers, which generate
that code, but no Lean: what to build next is printed at the end, and CI builds
and tests all of it. The run:

  1. picks the revision: REV, or by default the newest commit of Logos's main
     for which Logos's CI published its proofs (build-<commit>, which CI's
     verification job downloads);
  2. writes it into the four pins (lakefile.toml, verification/lakefile.toml
     and their lake-manifest.json, through `lake update`), and copies Logos's
     lean-toolchain if it moved;
  3. runs install/get-eo-compiler.sh: the pinned Logos, the Ethos that Logos
     pins (there is no separate Ethos pin), and kairos-eoc;
  4. runs install/install-cpc.sh: Kairos/Gen/, its proofs, and the counts the
     documents quote; and checks the forked files (scripts/fork-drift.sh).

Options:
  --head       without REV: main's head, whether or not it has published proofs
  --build      then build the checker (lake build; lake build kairos)
  --commit     then commit the result: "Bump Logos to <short rev>"
  -h, --help   show this message

It stops at the first step that fails, leaving the tree as that step left it;
scripts/README.md says what to do for each. To undo a run:

  git checkout -- . && git clean -fd Kairos/Gen verification/KairosVerification/Gen
USAGE
}

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "${root}"
repo="cvc5/logos"
url="https://github.com/${repo}"

target=""
head=false
build=false
commit=false
while [ $# -gt 0 ]; do
  case "$1" in
    --head) head=true ;;
    --build) build=true ;;
    --commit) commit=true ;;
    -h|--help) usage; exit 0 ;;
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
step "[1/4] Choosing the Logos revision"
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
if ! curl -sfI -o /dev/null \
    "${url}/releases/download/build-${rev}/SHA256SUMS"; then
  echo "warning: ${rev:0:8} has no published build of Logos's proofs;" >&2
  echo "         CI's verification job fails until Logos's CI publishes one." >&2
fi

# --- 2. the pins -----------------------------------------------------------
step "[2/4] Writing the pins"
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
# LogosVerification brings Mathlib and the rest at the revisions Logos pins; the
# variable keeps Mathlib's post-update hook from fetching its oleans.
(cd verification && MATHLIB_NO_CACHE_ON_UPDATE=1 lake update LogosVerification)
[ "$(scripts/logos-rev.sh)" = "${rev}" ] || { echo "error: lake-manifest.json not updated" >&2; exit 1; }
[ "$(jq -r '.packages[] | select(.name=="LogosVerification") | .rev' verification/lake-manifest.json)" = "${rev}" ] \
  || { echo "error: verification/lake-manifest.json not updated" >&2; exit 1; }
# The published build of Logos's proofs is unpacked into LogosVerification's
# checkout, so Cpc must be that checkout (see verification/lakefile.toml).
[ "$(jq -r '.packages[] | select(.name=="Cpc") | .dir' verification/lake-manifest.json)" \
    = ".lake/packages/LogosVerification/verification/.." ] \
  || { echo "error: verification/lake-manifest.json: Cpc is not LogosVerification's checkout" >&2; exit 1; }

# --- 3, 4. the compilers and Kairos/Gen/ -----------------------------------
step "[3/4] install/get-eo-compiler.sh"
bash install/get-eo-compiler.sh
step "[4/4] install/install-cpc.sh"
bash install/install-cpc.sh
bash scripts/fork-drift.sh || {
  echo "error: the Ethos files eoc/ is forked from are not as recorded in eoc/FORK_BASE" >&2
  echo "(above). Port the changes to eoc/, update eoc/FORK_BASE, then run" >&2
  echo "  install/get-eo-compiler.sh --skip-ethos && install/install-cpc.sh" >&2
  exit 1; }

# --- the options -----------------------------------------------------------
if [ "${build}" = true ]; then
  step "Building the checker"
  lake build
  lake build kairos
fi
if [ "${commit}" = true ]; then
  git add -A -- "${pinned_files[@]}"
  git commit -q -m "Bump Logos to ${rev:0:8}" -m "${url}/compare/${old}...${rev}"
fi

# --- done ------------------------------------------------------------------
step "Done. Logos bumped ${old:0:8} -> ${rev:0:8}."
if [ "${commit}" = true ]; then
  echo "Committed: $(git log --oneline -1)"
else
  git status --short -- "${pinned_files[@]}"
fi
cat <<'DONE'

Build the checker with:

  lake build && lake build kairos

Test it, against Logos's regressions and its own, with:

  lake build Cpc/logos && scripts/compare-logos.sh && scripts/test-kairos.sh

Build the proofs, on top of the ones Logos's CI published, with:

  scripts/get-logos-proofs.sh && (cd verification && lake build)

CI does all three. Where one fails, Logos usually made a change that Kairos's
hand-written code or proofs must follow: see scripts/README.md.
DONE
[ "${commit}" = true ] || echo "Review with git diff before committing."
