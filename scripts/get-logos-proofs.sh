#!/usr/bin/env bash
#
# Fetch Logos's proofs, built, for the verification project (../verification),
# so that `lake build` there does not build them again (hours of Lean).
#
# Logos's CI publishes the build of its whole proof on main as the
# pre-release build-<commit> of cvc5/logos (Logos's
# scripts/cpc-proofs-publish.sh). This script:
#   1. checks that verification/ pins the same Logos commit as the root
#      lakefile.toml,
#   2. resolves verification/'s dependencies and fetches Mathlib's cache,
#   3. downloads build-<commit>, checks it against its SHA256SUMS, and unpacks
#      it into verification/.lake/packages/LogosVerification,
#   4. checks that Lake takes Logos's proof of the checker as built.
#
# Lake takes the unpacked build as up to date only with the same Lean,
# platform, Mathlib and Logos sources: it decides by the hashes in the .trace
# files. Lean does not check an imported module's proofs again, so using this
# build trusts the Logos CI run that made it.
#
#   scripts/get-logos-proofs.sh [--no-check]

set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "${script_dir}/.." && pwd)"
verification="${root}/verification"

check=true
case "${1:-}" in
  '') ;;
  --no-check) check=false ;;
  *) echo "Usage: $0 [--no-check]" >&2; exit 2 ;;
esac

pin() {
  jq -r --arg n "$2" '.packages[] | select(.name == $n) | .rev' "$1"
}

rev="$(pin "${root}/lake-manifest.json" Cpc)"
vrev="$(pin "${verification}/lake-manifest.json" LogosVerification)"
if [ -z "${rev}" ] || [ "${rev}" = null ]; then
  echo "error: no Logos pin (Cpc) in lake-manifest.json" >&2
  exit 1
fi
if [ "${rev}" != "${vrev}" ]; then
  echo "error: verification/ pins Logos ${vrev}, the root pins ${rev}; keep them equal" >&2
  exit 1
fi

tag="build-${rev}"
base="logos-build-${rev}-$(uname -s | tr '[:upper:]' '[:lower:]')-$(uname -m).tar.zst"
url="https://github.com/cvc5/logos/releases/download/${tag}"

cd "${verification}"

# Clones the dependencies at their pinned revisions, and fetches Mathlib's
# oleans.
echo "Resolving verification/'s dependencies and fetching Mathlib's cache."
lake exe cache get

pkg="${verification}/.lake/packages/LogosVerification"
actual="$(git -C "${pkg}" rev-parse HEAD)"
if [ "${actual}" != "${rev}" ]; then
  echo "error: ${pkg} is at ${actual}, not ${rev}" >&2
  exit 1
fi

tmp="$(mktemp -d)"
trap 'rm -rf "${tmp}"' EXIT

echo "Downloading ${tag} from cvc5/logos."
if ! curl -sSfL --retry 3 -o "${tmp}/SHA256SUMS" "${url}/SHA256SUMS"; then
  echo "error: no release ${tag} of cvc5/logos: Logos's CI publishes one for each commit of main once its proof is built, and keeps the ten most recent and those of the last 30 days. Pin a Logos commit that has one." >&2
  exit 1
fi
mapfile -t parts < <(awk '{print $2}' "${tmp}/SHA256SUMS" | sed 's/^\*//' | grep -F "${base}." | LC_ALL=C sort)
if [ "${#parts[@]}" -eq 0 ]; then
  echo "error: ${tag} has no build for this platform (${base})" >&2
  exit 1
fi
for p in "${parts[@]}"; do
  curl -sSfL --retry 3 -o "${tmp}/${p}" "${url}/${p}"
done
(cd "${tmp}" && grep -F "${base}." SHA256SUMS | sha256sum -c -)

echo "Unpacking into ${pkg}."
rm -rf "${pkg}/.lake/build" "${pkg}/verification/.lake/build"
(cd "${tmp}" && cat "${parts[@]}") | zstd -q -dc | tar -xf - -C "${pkg}"

if [ "${check}" = true ]; then
  # The modules of Logos's proof that KairosVerification.Soundness imports: they must be
  # up to date as unpacked, or Lake would rebuild Logos's proofs.
  echo "Checking that Lake takes Logos's proof as built."
  if ! lake build --no-build Cpc.Proofs.Checker Cpc.Proofs.Common Cpc.Proofs.ModelEval Cpc.ApiChecks; then
    echo "error: Lake does not take the unpacked build of Logos's proof as up to date" >&2
    exit 1
  fi
fi
echo "Logos's proofs at ${rev} are in place."
