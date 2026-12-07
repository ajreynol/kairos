#!/usr/bin/env bash
# Regressions for the kairos executable's own behavior, outside the verified
# checker: reading a reference input (test/reference/, Kairos/Reference.lean)
# and the verdict of --no-translation (test/no-translation/, KairosMain.lean).
# Each case states the exit code expected and a text the output must contain.
#
#   scripts/test-kairos.sh
#
# Needs `lake build kairos` first. Exits 1 if any case fails.
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
K="$ROOT/.lake/build/bin/kairos"
[ -x "$K" ] || { echo "missing $K: run 'lake build kairos'" >&2; exit 2; }
pass=0; fail=0

# expect <exit code> <text in output> <kairos arguments...>
expect() {
  local code="$1" text="$2"; shift 2
  local out rc
  out=$("$K" "$@" 2>&1); rc=$?
  if [ "$rc" -eq "$code" ] && [[ "$out" == *"$text"* ]]; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    echo "FAIL kairos $*: expected exit $code and \"$text\", got exit $rc:"
    echo "$out" | sed 's/^/  /'
  fi
}

# expect_ref <name> <exit code> <text>: test/reference/<name>.{smt2,cpc}
expect_ref() {
  local d="$ROOT/test/reference"
  expect "$2" "$3" --reference="$d/$1.smt2" "$d/$1.cpc"
}

# The query: exactly one, as in Ethos, and the reference ends there.
expect_ref one-query          0 correct
expect_ref no-query           1 "expected check-sat or check-sat-assuming"
expect_ref exit-before-query  1 "expected check-sat or check-sat-assuming"
expect_ref two-queries        1 "more than one check-sat"
expect_ref assert-after-query 1 "not an assertion of the reference"

# String literals are printable ASCII, as in Ethos and cvc5; others are escaped.
expect_ref string-escape      0 correct
expect_ref quoted-bool        0 correct
expect_ref string-tab         1 "printable ASCII"

# Attributes are ignored, :named included, as in Ethos: a label is not a symbol.
expect_ref named-ignored      0 correct
expect_ref named-use          1 "unknown identifier a"

# define-sort is expanded during translation; its name may not be rebound.
expect_ref define-sort          0 correct
expect_ref define-sort-bound    1 "also a sort definition"
expect_ref define-sort-declared 1 "defined as a sort"

# A reference's `let` is SMT-LIB's: parallel, so q is the outer p.
expect_ref let-parallel 0 correct
# ... but values are substituted without renaming, so, as in Ethos, a binder
# under a let may not bind a variable free in its values.
expect_ref let-no-capture          0 correct
expect_ref let-capture             1 "the let would capture it"
expect_ref let-capture-define-fun  1 "the let would capture it"

# --no-translation never reports a plain `correct`.
nt="$ROOT/test/no-translation/set-fun.cpc"
expect 2 incomplete "$nt"
expect 4 "correct (translation not checked)" --no-translation "$nt"
expect 4 "correct (translation not checked)" --no-translation "$nt"

echo "pass: $pass, fail: $fail"
[ "$fail" -eq 0 ]
