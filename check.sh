#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "$#:${1:-}" in
  0:|1:quiz) ;;
  *) echo "Usage: sh check.sh [quiz]" >&2; exit 2 ;;
esac
expected=$(sed 's/^leanprover\/lean4:v//' lean-toolchain)
version=$(lean --version)
printf '%s\n' "$version"
case "$version" in
  "Lean (version $expected,"*) ;;
  *) echo "Expected Lean $expected. Check elan and lean-toolchain." >&2; exit 1 ;;
esac

# Compile a fresh copy so an old .olean cannot supply a missing proof.
work=$(mktemp -d "${TMPDIR:-/tmp}/beyond-dean.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp lean-toolchain BeyondDean.lean Lab.lean Bonus.lean Experiments.lean Audit.lean Quiz.lean "$work/"
(
  cd "$work"
  export LEAN_PATH=.
  if [ "${1:-}" = quiz ]; then
    lean -DwarningAsError=true -o BeyondDean.olean BeyondDean.lean > build.log ||
      { cat build.log >&2; exit 1; }
    lean -DwarningAsError=true --run Quiz.lean
    exit 0
  fi
  for module in BeyondDean Lab Bonus Experiments Quiz; do
    lean -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
  lean -DwarningAsError=true Audit.lean
  echo "PASS: proofs, lab, quiz, bonus, experiments and axiom audit"
)
