#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -n "${GITHUB_SHA:-}" ]]; then
  test "$(git rev-parse HEAD)" = "$GITHUB_SHA"
fi
lean --version
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
for mod in Trade Budget; do
  lean -DwarningAsError=true -o "$build/$mod.olean" "$mod.lean" | tee "$build/$mod.log"
  leanchecker -v "$mod"
done
python3 - "$build" <<'PY'
import pathlib, re, sys
root = pathlib.Path(sys.argv[1])
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
expected = {'Trade.' + s for s in ['feasible_iff','common_iff','buyer_best','seller_best']}
expected.update('Trade.Budget.' + s for s in [
    'Valid.cross','Valid.cover','Valid.dominated','post_valid','possible_iff','balanced_iff','frontier'])
seen = set()
for path in root.glob('*.log'):
    for line in path.read_text().splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        if not match:
            raise SystemExit('Unexpected Lean output ' + line)
        name, deps = match.groups()
        extra = set(deps.split(', ')) - allowed
        if extra:
            raise SystemExit(f'{name} has unexpected dependencies {extra}')
        seen.add(name)
if expected != seen:
    raise SystemExit(f'Unexpected audit set {expected ^ seen}')
print(f'Checked {len(seen)} declarations')
PY
