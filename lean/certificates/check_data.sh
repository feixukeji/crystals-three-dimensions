#!/usr/bin/env bash
# Rebuild the generated Lean modules and compare them without writing to the source tree.
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
export PYTHONDONTWRITEBYTECODE=1
out=$(mktemp -d "${TMPDIR:-/tmp}/stars.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
cd "$out"
mkdir Ground
cp "$src/table.py" .
python3 "$src/gen.py" > Ground/Tables.lean
python3 "$src/make_rows.py"
python3 "$src/pick.py"
python3 "$src/produce.py" {0..24}
python3 "$src/assemble.py" {0..24}
python3 "$src/entry.py"
files=(Ground/*.lean)
[[ ${#files[@]} -eq 54 ]]
for file in "${files[@]}"; do
  cmp "$file" "$src/../$file"
done
echo "All 54 generated modules match."
