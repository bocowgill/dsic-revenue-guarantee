#!/bin/sh
set -eu

project_dir=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$project_dir"

if [ "$(uname -s)" != Linux ] || ! command -v bwrap >/dev/null 2>&1; then
  echo "Sandboxed Comparator requires Linux with Bubblewrap." >&2
  exit 2
fi

prefix=$(lean --print-prefix)
for checker in con-ron nanoda_bin; do
  if [ ! -x "$prefix/bin/$checker" ]; then
    printf 'Missing bundled checker %s\n' "$checker" >&2
    exit 2
  fi
done

config=$(mktemp "${TMPDIR:-/tmp}/dsic-comparator.XXXXXXXX")
trap 'rm -f "$config"' EXIT HUP INT TERM
python3 - "$prefix" comparator.json "$config" <<'PY'
import json
import sys
from pathlib import Path

prefix, submitted, temporary = sys.argv[1:]
settings = json.loads(Path(submitted).read_text(encoding="utf-8"))
settings["external_kernels"] = {
    "con-ron": [str(Path(prefix) / "bin" / "con-ron"), "--jobs=2", "--verified"],
    "nanoda": [str(Path(prefix) / "bin" / "nanoda_bin")],
}
Path(temporary).write_text(json.dumps(settings) + "\n", encoding="utf-8")
PY
lake comparator --config "$config"
