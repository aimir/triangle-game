#!/usr/bin/env bash
# Independent check of the main theorem. See the comment at the top of `Challenge.lean`.
#
#     scripts/verify-comparator.sh [CONFIG]
#
# CONFIG is a configuration file for `lake comparator`; without it, `comparator.json` is used.
#
# `lake comparator` builds `Challenge.lean` and `Solution.lean` in a sandbox and tests that
#   1. the theorem and all definitions in its statement are the same in both,
#   2. the proof uses only the axioms that CONFIG permits,
#   3. the kernel of Lean and the two external kernels below accept the whole proof, including
#      everything that it uses from Mathlib.
# All these programs are part of the Lean version named in `lean-toolchain`. The script ends with
# "Your solution is okay!" and exit code 0 only if every test succeeds.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
source_config=$(realpath "${1:-$root/comparator.json}")
cd "$root"

for command in bwrap git lake lean python3; do
  if ! command -v "$command" >/dev/null 2>&1; then
    echo "error: $command is required (bwrap is in the package bubblewrap)" >&2
    exit 2
  fi
done

prefix=$(lean --print-prefix)
for tool in leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: the Lean version $(cat lean-toolchain) does not contain $tool" >&2
    exit 2
  fi
done

# Add the external kernels to a copy of the configuration, with the full paths of this Lean version,
# so that no other program of the same name can be used instead.
config=$(mktemp "${TMPDIR:-/tmp}/comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 -I - "$source_config" "$config" "$prefix" <<'PY'
import json
import sys

source, target, prefix = sys.argv[1:]
with open(source, encoding="utf-8") as f:
    config = json.load(f)
if "external_kernels" in config or "enable_nanoda" in config:
    sys.exit(f"error: {source} must not choose the external kernels, this script does it")
config["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
with open(target, "w", encoding="utf-8") as f:
    json.dump(config, f, indent=2)
PY

lake exe cache get
lake comparator --config "$config"
