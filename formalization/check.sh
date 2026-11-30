#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 - <<'PY'
"""Build independent Lean modules in bounded batches, then re-run the audit."""
from graphlib import TopologicalSorter
from pathlib import Path
import re
import subprocess

root = Path.cwd()
order = TopologicalSorter()
seen = set()

def register(module):
    if module in seen:
        return
    seen.add(module)
    source = root / (module.replace(".", "/") + ".lean")
    deps = []
    for line in source.read_text().splitlines():
        match = re.match(r"\s*(?:public\s+)?import\s+(.+)", line)
        if match:
            for name in match[1].split("--", 1)[0].split():
                if name == "Hirsch13" or name.startswith("Hirsch13."):
                    deps.append(name)
                    register(name)
    order.add(module, *deps)

register("Hirsch13")
register("Audit")
order.prepare()
completed = 0
while order.is_active():
    ready = sorted(order.get_ready())
    for start in range(0, len(ready), 4):
        batch = ready[start:start + 4]
        print(f"[{completed}/{len(seen)}] " + ", ".join(batch), flush=True)
        subprocess.run(["lake", "build", *batch], check=True)
        order.done(*batch)
        completed += len(batch)

subprocess.run(["lake", "build"], check=True)
subprocess.run(["lake", "env", "lean", "-j1", "-DElab.async=false", "Audit.lean"], check=True)
print(f"PASS: {completed} proof and audit modules checked.", flush=True)
PY
