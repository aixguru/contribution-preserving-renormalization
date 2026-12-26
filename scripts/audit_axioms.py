"""Fail closed on missing reports, new axioms or admitted proofs."""
import json, re, sys
from pathlib import Path
root = Path(__file__).resolve().parent.parent
spec = json.loads((root / 'comparator.json').read_text())
allowed = set(spec["permitted_axioms"])
log = Path(sys.argv[1]).read_text()
provenance = json.loads((root / "SOURCE_PROVENANCE.json").read_text())
targets = list(dict.fromkeys(spec["theorem_names"] + provenance["selected_definition_names"]))
for name in targets:
    m = re.search(r"'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log,re.S)
    if not m:
        raise SystemExit("Missing axiom report: "+name)
    used = {x.strip() for x in (m.group(1) or "").split(",") if x.strip()}
    if used - allowed:
        raise SystemExit(f"Forbidden axioms in {name}: {used-allowed}")
    print(f"PASS {name}: {', '.join(sorted(used)) or 'no axioms'}")
print(f"PASS: all {len(targets)} declarations have allowed axioms only.")
