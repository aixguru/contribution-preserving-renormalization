from pathlib import Path
import json
root=Path(__file__).resolve().parent.parent
for p in root.glob("*.lean"):
    data=p.read_bytes()
    assert data.startswith(b"module\n"), p
    assert len(data.splitlines())<=10000, p
c=(root/"Challenge.lean").read_bytes()
assert len(c.splitlines())<=1000 and len(c)<=102400
spec=json.loads((root/"comparator.json").read_text())
assert all(name.startswith("Wells.ContributionField.") for name in spec["theorem_names"]+spec["definition_names"])
print("Palomar source layout limits passed")
