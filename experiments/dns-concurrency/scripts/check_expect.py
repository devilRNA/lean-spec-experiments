"""Check failed properties, shortest witnesses and concurrent writes."""
from pathlib import Path
import sys

base = dict(resolvable=10, noDangling=10, monotone=6, heal=8,
            healStall=6, emptyHeal=11, markerMono=8)
expected = {
    "base": base,
    "baseMax": dict(resolvable=10, noDangling=10, monotone=6, heal=7, healStall=6, emptyHeal=10),
    "recheck": dict(base, noDangling=15),
    "refcheck": dict(noDangling=10, monotone=6, heal=8, healStall=6, markerMono=8),
    "cas": dict(markerMono=8),
    "casRef": dict(markerMono=8),
    "lease": {key: count + 1 for key, count in base.items()},
    "leaseFenced": {},
    "lockNoExpiry": dict(healStall=2),
    "baseReplace": dict(base, emptyHeal=10, emptyHealNew=10),
    "baseActive": dict(base, emptyHeal=10, emptyHealNew=10),
    "casReplace": dict(markerMono=8),
}
rows = [[cell.strip() for cell in line.strip("|").split("|")]
        for line in Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()]
keys = rows[0][1:-1]
if keys != ["pickNewer", "deleteStale", "latestAlive", "resolvable", "noDangling",
            "monotone", "heal", "healStall", "emptyHeal", "emptyHealNew", "markerMono"]:
    sys.exit("Unexpected property columns")
if [row[0] for row in rows[2:]] != list(expected):
    sys.exit("Unexpected set or order of designs")
for name, *cells, parallel in rows[2:]:
    failures = expected[name]
    want = [f"✘ {failures[k]}" if k in failures else "✔" for k in keys]
    concurrent = "no" if name in {"lockNoExpiry", "leaseFenced"} else "yes"
    if cells != want or parallel != concurrent:
        sys.exit(f"{name} produced {cells}, parallel={parallel}. Expected {want}, parallel={concurrent}")
print(f"Checked {len(expected)} designs against {len(keys)} properties and the parallel-write criterion.")
