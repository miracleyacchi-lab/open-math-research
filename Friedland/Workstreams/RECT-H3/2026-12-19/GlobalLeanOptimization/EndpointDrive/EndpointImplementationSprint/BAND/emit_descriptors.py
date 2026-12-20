"""Emit original BAND input records, not proof certificates or rank assumptions."""
from pathlib import Path
from hashlib import sha256
from sys import argv
src, dst = map(Path, argv[1:]); dst.mkdir(parents=True, exist_ok=True)
raw=src.read_bytes()
assert sha256(raw).hexdigest()=="99bc14e8eb9d0e7be4d2bce4dfeb8b42c08756dc5ae54d61b1ebab019d7682ba"
rows=[tuple(map(int,r.split())) for r in raw.splitlines()]
assert len(rows)==len({x[:3] for x in rows})==980
for i in range(20):
    slab=rows[49*i:49*i+49]
    suffix=f"{i:02d}"
    entries=",\n  ".join("⟨"+", ".join(map(str,x))+"⟩" for x in slab)
    text=f"""import BandEndpointInput
namespace RectangularH3.LowDeficit.BAND

def endpointInputs{suffix} : List EndpointInput := [
  {entries}
]

theorem endpointInputs{suffix}_scope :
    endpointInputs{suffix}.all EndpointInput.inScope = true := by decide +kernel

#print axioms endpointInputs{suffix}_scope
end RectangularH3.LowDeficit.BAND
"""
    (dst/f"BandEndpointInputs{suffix}.lean").write_text(text)
