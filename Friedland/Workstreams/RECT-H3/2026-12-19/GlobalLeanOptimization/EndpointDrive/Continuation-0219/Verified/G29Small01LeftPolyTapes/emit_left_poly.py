from pathlib import Path
import hashlib,json,runpy,sys
root=Path(__file__).resolve().parents[2]
src=root/'h3-g29-rehydrate/arithmetic-input/split_0_1_0.json'
raw=src.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='f091df61d60673e549db87a0dde698d0cddb7cb81d0a9bafbf9a459d4cc0648a'
data=json.loads(raw); assert data['n']==1041 and len(data['moments'])==2082
out=Path(__file__).resolve().parent
emitter=next((root/'h3-restored-v4').glob('Friedland/**/G29KrylovAndActualPhase/Replay/emit_poly.py'))
tmp=out/'left-poly-input.tmp'
tmp.write_text(json.dumps({**data,'recipe':[None]*data['n']}))
target=out/'G29Small01LeftPolyTapes.lean'
try:
 sys.argv=[str(emitter),str(tmp),str(target)]
 runpy.run_path(str(emitter))
finally:
 tmp.unlink()
s=target.read_text().replace('PolyPilot01','Small01LeftPolyTapes').replace('pade_product01','left_pade_product').replace('bezout_product01','left_bezout_product')
target.write_text(s)
print(hashlib.sha256(target.read_bytes()).hexdigest(),target.name)
