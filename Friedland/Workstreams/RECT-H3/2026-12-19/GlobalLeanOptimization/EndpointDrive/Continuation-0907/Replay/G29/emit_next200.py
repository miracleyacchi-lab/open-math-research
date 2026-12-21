from pathlib import Path
import runpy,json,sys,hashlib
d=Path.cwd(); root=d.parents[1]
base=next((root/'h3-restored-v4').glob('Friedland/**/ImplementationFirstFullQueues'))
raw=(d.parent/'arithmetic-input/split_0_1_0.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='f091df61d60673e549db87a0dde698d0cddb7cb81d0a9bafbf9a459d4cc0648a'
it=runpy.run_path(str(base/'Replay/stream_batches.py'))['replay'](json.loads(raw),32,40); next(it); next(it); next(it); next(it); next(it); at,data=next(it)
assert at==200
out=d/'next200';out.mkdir(exist_ok=True)
name='G29Temporal32At200_01L'
f=out/(name+'.json'); f.write_text(json.dumps(data))
sys.argv=['emit',str(f),str(out/(name+'.lean'))]
runpy.run_path(str(base/'Replay/emit_compact.py'))
f.unlink()
s=(d/'emit_split.py').read_text().replace("D=Path(__file__).resolve().parent","D=Path(__file__).resolve().parent/'next200'").replace('G29Temporal32At8_01L',name).replace('7f784eeb62db2d9e414d56ff4b1daff7f17727c05912bbdd07b42271efa091bc',hashlib.sha256((out/(name+'.lean')).read_bytes()).hexdigest())
(out/'run.sh').write_text((d/'run.sh').read_text())
exec(s)
core=(d/'G29Temporal01LActual32At8Core.lean').read_text().replace('G29Temporal32At8_01L',name).replace('at8','at200').replace('at40Last','at232Last')
(out/'G29Temporal01LActual32At200Core.lean').write_text(core)
