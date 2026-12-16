"""Audit success dependencies of a closed representative, not an H3 submission."""
from pathlib import Path
from hashlib import sha256
import json,sys,re
o=Path(__file__).resolve().parent
roots=[Path(s) for s in (o/'leanpaths').read_text().strip().split(':') if s]
if not roots:raise SystemExit('no Lean roots')
target=sys.argv[1] if len(sys.argv)>1 else 'Seven39Orbit'
trusted=('Mathlib','Lean','Init','Std','Aesop','Batteries','Qq','Plausible','ProofWidgets','ImportGraph')
imports=re.compile(r'^\s*((?:(?:public|meta)\s+)*)import\s+([\w.]+)\s*(?:--.*)?$',re.M)
done=set(); ordered=[]; math=set()
def resolve(m):
 f=Path(*m.split('.'))
 # First olean wins on compiler LEAN_PATH; choose its co-located source,
 # not another candidate byte stream with the same module name.
 build=next((d/f.with_suffix('.olean') for d in roots if (d/f.with_suffix('.olean')).is_file()),None)
 if build is None: raise FileNotFoundError(m)
 src=build.with_suffix('.lean')
 if not src.is_file():raise FileNotFoundError('source not next to selected build for '+m)
 return src
def visit(m):
 if m in done:return
 done.add(m)
 if m.split('.')[0] in trusted:
  math.add(m);return
 f=resolve(m); s=f.read_text()
 if re.search(r'^\s*(?:module|prelude)\s*$',s,re.M):
  raise RuntimeError('explicit module/prelude syntax requires separate adaptation: '+m)
 for _,k in imports.findall(s):visit(k)
 ordered.append((m,f,s))
visit(target)
meta=[dict(module=m,sha256=sha256(f.read_bytes()).hexdigest(),bytes=f.stat().st_size) for m,f,s in ordered]
(o/'BUNDLE_MANIFEST.json').write_text(json.dumps(dict(target=target,trusted_imports=sorted(math),project_sources=meta),indent=2)+'\n')
bundle=''.join('import '+m+'\n' for m in sorted(math))
for m,_,s in ordered:
 s=imports.sub('',s)
 s=re.sub(r'^\s*#(?:print axioms|check)\b[^\n]*\n','',s,flags=re.M)
 s=re.sub(r'(?<=\w)([≤≥≠])(?=\w)',r' \1 ',s)
 bundle+=f'\n-- Isolated source: {m}\nsection\n'+s+'\nend\n'
bundle+='\ntheorem representative_seven39 : RectangularH3.GridSpan 7 39 40 130 :=\n  RectangularH3.Seven39Orbit.seven_39_40_orbit\n'
(o/'OfflineSeven39.lean').write_text(bundle)
print(f'{len(ordered)} project modules; {len(math)} upstream imports; {len(bundle.encode())} bundle bytes')
