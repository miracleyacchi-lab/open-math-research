from pathlib import Path as P
import shutil,hashlib,tarfile
b=P(__file__).resolve().parent;d=b/'true1037-current-custody';d.mkdir(exist_ok=True)
for n in ['objects','inputs','sources','evidence','plan','audit','generator']:(d/n).mkdir(exist_ok=True)
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest(); M=[];pins={}
for k in ['G','W1','W2','W3']:
 m=(b/'selected'/f'true1037-{k}-module').read_text().strip();M.append(m)
 for l in (b/'selected'/f'true1037-{k}-donors').read_text().splitlines():
  n,p=l.split('\t');p=P(p);pins[n]=(h(p),p.name,str(p.relative_to(b)))
  if not (d/'inputs'/p.name).exists():shutil.copyfile(p,d/'inputs'/p.name)
  cand=sorted(list(b.glob(f'canonical/**/{n}.lean'))+list(b.glob(f'sources/**/{n}.lean'))+list(b.glob(f'hist-parent68/{n}.lean'))+list(b.glob(f'selected/{n}.lean')))
  if cand:
   cand.sort(key=lambda f:('audit' in f.parts, 'proposed' in f.parts, str(f)))
   shutil.copyfile(cand[0],d/'sources'/cand[0].name)
 for f in [f'true1037-{k}-parents',f'true1037-{k}-roots',f'true1037-{k}-module',m+'.olean.selection.tsv']:
  shutil.copyfile(b/'selected'/f,d/'plan'/f)
 for f in [f'true1037-{k}-kernel-check.log',f'true1037-{k}-K.log']:
  shutil.copyfile(b/'logs'/f,d/'evidence'/f)
 (d/'plan'/f'true1037-{k}-donors').write_text('\n'.join(l.split('\t')[0]+'\tinputs/'+P(l.split('\t')[1]).name for l in (b/'selected'/f'true1037-{k}-donors').read_text().splitlines())+'\n')
 shutil.copyfile(b/'selected'/(m+'.olean'),d/'objects'/(m+'.olean'))
(d/'plan/donor-pins.tsv').write_text('module\tsha256\tmember\toriginal_restored_location\n'+'\n'.join(n+'\t'+v[0]+'\tinputs/'+v[1]+'\t'+v[2] for n,v in pins.items())+'\n')
# Exact already-saved donor sources/generated plans, not fake sources for generated stock.
for n in ['2669','2704']:
 dst=d/'plan'/('original-provider-'+n);dst.mkdir(exist_ok=True)
 for f in (b/'canonical'/n).rglob('*'):
  if f.is_file() and (f.suffix in ['.lean','.py','.tsv','.txt'] or f.name=='SHA256SUMS'):
   rel=f.relative_to(b/'canonical'/n);(dst/rel).parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(f,dst/rel)
for f in ['true1037-G-scan.log','true1037-W-scan.log']:
 shutil.copyfile(b/'logs'/f,d/'evidence'/f)
shutil.copyfile(b/'selected/DiagnosticHighCanonicalPickedPlanAndActualKernelInOnePassDec26.lean',d/'generator/DiagnosticHighCanonicalPickedPlanAndActualKernelInOnePassDec26.lean')
# Witness is admitted to archive only after verified exact ordinary declaration and independent K.
w='U4TrueCurrent1037FourthRemovedPointDec27R2';wobj=b/'selected'/(w+'.olean');strict=b/'logs/true1037-witnessR2.strict.log';K=b/'logs/true1037-witnessR2.K.log'
assert wobj.exists() and strict.exists() and K.exists(), 'witness yet unaccepted'
assert 'sorryAx' not in strict.read_text() and 'error:' not in strict.read_text() and h(wobj) in K.read_text(),'witness check unsuccessful'
shutil.copyfile(wobj,d/'objects'/wobj.name);shutil.copyfile(b/'selected'/(w+'.lean'),d/'sources'/(w+'.lean'));shutil.copyfile(strict,d/'evidence'/strict.name);shutil.copyfile(K,d/'evidence'/K.name)
name='RectangularH3.Backwards107.YearEnd.previous_actual_fourth_1037_point_really_survived_the_old_root_and_is_now_unconditionally_supplied_dec27'
(d/'audit/Audit.lean').write_text(f'import {w}\n#check @{name}\n#print axioms {name}\n')
(d/'RESTORE.txt').write_text('Lean4.33.1, Mathlib0df444a360eaa60ab8c11dca51a86af692955474. Actual parent 6e2b10bdfbcb0031d6f9956d6401add6b45c8f8372cbe12976fa200268684272 plus U4 original physical six-mark Grid62 and bridge actual old→4f4. Four exact original proof-stock objects 95+285+155+54 declarations actual doCheck=true and independently K. Historical W193 true exact full gates and actual canonical G nonhit fixed point (1037,52000,15806965). The final witness has old strict rank endpoint Scope/Cap, original Hard, no old high gate, true six-mark sector and unconditional original GridSpan. This is exactly a witness to difference of accepted fourth-port shrink only, no whole-input closure. All donor inputs are original objects of unchanged raw declaration types/proof values or already independently verified selected originals. Donor source files where originally available and all actual raw inputs. Restore with object directory followed by actual 4f4 parent path (contains 6e2b and Grid62). sha256sum -c SHA256SUMS; lean -DwarningAsError=true audit/Audit.lean; leanchecker -v '+w+'.\n')
(d/'reproduce-selection.sh').write_text('''#!/bin/bash
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
: "${H3_CANONICAL_PARENT_PATH:?Set original 6e2b+Grid62 LEAN_PATH from unified manifest}"
mkdir -p rebuilt
export H3_VERIFIED_REAL_PROVIDERS="$PWD/rebuilt:$H3_CANONICAL_PARENT_PATH"
for k in G W1 W2 W3; do
 m=$(cat plan/true1037-$k-module)
 LEAN_PATH="$(lean --print-prefix)/lib/lean" lean -DwarningAsError=true --run generator/DiagnosticHighCanonicalPickedPlanAndActualKernelInOnePassDec26.lean check plan/true1037-$k-parents plan/true1037-$k-donors plan/true1037-$k-roots "$m" "rebuilt/$m.olean"
 LEAN_PATH="$H3_VERIFIED_REAL_PROVIDERS" leanchecker -v "$m"
done
''')
fs=sorted(p for p in d.rglob('*') if p.is_file() and p.name!='SHA256SUMS');(d/'SHA256SUMS').write_text('\n'.join(h(p)+'  '+str(p.relative_to(d)) for p in fs)+'\n')
arc=b/'H3-U4-True-Old-Root-W193-G-Hard-1037-Point-Actually-Removed-By-Six-Mark-Grid-Dec27.tar.xz'
with tarfile.open(arc,'w:xz',preset=3) as t:
 for p in sorted(d.rglob('*')):
  if p.is_file():t.add(p,arcname=str(p.relative_to(d)))
print(arc,arc.stat().st_size,h(arc),len(fs))
