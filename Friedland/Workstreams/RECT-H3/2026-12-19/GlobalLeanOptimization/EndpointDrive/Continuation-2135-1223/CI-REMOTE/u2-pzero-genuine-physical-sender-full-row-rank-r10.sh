#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}"
T=$(mktemp -d "$RUNNER_TEMP/h3-real-small-chart.XXXXXXXX"); cd "$T"
BASE='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE'
get() { local commit=$1 partial=$2 localname=$3 ceiling=$4; timeout 150 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 120 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$commit/$BASE/$partial" -o "$localname.download"; test "$(wc -c < "$localname.download")" -le "$ceiling"; }
get ad28283d191cb74650b4218d64d996eb61f1ec37 H3-U2-Public-Actions-One-True-PZero-Effect-With-All-Six-Standard-And-Runtime-Facets-And-Member-Receipts-R2-Dec28.tar.xz R2-base 1883820
get d07e71bba51d4641d4e296dea562f59540690de0 H3-U2-Thin-Public-R4-Three-Endpoints-Only-With-Actual-R3-Return-By-Immutable-Remote-Reference-Dec28.tar.xz R2-return 24552
get 9633e7656908a32dc7703e1b763906a787184ff8 Returns/161573084085-H3-U2-Actions-Return.tar.xz.b64.txt R3-return 410000
get 30b5b2aeac2737067499136586d63c7373120c91 Returns/161576516777-H3-U2-Actions-Return.tar.xz.b64.txt R4-return 252000
get a4ff5534da5d0b99a33a49e7ecf640ca91f927d5 H3-U2-Next-Physical-R5-Actual-Small-Owner-Fullspark-And-Anchored-L-Prescription-Consumes-All-Twelve-Verified-Zero-Private-Stages-Without-Recompilation-Dec28.tar.xz R5 2389736
python3 - <<'PYRESTORER5'
from pathlib import Path, PurePosixPath
import sys,os,base64,tarfile,hashlib,gzip,json,shutil,io
root=Path.cwd(); out=root/'capsule';out.mkdir()
sha=lambda b:hashlib.sha256(b).hexdigest()
def manifest(t):
   m=t.getmembers();assert len(m)==len({v.name for v in m})
   for v in m:
      path=PurePosixPath(v.name);assert v.isfile() and not path.is_absolute() and '..' not in path.parts
   rows={line.split('  ',1)[1]:line.split('  ',1)[0]for line in t.extractfile('SHA256SUMS').read().decode().splitlines()}
   assert set(rows)=={q.name for q in m if q.name!='SHA256SUMS'}
   for n,h in rows.items():assert sha(t.extractfile(n).read())==h,n
   return rows
for source,fmt in [('R2-base','raw'),('R2-return','raw'),('R3-return','b64'),('R4-return','b64'),('R5','raw')]:
   thefile=root/(source+'.download')
   if fmt=='b64':
      b=base64.b64decode(b''.join(thefile.read_bytes().split()),validate=True);p=root/(source+'.tar.xz');p.write_bytes(b)
   else:p=thefile
   checks={'R2-base':(1883820,'da3302b613fe4e7af9b5af7b13249bfa66f5530218dc54597e7a13abae70d22a'),'R2-return':(24552,'08860b0918cb853bfad2edd1c40e8e79d0c67300c68e2443a0b0f6ed356c0266'),'R3-return':(295992,'1e87abdfbb1f23b2746fcac9112d4f58d3aaf678d707e2195fc7f9f88dabef53'),'R4-return':(182008,'a241b8c3895bf7b52fc5e0a825eef40aaa6444972f509842002a62413c24ff9d'),'R5':(2389736,'db594762b25a77e426080041e7d3c68c7c17df3c1a786497fce4831c43ed8504')}
   assert (p.stat().st_size,sha(p.read_bytes()))==checks[source],source
   with tarfile.open(p,'r:xz')as t:
      receipt=manifest(t);print('H3_VERIFIED_DONOR',source,len(receipt))
      if source=='R5':
         for n in receipt:
            dest=out/n;dest.parent.mkdir(parents=True,exist_ok=True)
            with dest.open('xb')as z:z.write(t.extractfile(n).read())
      elif source=='R2-base':
         (root/'all-facets-of-original-3691.tsv.gz').write_bytes(t.extractfile('all-actual-standard-and-runtime-facets-r2.tsv.gz').read())
      if source!='R5':
         stash=root/('parents-'+source);stash.mkdir()
         for n in receipt:
            if (n.startswith('raw/') or n.startswith('accepted/')) and n.endswith('.olean'): (stash/PurePosixPath(n).name).write_bytes(t.extractfile(n).read())
plan=json.loads((out/'plan.json').read_text());(out/'raw').mkdir(); external=plan['R5_reused_external_donors']
assert len(external)==25 and len(plan['research_raw'])==67
for n,h in plan['research_raw'].items():
   local=n not in external;src=(out/'original-fixed-raw' if local else root/('parents-'+external[n]))/(n+'.olean')
   assert sha(src.read_bytes())==h;dst=out/'raw'/src.name
   if local:src.rename(dst)
   else:shutil.copyfile(src,dst)
(out/'original-fixed-raw').rmdir()
with gzip.open(root/'all-facets-of-original-3691.tsv.gz','rt')as a: old=a.readlines()
with gzip.open(out/'std-delta-18-r5.tsv.gz','rt')as b:new=b.readlines()
rows=old+new;assert len(old)==22146 and len(new)==18 and len({tuple(l.split('\t')[i] for i in (0,2)) for l in rows})==22164
with gzip.GzipFile(filename=str(out/'all-actual-standard-and-runtime-facets-r2.tsv.gz'),mode='wb',mtime=0)as j:j.write(''.join(sorted(rows)).encode())
data=sorted(p for p in out.rglob('*')if p.is_file()and p!=out/'SHA256SUMS')
(out/'SHA256SUMS').write_text(''.join(sha(p.read_bytes())+'  '+p.relative_to(out).as_posix()+'\n' for p in data))
print('H3_R5_MERGED_RESTORE',len(data),'members',len(plan['research_raw']),'nonstandard',len(external),'prior-CI',len(rows),'pinned compiler facets, exactly one ordinary strict target',plan['terminal'])
PYRESTORER5
get 383c028ac3b557001ff7f882bf915279163f5871 H3-U2-Public-Three-New-Original-Cut-Graph-Modules-Verifying-The-Full-Unrounded-Sender-Row-At-One-Anchored-Raw-L-Without-Recompiling-Any-Prerequisite-Dec28.tar.xz three 5388
python3 - <<'PYGRAPH'
from pathlib import Path as P, PurePosixPath
import json,hashlib,tarfile
p=P('capsule');pack=P('three.download');h=lambda b:hashlib.sha256(b).hexdigest(); assert pack.stat().st_size==5388 and h(pack.read_bytes())=='86c10881fed656ca0a9379fda533f6760c2d33f4ba9040e375ca9b4c07b257d1'
with tarfile.open(pack,'r:xz')as t:
 m=t.getmembers();assert all(v.isfile()and not PurePosixPath(v.name).is_absolute()and '..'not in PurePosixPath(v.name).parts for v in m)
 assert len(m)==len(set(v.name for v in m))
 rows={l.split('  ',1)[1]:l.split('  ',1)[0] for l in t.extractfile('SHA256SUMS').read().decode().splitlines()};assert set(rows)=={v.name for v in m if v.name!='SHA256SUMS'}
 for n,sha in rows.items():
  b=t.extractfile(n).read();assert h(b)==sha
  target=p/n;target.parent.mkdir(parents=True,exist_ok=True)
  with target.open('xb')as f:f.write(b)
xp=json.loads((p/'graph-only-exact-plan.json').read_text());plan=json.loads((p/'plan.json').read_text())
old=plan['terminal']
assert old not in xp and len(xp)==3 and sum(len(v['decls'])for v in xp.values())==7
assert (p/'sources'/(old+'.lean')).is_file()
plan.update(scope='Three distinct original sender graph stages only. No R7 or any accepted module rerun; the graph is the input to regularization. No full root claim.',order=list(xp),terminal=list(xp)[-1],expected=xp)
for v in xp.values():assert set(v['imports'])<=set(xp)|set(plan['research_raw'])|{'Mathlib.LinearAlgebra.Matrix.Rank'}
(p/'plan.json').write_text(json.dumps(plan,indent=1)+'\n')
seq=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(h(f.read_bytes())+'  '+f.relative_to(p).as_posix()+'\n'for f in seq))
print('H3_R8_FRESH_GENUINE_ROW_STAGES',len(xp),sum(len(v['decls'])for v in xp.values()),len(seq),'verified members')
PYGRAPH
python3 - <<'PYFIXR9'
from pathlib import Path as P
import json,hashlib
p=P('capsule');plan=json.loads((p/'plan.json').read_text());n=plan['order'][0]
assert n.startswith('TheOriginalPreregular') and len(plan['order'])==3
h=lambda s:hashlib.sha256(s.read_bytes()).hexdigest()
for key,f in [('source_sha256',p/'sources'/(n+'.lean')),('audit_sha256',p/'audit'/(n+'.audit.lean'))]:
 assert h(f)==plan['expected'][n][key]
 s=f.read_text();a='open Matrix MvPolynomial Submodule LinearMap\n';assert s.count(a)==1;s=s.replace(a,'open Matrix MvPolynomial Submodule LinearMap Module\n')
 if key=='source_sha256':
  a='   ext l h\n   simp [cutAt,Matrix.mul_apply,A,F,MvPolynomial.eval_C,map_sum,map_add,map_mul]'
  b='''   ext l h
   rw [Matrix.mul_apply A F l h]
   change eval z ((cutAt (u:=u) ω g i) l h) = ∑ j:Fin (B+1), A l j * F j h
   unfold cutAt
   rw [Matrix.mul_apply]
   simp only [map_sum,map_mul,map_add,MvPolynomial.eval_C,Matrix.of_apply,A,F]'''
  assert s.count(a)==1;s=s.replace(a,b)
 f.write_text(s);plan['expected'][n][key]=h(f);print('H3_R9_CHANGED_ACTUAL_FIRST_BLOCK',key,h(f))
(p/'plan.json').write_text(json.dumps(plan,indent=1)+'\n')
seq=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(h(f)+'  '+f.relative_to(p).as_posix()+'\n'for f in seq))
print('H3_R9_FIRST_MATRIX_PRODUCT_EXPLICIT_AND_MISSING_FINRANK_NAMESPACE',len(seq),'verified members')
PYFIXR9
python3 - <<'PYFIXR10'
from pathlib import Path as P
import hashlib,json
p=P('capsule');plan=json.loads((p/'plan.json').read_text());n=plan['order'][0];f=p/'sources'/(n+'.lean')
h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();assert h(f)=='0f8fac58695342222617c168af201052d83f3e29012bf1d65644d9a97c139de1'
s=f.read_text()
a='''   rw [Matrix.mul_apply A F l h]
   change eval z ((cutAt (u:=u) ω g i) l h) = ∑ j:Fin (B+1), A l j * F j h
   unfold cutAt
   rw [Matrix.mul_apply]
   simp only [map_sum,map_mul,map_add,MvPolynomial.eval_C,Matrix.of_apply,A,F]'''
b='''   change eval z (∑ j:Fin (B+1),(C (g j)+u2RawCutVector1314 (.inl l) i j)*C (ω (.inr (j,h))-ω (.inr (i,h)))) =
     ∑ j:Fin (B+1),(g j+eval z (u2RawCutVector1314 (.inl l) i j))*(ω (.inr (j,h))-ω (.inr (i,h)))
   simp only [map_sum,map_mul,map_add,MvPolynomial.eval_C]'''
assert s.count(a)==1;s=s.replace(a,b)
a='   exact ⟨x,(law x).mpr (eq.symm ▸ hy),eq⟩';b='''   have readx:(C0 i)*ᵥx=y:=eq
   have wx:(C0 i)*ᵥx∈W i:=by rw [readx];exact hy
   exact ⟨x,(law x).mpr wx,eq⟩'''
assert s.count(a)==1;s=s.replace(a,b);f.write_text(s);plan['expected'][n]['source_sha256']=h(f)
assert h(p/'audit'/(n+'.audit.lean'))=='c55804e1e7d379a931486960f9310c822996c073f4f28ab9eb0738be978da05e'
(p/'plan.json').write_text(json.dumps(plan,indent=1)+'\n');seq=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(h(f)+'  '+f.relative_to(p).as_posix()+'\n' for f in seq))
print('H3_R10_TWO_REAL_DIAGNOSTICS_ONLY',n,plan['expected'][n]['source_sha256'],len(seq))
PYFIXR10
cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh
