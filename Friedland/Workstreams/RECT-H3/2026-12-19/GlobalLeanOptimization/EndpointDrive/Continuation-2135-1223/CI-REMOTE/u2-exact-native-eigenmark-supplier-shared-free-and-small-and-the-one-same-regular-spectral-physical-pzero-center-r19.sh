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
get 19601c970fddefc9798beae7c6da94afc6551a1f H3-U2-Public-Two-Independent-New-Direct-Helpers-For-The-Actual-Cut-Kernel-Image-And-Unrounded-Receiver-Graph-Rank-At-The-Verified-R7-Success-Dec28.tar.xz two-independent 3808
get 99ea03f574dd569e484c51672691f8213d36e23e H3-U2-Public-One-Unrounded-Budget-Forces-All-Actual-Dimensions-Without-Separate-Open-Rank-Conditions-From-One-Original-Sender-Group-Dec28.tar.xz actual-dimension 2432
python3 - <<'PYR11SPLIT'
from pathlib import Path as P, PurePosixPath
import json,hashlib,tarfile
p=P('capsule');plan=json.loads((p/'plan.json').read_text());n=plan['order'][0];f=p/'sources'/(n+'.lean')
h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();assert h(f)=='318620bf71ab90b0071ff81fac11d7a26aada5f5c5c9076c0f2b6dced3581c93'
s=f.read_text();a=s.index(' have eq:(cutAt');b=s.index(' rw [eq,←Matrix.mulVec_mulVec]',a)
s=s[:a]+''' let P:Matrix (Fin u) (Fin (B+1)) (MvPolynomial (U2CutRaw1314 B u 0) ℂ):=
   Matrix.of fun (l:Fin u)(j:Fin (B+1))=>C (g j)+u2RawCutVector1314 (.inl l) i j
 let Q:Matrix (Fin (B+1)) (Fin H) (MvPolynomial (U2CutRaw1314 B u 0) ℂ):=
   Matrix.of fun (j:Fin (B+1))(h:Fin H)=>C (ω (.inr (j,h))-ω (.inr (i,h)))
 have first:P.map (eval z)=A:=by
   ext l j
   change eval z (C (g j)+u2RawCutVector1314 (.inl l) i j)=g j+eval z (u2RawCutVector1314 (.inl l) i j)
   rw [map_add,MvPolynomial.eval_C]
 have second:Q.map (eval z)=F:=by
   ext j h
   exact MvPolynomial.eval_C (f:=z) _
 have mapped:(P*Q).map (eval z)=P.map (eval z)*Q.map (eval z):=Matrix.map_mul
 have same:cutAt (u:=u) ω g i=P*Q:=rfl
 have eq:(cutAt (u:=u) ω g i).map (eval z)=A*F:=by rw [same,mapped,first,second]
'''+s[b:];a='theorem evaluating_each_true_l8_';assert s.count(a)==1;s=s.replace(a,'set_option maxHeartbeats 800000 in\n'+a)
f.write_text(s);plan['expected'][n]['source_sha256']=h(f)
def payload(filename,bytes_,sha,pn):
 pack=P(filename);assert pack.stat().st_size==bytes_ and h(pack)==sha
 with tarfile.open(pack,'r:xz')as t:
  members=t.getmembers();assert all(v.isfile()and not PurePosixPath(v.name).is_absolute()and '..'not in PurePosixPath(v.name).parts for v in members);assert len(members)==len(set(v.name for v in members))
  rows={l.split('  ',1)[1]:l.split('  ',1)[0] for l in t.extractfile('SHA256SUMS').read().decode().splitlines()};assert set(rows)=={v.name for v in members if v.name!='SHA256SUMS'}
  for key,sh in rows.items():
   B=t.extractfile(key).read();assert hashlib.sha256(B).hexdigest()==sh
   dst=p/key;dst.parent.mkdir(parents=True,exist_ok=True)
   with dst.open('xb')as dstf:dstf.write(B)
 xp=json.loads((p/pn).read_text());assert all(mod not in plan['expected']and mod not in plan['research_raw']for mod in xp)
 for v in xp.values():assert set(v['imports'])<=set(['Mathlib.LinearAlgebra.Matrix.Rank','Mathlib.LinearAlgebra.FiniteDimensional.Lemmas','Mathlib.LinearAlgebra.Dimension.Constructions','Mathlib.LinearAlgebra.Pi'])
 plan['expected'].update(xp);return list(xp)
a=payload('two-independent.download',3808,'981f04e1853e21ba10ed28d6d3f8707e04d495cb9b76a687fcca69f69d211086','two-rank-only-exact-plan.json')
b=payload('actual-dimension.download',2432,'c513bdcbc07f7fb654ab4713ed3a854c44d50864fc857509f96f1b2c39d7fb4d','full-sender-budget-parent-exact-plan.json')
plan['order']=b+a+plan['order'];assert len(plan['order'])==6 and sum(len(v['decls']) for v in plan['expected'].values())==12
plan['scope']='Three independent genuine R7/actual whole sender kernel dimension modules first, plus source-split R10 physical 2-factor specialization and first graph three. All six old unsuccessful/unrun only; zero old accepted theorem compiled again. Critical rank simplification is source1. Independent modules run even if any other one fails.'
(p/'plan.json').write_text(json.dumps(plan,indent=1)+'\n');seq=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(h(f)+'  '+f.relative_to(p).as_posix()+'\n'for f in seq))
print('H3_R11_THREE_INDEPENDENT_GENUINE_ALL_R_AND_CUT_RANK_PARENTS_PLUS_SPLIT_EVAL_ON_TWO_POLYNOMIAL_NATIVE_FACTORS',h(f),len(plan['order']),len(seq))
PYR11SPLIT
python3 - <<'PYR12'
from pathlib import Path as P
import json,hashlib
p=P('capsule');plan=json.loads((p/'plan.json').read_text());sha=lambda a:hashlib.sha256(a.read_bytes()).hexdigest()
def replace(v,from_,to):
 assert v.count(from_)==1,from_;return v.replace(from_,to)
for n in plan['order'][:4]:
 audit=False
 if n.startswith('TheTrueUnrounded'):
  f=p/'sources'/(n+'.lean');s=f.read_text();s=replace(s,' have low:(m+1)*(d+δ)≤∑i,D i:=by',''' have csum(k:ℕ):(∑_i:Fin (m+1),k)=(m+1)*k:=by
   simpa only [Finset.card_univ,Fintype.card_fin] using
     (Finset.sum_const_nat (s:=(Finset.univ:Finset (Fin (m+1)))) (f:=fun _=>k) (m:=k) (fun _ _=>rfl))
 have low:(m+1)*(d+δ)≤∑i,D i:=by''');s=replace(s,'calc (m+1)*(d+δ)=∑_i:Fin (m+1),d+δ:=by simp','calc (m+1)*(d+δ)=(∑_i:Fin (m+1),(d+δ)):=(csum (d+δ)).symm');s=replace(s,'   rw [zero,Nat.add_zero] at low\n   rw [Nat.add_mul,Nat.one_mul] at low ⊢\n   omega','   have below:(m+1)*d≤∑i,D i:=by simpa only [zero,Nat.add_zero] using low\n   have expand:(m+1)*d=m*d+d:=Nat.succ_mul m d\n   omega');s=replace(s,'   exact (Nat.lt_irrefl ((m+1)*d)) (by simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using narrow)','   rw [csum] at narrow\n   exact (Nat.lt_irrefl _) narrow');s=replace(s,' rw [dates,Nat.add_mul,Nat.one_mul] at rankNull',' have expand:(m+1)*d=m*d+d:=Nat.succ_mul m d\n rw [dates,expand] at rankNull')
 elif n.startswith('AllUnroundedAmounts'):
  f=p/'sources'/(n+'.lean');s=f.read_text();s=replace(s,'   simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using mem','   change M i ∈ span K (range (fun j=>a • M j))\n   change a⁻¹ • (a • M i) ∈ span K (range (fun j=>a • M j)) at mem\n   rw [smul_smul,inv_mul_cancel₀ ha,one_smul] at mem\n   exact mem')
 elif n.startswith('AnActualPreland'):
  f=p/'sources'/(n+'.lean');s=f.read_text();s=replace(s,' refine ⟨same,rank,LinearMap.range_eq_top.mp ?_⟩',' refine ⟨same,rank,?_⟩\n change Function.Surjective (R.mulVecLin : (Fin H→F)→ₗ[F](Fin u→F))\n apply LinearMap.range_eq_top.mp');
 else:
  assert n.startswith('TheOriginalPreregular');f=p/'audit'/(n+'.audit.lean');s=f.read_text();s=replace(s,'@RectangularH3.Gale.AllTrueRawUnroundedBeforeSpectrumDec28.cutAt : ∀ {B H u:ℕ}(ω:', '@RectangularH3.Gale.AllTrueRawUnroundedBeforeSpectrumDec28.cutAt : ∀ {B H u:ℕ}(_ω:');audit=True
 f.write_text(s);plan['expected'][n]['audit_sha256' if audit else 'source_sha256']=sha(f);print('H3_R12_OBSERVED_ONLY',n,sha(f))
plan['scope']='Original p=0 grid route: the actual rank-budget, moving-plane and augmented receiver graph. Correct R11 component-specific elaboration diagnostics and one nonreferenced binder name in the exact audit. No new conditions; no prior accepted raw or previous twelve stages recompiled.'
(p/'plan.json').write_text(json.dumps(plan,indent=1)+'\n');files=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(sha(f)+'  '+f.relative_to(p).as_posix()+'\n' for f in files));print('H3_R12_INITIAL_TARGETS',len(plan['order']),len(files))
PYR12
get fdccdbb0a34c6b740fb27cb5a36b57c3932847c4 Returns/161605540414-H3-U2-Actions-Return.tar.xz.b64.txt prior-two 319000
python3 - <<'PYR13REAL'
from pathlib import Path as P
import json,tarfile,base64,hashlib,io
p=P('capsule');H=lambda b:hashlib.sha256(b).hexdigest(); h=lambda p:H(p.read_bytes());plan=json.loads((p/'plan.json').read_text());enc=P('prior-two.download').read_bytes();b=base64.b64decode(b''.join(enc.split()),validate=True);assert len(b)==235472 and H(b)=='1ad68aeefe84c60c8b14af63c92915c8b480e6b7fd981d9427d69ca7dc90763b'
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
 names=t.getnames();assert len(names)==len(set(names));rows={l.split('  ',1)[1]:l.split('  ',1)[0]for l in t.extractfile('SHA256SUMS').read().decode().splitlines()};assert set(rows)==set(names)-{'SHA256SUMS'};hr={'620528130382d89a5272d7cc8f54f8caf7feb45cbf52b8b6127d1a63832a85ac','7efdc813162b3edb2901cd089b2e21d89e800729699ef25b6e8e5c71a7500a69'}
 for name,v in rows.items():
  byt=t.extractfile(name).read();assert H(byt)==v
  if name.startswith('accepted/')and name.endswith('.olean'):
   n=P(name).stem;assert n in plan['order'] and v in hr;hr.remove(v);dest=p/'raw'/(n+'.olean');assert not dest.exists();dest.write_bytes(byt);plan['research_raw'][n]=v;plan['order'].remove(n);del plan['expected'][n];print('EXACT_R12_ALREADY_ACCEPTED_NO_BUILD',n,v)
 assert not hr
assert len(plan['order'])==4 and len(plan['research_raw'])==69
for n in plan['order']:
 f=p/'sources'/(n+'.lean');s=f.read_text();fa=p/'audit'/(n+'.audit.lean');au=fa.read_text()
 if n.startswith('AllUnrounded'):
  def rev(v):
   old='finrank K (⨆i,U i)=m*d';assert v.count(old)==1;return v.replace(old,'finrank K ↥(⨆i,U i : Submodule K V)=m*d')
  s=rev(s);au=rev(au);fa.write_text(au);plan['expected'][n]['audit_sha256']=h(fa)
 elif n.startswith('AnActualPreland'):
  old=' simpa only [Module.finrank_pi,Fintype.card_fin] using rank';assert s.count(old)==1;s=s.replace(old,' rw [Module.finrank_pi,Fintype.card_fin]\n change finrank F R.mulVecLin.range=u at rank\n exact rank')
 elif n.startswith('BeforeSpectrum'):
  s0="map_add':=by intro a b;funext q;cases q <;> rfl";assert s.count(s0)==1;s=s.replace(s0,"map_add':=by intro a b;funext q;cases q <;> simp")
  old='     · subst t;simpa only [f,if_true] using congrFun (LinearMap.mem_ker.mp hx) h'; assert old in s
  s=s.replace(old,'''     · subst t
       have inside:(C0 i).mulVec x=0:=by
         change (C0 i).mulVecLin x=0
         exact LinearMap.mem_ker.mp hx
       have row:(fun k=>f (i,k))=x:=by funext k;simp only [f,if_pos rfl]
       rw [row]
       exact congrFun inside h''')
 else:assert n.startswith('TheActualWholeSender')
 f.write_text(s);plan['expected'][n]['source_sha256']=h(f)
plan['scope']='Four remaining actual receiver/owner/graph stages only. Prior two of R12 restored with all member hashes; original p0 stages not recompiled. Strict/type/allowed three/independent Lean checker on exact raw inputs.'
(p/'plan.json').write_text(json.dumps(plan,indent=1)+'\n'); files=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(h(f)+'  '+f.relative_to(p).as_posix()+'\n'for f in files));print('H3_R13_ONLY_THE_FOUR_STILL_REQUIRED_MULTILINEAR_SENDER_RECEIVER_TICKETS',len(plan['order']),len(plan['research_raw']))
PYR13REAL
get b0e0f8afad1e1277fc7dfe31d254d4e72265d821 Returns/161612224211-H3-U2-R13-Actual-First-Two-Unrounded-Preland-20261228.tar.xz.b64.txt prior-two-r13-return-b64 195000
python3 - <<'PYAUDITR14'
from pathlib import Path as P
import json,tarfile,base64,io,hashlib
p=P('capsule');h=lambda b:hashlib.sha256(b).hexdigest();j=json.loads((p/'plan.json').read_text())
e=P('prior-two-r13-return-b64.download').read_bytes();b=base64.b64decode(b''.join(e.split()),validate=True);assert len(b)==101564 and h(b)=='1ef882665902b4f24a34dc3ccd25870314ea4a1a733d962398378e1bc7bb5a2d'
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
 ns=t.getnames();assert len(ns)==len(set(ns));rows={q.split('  ',1)[1]:q.split('  ',1)[0]for q in t.extractfile('SHA256SUMS').read().decode().splitlines()};assert set(rows)==set(ns)-{'SHA256SUMS'}
 take={'c237798c2a30effbc17262dfdac5ff87ea5e311d9bdb76d9b32b74ab4d78ddcb','02ed6cd3f2248d383f61902f703d68fe2ecb6022497622c6940372245480fee3'}
 for n,sh in rows.items():
  d=t.extractfile(n).read();assert h(d)==sh
  if n.startswith('accepted/')and n.endswith('.olean'):
   x=P(n).stem;assert x in j['order'] and sh in take;take.remove(sh);out=p/'raw'/(x+'.olean');assert not out.exists();out.write_bytes(d);j['research_raw'][x]=sh;j['order'].remove(x);del j['expected'][x];print('R13_REAL_RAW_RESTORED_WITHOUT_RECOMPILING',x,sh)
 assert not take
assert len(j['order'])==2 and len(j['research_raw'])==71
x=next(x for x in j['order']if x.startswith('BeforeSpectrum'));a=p/'audit'/(x+'.audit.lean');s=a.read_text();assert '(ω:M2OwnerVars' in s;s=s.replace('ω','_actual_omega');a.write_text(s);j['expected'][x]['audit_sha256']=h(a.read_bytes())
extra=base64.b64decode('/Td6WFoAAATm1rRGAgAhARYAAAB0L+Wj4Hf/ETtdACmSBCR5/z+9RsHky6TZMZAJW8plsTNyR2zkV0yYFpqDK6lz/c8su6yjZPt/AKQYlvGThbAgGRULTD6pQvX3p5R4pbsqgZiYN879tfYCrzNLqPFPONw0GzKPVTobClWcDqNg7+iI3oFL7jI4WY02CXOUpyIBu0Bt74byNagnuMlHyPpaLsrF4S7XxLJZxbPXKz5+zT8pXfqFqNuOMpGzvPZzOPZdXDsADaLfA+/mHtdprIUeXMNyfqcmlKXl96F7wwelhU0iA2DCF6/MObbI0Ux/CtBzaPwcasP54Q7eDuju4aPkVKhxy3xxPuZ8+vbSyXo1ehOXMZzsVFB1IX1UmQ2uaWYUr+LPcmTBkQqtJr4PbO0Dx6goh4iufqXu7DrhHS7iOiiM/S9B0jYYIiL2YyT6XcXYOu0PjB/KBLqR53wIUQ3gUftQk9UBxb9vbS6KEEBxO2s70k6wmzB4ia7BeVREcXte2lzWcjoBJyuGvlrm/Df5FAMQ3I91MFBwuYGU4XtZA+V7RKPhWTiqdkZsMuXy7O8RLVsXD9iOHwvt94uC7XbcxwC6RrbmbmEa6N6hesusrsZ6300hHNoeJyfA06zL3UMpQw0b9dlQUPy9aXnfZfm95K2+EEGNdpUKQYnYfVkkauwqBemH3doQCp9aIfYnKS9CTRl4SylmzSnSQrlzvxAWdW4JSLTRwaffwxzL8bKCil/frA9+qlHg8tC3V2kRVWaJJOgaWwOfVLtRV4nYL6ERoPwEJH68wKFmEFiXTxTcyc2EhHpRPtw+3seXse//fQPNnyBhFfehcFX7Cmdmc72tR4SLyjfERpYOA21AiDFoyFbcXilrG4U6uge8eDiNxyuu4fPzM0kzvyHGEV/GejqeGd+qes4CTI1s1vD9k9z00a6fX3184dHfeqxs9f1y/1Vl329mhmEbVbdgCleqrLD1i9GWN9siRkQqNt1o1z27NwNUVgV80odFg7i83SAaeeEfgjXxaUIESQv995yy1koqUd9eIG06fRqYxFd73eoF4EmDHnkPRV4HHkfVn1F7/nt7w3AqKVQ4Jank1oTh4LRLVh40vwoKOyWNE+d32Jq1PXC31tHzcooQFn3teQUv5qDdrhNUZyJuepxgzw+3Aft14jus8akph0bgaipUCBtzNlkazwEhYTT3belWGciQjEhEJjlXZ0dbgCWxJA3is9q/1vT95GDNLiqwfMMln/IXxY9ruseUTWwz/H+69+riAo3qM51olh21XGR2r91nc2aR+BNN7oWYCYLpvksOSpscV057ETRAt/t1CSPFkACxwVQao2Et8jERBzzYE0QPfez/p1nbydexkJnerYka8TJGMMeZfsDph6t8SXX3ElNBsGhQwFwmjuA8VkRwGFgHw3tZ3/yLZOMBdcYD+PmmI5c5e+e3UaJzugHKt2lJuwm0sK4w4mHTEwpeBXk8rxKc3TMuvzi1lbmX5cScgXFesFBNrD9QfMQdMS/Kl5enS9UbJM09nNY+1eE5TbnJRN5NUa+OReHh7/Z8DQOFxacsstv87D9u3U80OfTsKm4hl7BQSN4BSSejX2l5sFzeft2ML4Q3rzc0aH98CgPllfwpbm6J0svNpI53HARncIKrULrglen4uGedeNhAFa+lNyYHNonfEY2Y/S14MWool0oxAxHUH4dP+1jNdh7phrx8qHpYGpWXdOz3P8YHat4ln2uHHC153qACUXyVblt0sZrKgBbt9zNuuObBoMJtf4/hNXT9oz3GKkUGU6m60haMW/2TMuWFLCEykU5VYRoRoGct6SVro6KeTvu41/alsJhSH65is/u5AEpBl9BN0Q8u8iugKYuzwF8ePgGnIarI61ID3pco3vAf37XC6hULS2ydN/sv8kQ8qz5v4aB6TcXcs8x3dXkbawDygWu9gNnyN/4j3fb0vtwnRZrwnWRJNwxQCNmfhBAxmHHvtNqMF+o3A16SeCkRylrl4EB1prn5junGCrDXxyST6mpApPeg7oRlAr2Fg+RjjpKPijnT/7M72PwC9l2oA6vLFkFgAOg6ePMXaXlNgjy3VWxAP86czKiDrEd2jTVbMEWUdqevco05i0I/RyQjLT107uD4Uombp672OIsJ+Iy2eGomuQv5Td1KMErEIEKx4aeLBCMDk39gzR/1M6vm/Q2nViifFchBPzchKiSTBv13mhZAEAMggEvsEvrQhdCB6xvKeG6uk5VgsdVGaa3nyOKDJV9PYciFhtbWubmTgiMcUTYonECsfKbiKiNObfe1+ry0vXC7PuZGqc29mwZzsvvvZTncFnuC10DQjv3XCpAEb7c778kJfQ/q9bAXWNTlemlpvA6vaoLai2aX/9j1EPnVMz+VVpaV4bDZPNxRlrZl607+FqXebuEUugSU+8U9WQnW03amCRvNsBnImsr3D9i4KsbAk+qq7ZVN+eUPDf0blAxsn2LZFW/smCLYbCGxQz5zvQhzxnl/PXkhDrvS87hTfZK0mKz2Qf5GB9o3e2qzr715Q4skCgzcngZQCY+YqgjgzFiLm2e7ljR4QhucPi4dcUkP7VKg5oc2a837II1qstxJGLeeQvN/A16YPVw3rg9vCKRw8Gwk+j+MFDcValUNRr7Qw5X5TijvCWP6LqEcLRY1mWacBJZ3Qv43E5KNYtjSv5YAWYr9TeWbialx17EXULAbjotQRu+4N2SaQT5L018NBEfzy5mUGp7/ZGVsF4I+1gtl9+a++A1h9Kzb20P2ozDn0JiJ3zEzT7BOpFeTTxmEJlpH1XVyS+d/hUB6CYGkyb6SeJanRsWzGZQpaq/nJsXxT6/BudZVCSYYCNRC+L9Qde/yx8HCQR377rTMTD7+DXywJHQIy9ew5C7hnv2XWUolG+Zjy4NzdlgIdDKRuwOqkbu7sdhvYQm9vCex3dErl7KImupThGHdKVSYA99KEsfxfTM1dW81SSMaYwcb//N7v7QV633nPNm8iXgDrFSNvtrnyZ6nyXJUHrXTXG4SyxEyradShVb5InIkh8dlNlSFlBsWRGVUqTXWGROLZI/sbepMSSaO0amYz8VkYgmU/nkrpafeiZskxHZ86gr2BhTqLz1SckGm21MYL34wyJ9ejxAHPMZpJ2Z/POmvAB+a7dVhbjZD0SnM+kWqodgEqCIdOLhBGl52C5nkgy9BilzJfeE8AI/9mrmvR2jWCkN0JoaQvyiLF/7PSonAr+tV+vuFRa/e+eSkh9cTKfE+x6o/CBznC61plzqxWMLHXFVXPkltktmS+BmSqKsVCMTM86uNwR9/DA6yoi5jIK7UV0OaEz6EKZJShMxOnIh8vshnuZRoGyfhYgRxYhul6IOn0Bqo7j16XnOHOaxvJsAPlRtxd6LFRl4qPFVulXm/koxvkrYSVUmO8dWe+ArNLJnNMps8g3UUFaQ1o1aJW6/vq/tQTs5zSx0eTjJofb4vZEsM+Yg/2kE3oSirK3R9UJv46iyZaSSQxLtHYNtawHLI6vP3/b0PxbbrNUANHBsI98L40eNnEST6eo+QbVuVC1WFyzsSM1KkRrXiGk/MOkI08bGIAY6LfvInkUlEf0Zvz5WeoE5xN8OeUwKGAph1wmbpAq7r8Y8d4TozLUVLwkObubQj6MOS39oK3fnbNdbCcJJFWC+rHqoFk9bxg3myjyq/5b4PtW6aJKgenmX3nwGErZqrpvanm2Pj58SijJCkC4i3vZxb6JkzuRWUtHd9YlTCX0pOuzBBIgsltWHUFPlqvZS5PTT0gWqL1lVwTwx/8PrKIWeDZgHIV6561xm2F+MMavRgvT0GfSA5PkgyEeeUOmtKplYBd3hg2fPqSggynLSaMG/sCUQg5C/L6yvqzMKUSb6hWedpV4fCE0uFUvnAssIx+TTMUj2MVSeZlvxi8HG+f9A6bXyvO1KDZKeSkW6znM7fZ7Dx2/cpgvqGrL6ct58Y4l00aPTgAi/Xsj62Z7k5LkcT/ZkNSQtzSuqhPlYferdjBd60YHa+oU+ns9+S/YfPm9/O5oF+Q3Np6FPB4QNtu8aLbIRXqBpByh7bQ5yqg+GTDCUF/DAa15rGef5k5vIPwfoIZthjwfLFwy6z5o12y3rrrbsvg+VyQb7KM5K5HxGeFGRx52ROcl1LhaVANSa5o9/awftO7qcWF1v7xSZiQPeeIkN1sPbi7Q4jnZru/yKaoFrKrQlW2xh6zegI64ypPcAPD8pPBGTJqTnUiZoRRSdNR0tKyklxQxeTHfwTk2iJY3XPX41a/9g8l0wUH5iZCK5AdHyeivnT5NBmDTG6IZ4fSouqb9v9YOcwnOLETcxzA0XYoFw0RR0O7JV0wiJSbgTmPBwG15Th+eCE3gkVlMPBIKzTbg7/YEMecvqckBt7B+h3fZMGMgdTzPLAunU+uCuhbPH0LeWiL0oo8BSVEJrh1cqqOjTBqgF+3xxm1CjZ5gKYmYuJQPJD3CONcQmLZ2JrO9bGY55jzGuN28jobtlk/IRIYBfJxYLYM8BcyxH722YtI93PV+gxOXwMLAn37xD8gbI4BLlo4jT+UgHBCyma23Rgmv/LRlLmfQq7TzOQXdoisuwZapbh8LI9Yet1h+FoRZF8eOM1LXd0FGRMUlwuwKM5qWStBYsHjNTdbQqKZkf7AVShk3n2wC171iUgOC49puzfSyjnYAGUMY9w5GMpnuewiR1x4joLEahxJbGz3cyA7ejMM1djKyvFVYADmFwrvgvlYiKgCNcS+6PhCdryZZMZaklYDUvAAr8I/spMGPLgOqXbf0XzCu8gu7qZ+YRrJz/42FxxRnrYd1ZFzcl+5Whyp55wniOV5EDrfH1/YExo3k3qdLX9fG7tyeNiFXjTxWfY+Y1eEtfhdsHk2pgiBzWArHx3oIRIU3E1RSLGX9o5WMXQxRk2vceYL0p+Fvvgy/Ee1doY/nXKW1/PK10a62kQ9PpsUAyn5XEWL3Kl5Rddy3gmj/QKmshFeppqztLFnOvWm0C5wLNUYTQX4hE8y0HlcBk7XKuN517XJa7hfmnEu3VTLwn8W83dMQys6PU+bT4jDWnZi6cwQ8OnebQjtK6llUkHNdIX2i8l9cYsiyt+Qn6eqbrFscYN4DRz0HmloxZ+qxm0YykKLi87b0zX2Rob99rOkdt99Cfo+jMkcf/anegGN+eEnoWwspj6FfrmY/nxxeSRp9tI3uKsW3Wmn9Yk6QU0USead/7Vv8Wb/S3rV7M+3TTFBoil5Sq4v2yAgYlLt9sBXSXpvcNyU4O/5cqZmU6DXZ+Jm7LHBXXrZoynVtLZuakibEMKPDa3hoU1HYE32yyfPC/3/Vjkqk5Y62lHYY8lo/0JwoDP+DmyV7KmJZtQZMG55YjWjKhrFN076IqLB+ReRY1lzRC/c52ht/IQuZZin3E63p1qzbuDLSkkSYCQpCeQnc0+XaG8JwPRa22dk8PXFhRyR+O/Wr0ikdyQMl3MgHdYbv+dlMG8a3E+z/7ehKICR+3uhk+BT8wuCmL2evAPl8R79Agor+XDeNq6kv9Cu1Cu4GBoFZHY14vRbZlQoeJHJPVN7lCEO0PtaA4lpPA+JdXZuOqPdsOhA2Rw807MKND6FRGVe1vfxCPACA1+pPxMPoJ5V9T2Gllm38OL/GdZwIgbb8b+N/Q4sezGOP3uULGygOAON6N9amsL6rl7yh45UKXAFyLmQZiTTQ8EZTAykXUbYCwalugq9XPC8UWav9ZFnQE0BSiCUzF1xKAOkCVyWF/Nxoey9G7VZOooc7csOaaWXSbFTtbk6K59DIfJPb3AeATq2XNVeQjdxAqMwzsVXBQ85epenI7h12XmfFfNItyNP2SzJKPZs0YLUe6LfUPDJi8Qs/LbOCFCpUAh4cqQGFdUHdDCf3ncQcNG/3vUqUQ3M6zw69f+3wAAAGD/5PtgmiPrAAHXIoDwAQCEcOk2scRn+wIAAAAABFla',validate=True);assert h(extra)=='bf916a7eddaa833035bb4cc45848c57bd7a5a837e0f71a524b117dc84d77fa9b'
with tarfile.open(fileobj=io.BytesIO(extra),mode='r:xz')as t:
 rows={l.split('  ',1)[1]:l.split('  ',1)[0]for l in t.extractfile('SHA256SUMS').read().decode().splitlines()};m=t.getmembers();assert all(z.isfile()and not P(z.name).is_absolute()and '..'not in P(z.name).parts for z in m);assert set(rows)==set(t.getnames())-{'SHA256SUMS'};sr={}
 for n,sh in rows.items():
  d=t.extractfile(n).read();assert h(d)==sh
  if n.startswith(('sources/','audit/')):
   dst=p/n;assert not dst.exists();dst.write_bytes(d)
  else:sr=json.loads(d)
 assert len(sr)==2
 for x,xp in sr.items():
  assert x not in j['research_raw'] and x not in j['expected'];assert all(k in j['research_raw']or k.startswith('Mathlib.') for k in xp['imports']);j['expected'][x]=xp;j['order'].append(x)
j['scope']='R14: restored R13 two retained K objects verbatim; exactly two former rows remain (one prior audit binder only, one never started), plus two independent new same-actual-full-sender original center/graph-rank identities. No accepted recompilation.'
(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n');ff=sorted(f for f in p.rglob('*')if f.is_file() and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(h(f.read_bytes())+'  '+f.relative_to(p).as_posix()+'\n'for f in ff));print('H3_R14_REDUCED_TWO_PLUS_TWO_ON_71_ACCEPTED_NATIVE',j['order'])
PYAUDITR14
get e98a6677d76577ba5fa9f01ee493d878ed8dbf88 H3-U2-Seven-True-Open-Rank-Original-Sender-Sphere-Receipt-Common-Spectral-Point-And-Independent-Mark-Permutation-Candidates-With-Only-Two-Exact-Previously-Verified-Raw-Inputs-Dec28.tar.xz R16-input 50896
get 545bbe00da7168fa51aa5aecface4d974adc9a95 H3-U2-Public-Three-Original-Physical-Full-Rank-Mark-Equivalences-The-Actual-Nodal-Ambient-And-All-Receiver-And-Sender-Equations-Using-Only-Existing-Immutable-Providers-Dec28.tar.xz PA-prior-meta-only 21096
python3 - <<'PYR16PACK'
from pathlib import Path as P,PurePosixPath
import io,tarfile,json,hashlib,gzip
p=P('capsule');j=json.loads((p/'plan.json').read_text());H=lambda b:hashlib.sha256(b).hexdigest()
pack=P('R16-input.download').read_bytes();assert len(pack)==50896 and H(pack)=='42073bc84f47df4882b51cb02d0b59b86d7f10db6585b9363d35d6b7b711869f'
def entry(src):
 with tarfile.open(fileobj=io.BytesIO(src),mode='r:xz')as t:
  names=t.getnames();assert len(names)==len(set(names));rows={l.split('  ',1)[1]:l.split('  ',1)[0]for l in t.extractfile('SHA256SUMS').read().decode().splitlines()};assert set(rows)==set(names)-{'SHA256SUMS'}
  for n,h in rows.items():
   q=PurePosixPath(n);assert not q.is_absolute()and'..'not in q.parts
   b=t.extractfile(n).read();assert H(b)==h;yield n,b,h
assert len(j['research_raw'])==71 and len(j['order'])==4
for n,b,h in entry(pack):
 if n.startswith('prior/'):
  k=P(n).stem;f=p/'raw'/(k+'.olean')
  if k in j['research_raw']:assert j['research_raw'][k]==h and H(f.read_bytes())==h
  else:assert not f.exists();f.write_bytes(b);j['research_raw'][k]=h
 elif not n.startswith('prior-source/'):
  f=p/n;assert not f.exists();f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(b)
q=json.loads((p/'seven-new-and-two-previously-accepted-physical-reuse-only.json').read_text());by=q['expected'];assert len(by)==7 and len(j['research_raw'])==72
pack2=P('PA-prior-meta-only.download').read_bytes();assert len(pack2)==21096 and H(pack2)=='5c8d92783f5c7c44ae74ae03353366cf5bacca203251f0a256d68cb355c5ae07';sel=json.loads(next(b for n,b,h in entry(pack2)if n=='original-3-physical-full-r-restore-plan.json'))
assert len(list(gzip.open(p/'all-actual-standard-and-runtime-facets-r2.tsv.gz','rt')))==22164
j.update(expected=by,order=list(by),terminal=list(by)[-1],scope='Actual compact native sender and true physical receiver rank in one Euclidean patch, one regular spectral chart point, exact unrounded quotient rank formula and one full-r finite mark relabelling over the SAME original field. Seven new proof objects, ten statements. Two exact prior raw (one already R5) and all previously accepted R13 physical range data; no recompilation of old studies.',recursive_standard_and_runtime_modules=4440,all_present_compiler_facets=26640,all_absent_compiler_facets=0,actual_compiler_facet_bytes=sel['standard_total_bytes'])
prev=set(j['research_raw'])
for n,z in by.items():
 assert all(m in prev or m.startswith(('Mathlib.','Init.','Std.','Lean.'))for m in z['imports'])and n not in prev
 assert z['source_sha256']==H((p/'sources'/(n+'.lean')).read_bytes()) and z['audit_sha256']==H((p/'audit'/(n+'.audit.lean')).read_bytes())
 prev.add(n)
j['expected']=by;(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n')
print('U2_PART_A_VERIFIED_72_OLD_SEVEN_NEW_NO_ROUTINE_PROOF_REPETITION',len(j['order']),len(j['research_raw']))

import urllib.request,time
root='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'
def get(commit,path,size=None,limit=None):
 url=root+commit+'/'+path;maxsize=(size if size is not None else limit);assert isinstance(maxsize,int)and 0<maxsize<=8320000
 for k in range(4):
  try:
   with urllib.request.urlopen(urllib.request.Request(url,headers={'Accept-Encoding':'identity'}),timeout=65)as res:
    data=res.read(maxsize+1);assert len(data)<=maxsize and (size is None or len(data)==size);return data
  except (OSError,AssertionError) as e:
   print('H3_ORIGINAL_IMMUTABLE_READ_RETRY',path,k+1,repr(e),flush=True)
   if k==3:raise
   time.sleep(2**k)
# 29238 original U4 facet hash records; only the extra 4476 are selected.
inherited=list(gzip.open(p/'all-actual-standard-and-runtime-facets-r2.tsv.gz','rt'));assert len(inherited)==22164;u4={}
for kk in ('old_U4_pin1','old_U4_pin2'):
 q=sel[kk];
 if 'parts'not in q:b=get(q['commit'],q['path'],size=q['size'])
 else:b=b''.join(get(q['commit'],q['path']+str(i).zfill(3),limit=q['size'])for i in range(q['parts']))
 assert len(b)==q['size']and H(b)==q['sha256'];
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
  member=next(m for m in t if m.name.removeprefix('./')==q['member'].removeprefix('./'));tab=t.extractfile(member).read();assert H(tab)==q['member_sha256'];
 for l in gzip.decompress(tab).decode().splitlines():
  z,s,k=l.split('\t');assert k not in u4;u4[k]=(s,z)
assert len(u4)==29238;delta=[];sufs=['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean'];
for n,o in sel['new_standard_origins'].items():
 for ext in sufs:
  sz,hs=u4[n.replace('.','/')+ext];delta.append('\t'.join((n,o,ext,sz,hs))+'\n')
rows=sorted(inherited+delta);std=''.join(rows).encode();assert len(rows)==26640 and H(std)==sel['standard_table_26640_raw_sha256']
with gzip.GzipFile(filename='',fileobj=(p/'all-actual-standard-and-runtime-facets-r2.tsv.gz').open('wb'),mode='wb',mtime=0)as f:f.write(std)

mods={l.split('\t')[0]for l in rows};assert len(mods)==4440
for z in by.values():assert all(m in mods for m in z['imports']if m.startswith('Mathlib.'))
(p/'mathlib-cache-roots.txt').write_text('\n'.join(sel['mathlib_direct'])+'\n')
files=sorted(x for x in p.rglob('*')if x.is_file()and x!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(H(x.read_bytes())+'  '+x.relative_to(p).as_posix()+'\n'for x in files));print('U2_R16_26640_ACTUAL_FACETS_ZERO_LARGE_NATIVE_ARCHIVES',len(rows),len(by))
PYR16PACK
get 78bf21e849e0f5ef464a2fa7e58d8a22d1729f7a Returns/161619645637-H3-U2-R14a-All-Four-Original-Same-Physical-Owner-20261228.tar.xz.b64.txt R14a-r17 480000
get 7cc003f97fab887d9d6683d2a9c48212e23af6c3 Returns/161628239197-H3-U2-R15b-Actual-Original-Dependent-Sum-Kernel-20261228.tar.xz.b64.txt R15b-actual 85000
get a52e35939b6357d97e73aabd59676dd7b1e5650c Returns/161628239155-H3-U2-R16-Actual-Two-Regular-Open-Independent-Points-20261228.tar.xz.b64.txt R16-actual 150000
get eec419ccfb280a0833f6bed6ca84f3024621a79e H3-U2-Ten-Remaining-Same-Witness-Unrounded-Rank-And-Full-Mark-Original-Open-Candidates-After-Three-New-Independent-K-Receipts-R17-Dec28.tar.xz R17-actual-input 15704
python3 - <<'PYR17ACTUAL'
from pathlib import Path as P,PurePosixPath
import json,hashlib,base64,io,tarfile
p=P('capsule');j=json.loads((p/'plan.json').read_text());H=lambda b:hashlib.sha256(b).hexdigest()
def members(payload):
 with tarfile.open(fileobj=io.BytesIO(payload),mode='r:xz')as t:
  ns=t.getnames();assert len(ns)==len(set(ns));d={x.split('  ',1)[1]:x.split('  ',1)[0]for x in t.extractfile('SHA256SUMS').read().decode().splitlines()};assert set(d)==set(ns)-{'SHA256SUMS'}
  for n,h in d.items():
   q=PurePosixPath(n);assert not q.is_absolute()and'..'not in q.parts;b=t.extractfile(n).read();assert H(b)==h;yield n,h,b
assert len(j['research_raw'])==72 and len(j['order'])==7
returns=[('R14a-r17',285836,'e3153aff488b7ecdc5333db41c3bb1a7367ed021982984dc23836fc12a8be5c5',{'30f13ec07bdbd3fd5f842bf57f73c711429dc81283ff415ea8d2ae0fbf3e5878','d7db369ba04c9b5453a2b1bf919d10a8754e294950577a15efe3f1a09d270595','fb5db42f99d8ac0dca08a1b85fa89b769bb06dd39b0127e416c6b46c3bfd31c9','32dfcffb7838739eabf9b9cef85700b8bdf5041fa1826efaf3f34b4652de841e'}),('R15b-actual',47696,'26098ebe650f2a39b101630b4cf413c7c8eaa52124bc2af550b3a3790eaef266',{'59e66d03a6f37adfbdde03aabe8740ae7b33d32f4b3923375efb5d7ab29d4972'}),('R16-actual',91816,'86400537e0e1c03879da0d4eaeca7dfdd32fddf73a6a1e27bcc2305980d32f97',{'c56451abb1154acf65ded7ac999f43d5c89ed0a218e15f4609a4f743b6bc96ad','cd3c77bcca93a48730db50d1388d55803161143c4b7b27ab63ad9f1c5bb91f1c'})]
for filename,size,fixed,expected in returns:
 b=base64.b64decode(b''.join(P(filename+'.download').read_bytes().split()),validate=True);assert len(b)==size and H(b)==fixed;seen=set()
 for n,h,d in members(b):
  if n.startswith('accepted/')and n.endswith('.olean'):
   k=P(n).stem;o=p/'raw'/(k+'.olean');assert k not in j['research_raw'] and not o.exists() and h in expected;seen.add(h);o.write_bytes(d);j['research_raw'][k]=h
 assert seen==expected
assert len(j['research_raw'])==79
box=P('R17-actual-input.download').read_bytes();assert len(box)==15704 and H(box)=='2000822180e278eb522eee3197e5f6aaf026df60c309731a6e749c27de5c87a0'
for n,h,b in members(box):
 f=p/n
 if f.suffix=='.lean':assert not (p/'raw'/(f.name.removesuffix('.audit.lean').removesuffix('.lean')+'.olean')).exists()
 f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(b)
q=json.loads((p/'ten-only-unaccepted-after-r15b-and-r16-genuine-receipts.json').read_text());assert len(q)==10
prev=set(j['research_raw']);std={l.split('\t')[0] for l in __import__('gzip').open(p/'all-actual-standard-and-runtime-facets-r2.tsv.gz','rt')}
for k,z in q.items():
 assert k not in prev and set(z['imports'])<=prev|std,(k,set(z['imports'])-prev-std)
 assert H((p/'audit'/(k+'.audit.lean')).read_bytes())==z['audit_sha256']and H((p/'sources'/(k+'.lean')).read_bytes())==z['source_sha256'];prev.add(k)
j.update(expected=q,order=list(q),terminal=list(q)[-1],scope='Ten remaining actual originals only; original R15b kernel/R16 original spectral-line and independent points already accepted and not replayed. R14a’s four original donors and 72 other parents. Explicit rank open as the union of all finite independent original image columns, not an identical timeout retry.')
(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n');ff=sorted(x for x in p.rglob('*')if x.is_file()and x!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(H(x.read_bytes())+'  '+x.relative_to(p).as_posix()+'\n'for x in ff));print('U2_R17_PREFLIGHT_TEN_TARGETS_79_OLD_26640_FACETS_NO_REPEAT',len(j['order']),len(j['research_raw']),len(std))
PYR17ACTUAL
get 4b18f5be960106ea1f30fedc6424a5c9c581ebc5 Returns/161633249023-H3-U2-R17-Actual-Five-Original-Regular-Transforms-20261228.tar.xz.b64.txt R17-actual 418000
get b4a3815d10786bed471d1af3980402e0df66eb1f H3-U2-Actual-Same-Pzero-Chart-Five-Remaining-With-Common-Original-Owner-Sum-Sender-Payments-And-Genuine-All-Direction-Open-On-The-Single-Raw-Roster-R18-Dec28.tar.xz R18-actual-input 14216
python3 - <<'PYR18ACTUAL'
from pathlib import Path as P,PurePosixPath
import json,hashlib,base64,io,tarfile
p=P('capsule');j=json.loads((p/'plan.json').read_text());H=lambda b:hashlib.sha256(b).hexdigest()
def members(payload):
 with tarfile.open(fileobj=io.BytesIO(payload),mode='r:xz')as t:
  ns=t.getnames();assert len(ns)==len(set(ns));d={x.split('  ',1)[1]:x.split('  ',1)[0]for x in t.extractfile('SHA256SUMS').read().decode().splitlines()};assert set(d)==set(ns)-{'SHA256SUMS'}
  for n,h in d.items():
   q=PurePosixPath(n);assert not q.is_absolute()and'..'not in q.parts;b=t.extractfile(n).read();assert H(b)==h;yield n,h,b
assert len(j["research_raw"])==79 and len(j["order"])==10
returns=[('R17-actual', 275904, '58e61e222f0dd5516a7fade07fab9e04a23095546dd62721f80407273ba7f84c', ('157861734f93ef1e130d0bb6b34dad0ff17ed1bd3414bf9702f592ec9350d435', '2258843185845d07a5b81b1c7c77f3890fb652a8a28b4fa95b6ac19772509b2a', '39a482a930234ab6a4d1f9e2637808b0bbd19d3303599d9f89fdd7d95dfd9dab', '3a55f969431e9b32389714a06492ae10ae073b953daefd782b8028df640966a3', 'df5ab9f3ebbaed0bf0ecb5f9b92dd4fb1d3287ebc9f87e584f6573e778f2b374'))]
for filename,size,fixed,expected in returns:
 b=base64.b64decode(b''.join(P(filename+'.download').read_bytes().split()),validate=True);assert len(b)==size and H(b)==fixed;seen=set()
 for n,h,d in members(b):
  if n.startswith('accepted/')and n.endswith('.olean'):
   k=P(n).stem;o=p/'raw'/(k+'.olean');assert k not in j['research_raw'] and not o.exists() and h in expected;seen.add(h);o.write_bytes(d);j['research_raw'][k]=h
 assert seen==set(expected)
assert len(j['research_raw'])==84
box=P('R18-actual-input.download').read_bytes();assert len(box)==14216 and H(box)=='cf8c62ae76d2ab3026e1e362bc332f9bee5c72388de6441f5ee554dc7b791d39'
for n,h,b in members(box):
 f=p/n
 if f.suffix=='.lean':assert not (p/'raw'/(f.name.removesuffix('.audit.lean').removesuffix('.lean')+'.olean')).exists()
 f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(b)
q=json.loads((p/'R18-reuse-five-and-physical-next-exacts.json').read_text());assert len(q)==10
prev=set(j['research_raw']);std={l.split('\t')[0] for l in __import__('gzip').open(p/'all-actual-standard-and-runtime-facets-r2.tsv.gz','rt')}
for k,z in q.items():
 assert k not in prev and set(z['imports'])<=prev|std,(k,set(z['imports'])-prev-std)
 assert H((p/'audit'/(k+'.audit.lean')).read_bytes())==z['audit_sha256']and H((p/'sources'/(k+'.lean')).read_bytes())==z['source_sha256'];prev.add(k)
j.update(expected=q,order=list(q),terminal=list(q)[-1],scope='Only five corrected remaining R17 stages and five shared/really physical next raw-parameter stages; original R17 five K-certified actuals accepted unchanged, not replayed.')
(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n');ff=sorted(x for x in p.rglob('*')if x.is_file()and x!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(H(x.read_bytes())+'  '+x.relative_to(p).as_posix()+'\n'for x in ff));print('U2_R18_PREFLIGHT_TEN_TARGETS_84_OLD_26640_FACETS_NO_REPEAT',len(j['order']),len(j['research_raw']),len(std))
PYR18ACTUAL
get 4633fb8895e3536ff227651534567f6200d5fb13 Returns/161638501999-H3-U2-R18-Actual-Four-Native-Same-Regular-Chart-20261228.tar.xz.b64.txt u2-r18-passed 431000
get a553688382a8e42363c452103807687750b426a4 H3-U2-Six-Actual-Original-Eigenmark-Steps-At-One-Full-Physical-Chart-Including-The-Shared-Unrounded-Free-Or-Small-Native-Spectral-Supplier-Only-R19-Dec28.tar.xz u2-r19-input 11856
get 84fb1e9c94b1a600697798b17269463a40799da4 H3-U2-Exactly-Six-Previously-Accepted-Spectral-Eigenmark-And-Normalized-Anchor-Raw-For-Both-The-Original-Free-And-NoFree-Charts-Dec28.tar.xz.part000 u2-prior-spectral-0 49152
get 84fb1e9c94b1a600697798b17269463a40799da4 H3-U2-Exactly-Six-Previously-Accepted-Spectral-Eigenmark-And-Normalized-Anchor-Raw-For-Both-The-Original-Free-And-NoFree-Charts-Dec28.tar.xz.part001 u2-prior-spectral-1 49152
get 84fb1e9c94b1a600697798b17269463a40799da4 H3-U2-Exactly-Six-Previously-Accepted-Spectral-Eigenmark-And-Normalized-Anchor-Raw-For-Both-The-Original-Free-And-NoFree-Charts-Dec28.tar.xz.part002 u2-prior-spectral-2 49152
get 84fb1e9c94b1a600697798b17269463a40799da4 H3-U2-Exactly-Six-Previously-Accepted-Spectral-Eigenmark-And-Normalized-Anchor-Raw-For-Both-The-Original-Free-And-NoFree-Charts-Dec28.tar.xz.part003 u2-prior-spectral-3 49152
get 84fb1e9c94b1a600697798b17269463a40799da4 H3-U2-Exactly-Six-Previously-Accepted-Spectral-Eigenmark-And-Normalized-Anchor-Raw-For-Both-The-Original-Free-And-NoFree-Charts-Dec28.tar.xz.part004 u2-prior-spectral-4 49152
get 84fb1e9c94b1a600697798b17269463a40799da4 H3-U2-Exactly-Six-Previously-Accepted-Spectral-Eigenmark-And-Normalized-Anchor-Raw-For-Both-The-Original-Free-And-NoFree-Charts-Dec28.tar.xz.part005 u2-prior-spectral-5 49152
get 84fb1e9c94b1a600697798b17269463a40799da4 H3-U2-Exactly-Six-Previously-Accepted-Spectral-Eigenmark-And-Normalized-Anchor-Raw-For-Both-The-Original-Free-And-NoFree-Charts-Dec28.tar.xz.part006 u2-prior-spectral-6 49152
get 84fb1e9c94b1a600697798b17269463a40799da4 H3-U2-Exactly-Six-Previously-Accepted-Spectral-Eigenmark-And-Normalized-Anchor-Raw-For-Both-The-Original-Free-And-NoFree-Charts-Dec28.tar.xz.part007 u2-prior-spectral-7 9232
python3 - <<'PYR19ONLY'
from pathlib import Path as P,PurePosixPath
import json,hashlib,base64,tarfile,io,gzip
p=P('capsule');j=json.load(open(p/'plan.json'));assert len(j['research_raw'])==84;H=lambda x:hashlib.sha256(x).hexdigest()
def validated(data):
 with tarfile.open(fileobj=io.BytesIO(data),mode='r:xz')as t:
  ns={m.name:m for m in t if m.isfile()};d={l.split('  ',1)[1]:l.split('  ',1)[0]for l in t.extractfile('SHA256SUMS').read().decode().splitlines()};assert set(d)|{'SHA256SUMS'}==set(ns);out={}
  for n,h in d.items():
   q=PurePosixPath(n);b=t.extractfile(ns[n]).read();assert H(b)==h and not q.is_absolute()and'..'not in q.parts;out[n]=b
  return out
def put(n,b):
 f=p/'raw'/(n+'.olean');assert n not in j['research_raw']and not f.exists();f.write_bytes(b);j['research_raw'][n]=H(b)
prev=base64.b64decode(b''.join(P('u2-r18-passed.download').read_bytes().split()),validate=True);assert len(prev)==290756 and H(prev)=='531d5ded3972f36ef13737a9de9f7fc4c6e3fb02233a6882c1ccb81940381c98'
v=validated(prev);old={P(n).stem:b for n,b in v.items()if n.startswith('accepted/')and n.endswith('.olean')};assert len(old)==4 and {H(b)for b in old.values()}=={'7c133b1a9cf8a8fd16d54e5bd1be81b29d5ff5db73493dcbd24fe915cb34d1df','4bd6f6c0017c0aa0765580d9a3279965d866d642352897cd0a8647d1a1f6d2fa','02bd7118a3c331d72e8d88c40e935adba8a973f1d0ee1e4923d01c396fce8d1d','df6415ce3b6f5da6b98defb136a0d2caef9b8f96799e2faeabb8b8ced7be9e97'}
for n,b in old.items():put(n,b)
pack=P('u2-r19-input.download').read_bytes();assert len(pack)==11856 and H(pack)=='13cf03802eafb53f9412d945fe123c2f7d47c498c55d62935e1ce851abff53f9'
v=validated(pack)
for n,b in v.items():
 f=p/n;assert not (p/'raw'/(f.name.removesuffix('.audit.lean').removesuffix('.lean')+'.olean')).exists();f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(b)
g=json.loads(v['only-six-genuine-native-regular-spectral-providers.json']);parts=[]
for i,(n,sz,h)in enumerate(g['parts']):
 b=P(f'u2-prior-spectral-{i}.download').read_bytes();assert len(b)==sz and H(b)==h;parts.append(b)
pack=b''.join(parts);assert len(pack)==353296 and H(pack)==g['sha256'];v=validated(pack)
for n,h in g['objects'].items():
 b=v['raw/'+n+'.olean'];assert H(b)==h;put(n,b)
assert len(j['research_raw'])==94
q=json.loads((p/'r19-six-only-to-one-physical-regular-mark-table.json').read_text());prev=set(j['research_raw']);std={l.split('\t')[0]for l in gzip.open(p/'all-actual-standard-and-runtime-facets-r2.tsv.gz','rt')}
for n,z in q.items():
 assert set(z['imports'])<=prev|std,(n,set(z['imports'])-prev-std);assert n not in prev;prev.add(n);assert H((p/'sources'/(n+'.lean')).read_bytes())==z['source_sha256']and H((p/'audit'/(n+'.audit.lean')).read_bytes())==z['audit_sha256']
j.update(expected=q,order=list(q),terminal=list(q)[-1],scope='Original normalized full spectral point only, same omega/L and all unrounded original directions; allow nonzero free outputs using one common native provider. Four R18 objects and six old native eigen APIs as immutable inputs, no rerun.');(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n');fs=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(H(f.read_bytes())+'  '+f.relative_to(p).as_posix()+'\n'for f in fs));print('U2_R19_94_OLD_RAW_4440_MODULES_ALL_26640_FACETS_SIX_TRUE_SPECTRAL_CONSUMERS_ONLY',len(j['research_raw']),len(std),len(q),flush=True)
PYR19ONLY
cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh
