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
cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh
