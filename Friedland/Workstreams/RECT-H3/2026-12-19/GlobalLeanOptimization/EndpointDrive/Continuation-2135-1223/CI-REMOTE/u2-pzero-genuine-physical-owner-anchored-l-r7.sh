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
python3 - <<'PYR6FIX'
from pathlib import Path as P
import json,hashlib
p=P('capsule');plan=json.loads((p/'plan.json').read_text());n=plan['terminal']
def h(f):return hashlib.sha256(f.read_bytes()).hexdigest()
for phase,folder,tail in [('source','sources','.lean'),('audit','audit','.audit.lean')]:
 f=p/folder/(n+tail);k=phase+'_sha256';assert h(f)==plan['expected'][n][k]
 s=f.read_text();old='(Pi.single (0:Fin (B+1)) (1:ℂ))';new='(Pi.single (0:Fin (B+1)) (1:ℂ):Fin (B+1)→ℂ)'
 assert s.count(old)==1;s=s.replace(old,new)
 if phase=='audit':
  assert s.count('*ᵥx')==2;s=s.replace('*ᵥx','*ᵥ_audit_x')
 f.write_text(s);plan['expected'][n][k]=h(f)
 print('H3_ACTUAL_R6_PIN',phase,h(f))
plan['scope']+='; R5 native explicit Fin(B+1)→ℂ scalar pivot family annotation only, independent audited mulVec binder repaired'
(p/'plan.json').write_text(json.dumps(plan,indent=1)+'\n')
seq=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS')
(p/'SHA256SUMS').write_text(''.join(h(f)+'  '+f.relative_to(p).as_posix()+'\n'for f in seq))
PYR6FIX
python3 - <<'PYR7FIX'
from pathlib import Path as P
import json,hashlib
p=P('capsule');plan=json.loads((p/'plan.json').read_text());n=plan['terminal'];f=p/'sources'/(n+'.lean')
h=lambda s:hashlib.sha256(s.read_bytes()).hexdigest()
assert h(f)=='6d95808de7fd60bc8b073f5255679f05dadadbcc05f32c37deb61b361d433a31'
s=f.read_text()
a='simpa only [Fintype.card_prod,Fintype.card_fin] using fullR.symm'; assert s.count(a)==1;s=s.replace(a,'simpa only [Set.finrank,Fintype.card_prod,Fintype.card_fin] using fullR.symm')
a='   apply (LinearMap.ker_eq_bot).mp';assert s.count(a)==1;s=s.replace(a,'   change Function.Injective (C i).mulVecLin\n   apply (LinearMap.ker_eq_bot (f:=(C i).mulVecLin)).mp')
a=' simpa only [e,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply,g,C,F,Matrix.submatrix_apply,id_eq,Matrix.of_apply] using read (nums j) x'
assert s.count(a)==1;s=s.replace(a,''' have reindex :
    (Matrix.of fun (o:M2OwnerOut6592135 (B+1) H)(h:Fin H)=>eval ω (m2PhysOwnerGen6592135 v (lab j) h o)).submatrix ord _root_.id=C j:=by
   ext row h
   rfl
 have terminal:=read (nums j) x
 simp only [e,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] at terminal
 rw [reindex] at terminal
 exact terminal''')
f.write_text(s);plan['expected'][n]['source_sha256']=h(f)
assert h(p/'audit'/(n+'.audit.lean'))=='f4bb2b7e40f449089aab511465bcdffac2fe701bdddfddcbf2f664bd56638391'
(p/'plan.json').write_text(json.dumps(plan,indent=1)+'\n')
seq=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS')
(p/'SHA256SUMS').write_text(''.join(h(f)+'  '+f.relative_to(p).as_posix()+'\n'for f in seq))
print('H3_ACTUAL_R7_THREE_OBSERVED_DIAGNOSTICS',h(f),plan['expected'][n]['audit_sha256'])
PYR7FIX
cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh
