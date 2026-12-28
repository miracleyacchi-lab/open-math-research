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
get 545bbe00da7168fa51aa5aecface4d974adc9a95 H3-U2-Public-Three-Original-Physical-Full-Rank-Mark-Equivalences-The-Actual-Nodal-Ambient-And-All-Receiver-And-Sender-Equations-Using-Only-Existing-Immutable-Providers-Dec28.tar.xz actual-fullr-input 21096
python3 - <<'PYACTUALFULLRMARKS'
from pathlib import Path as P,PurePosixPath
import subprocess,sys,os,urllib.request,time,concurrent.futures,tarfile,gzip,hashlib,json,io,shutil
p=P('capsule');root='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/';H=lambda b:hashlib.sha256(b).hexdigest();h=lambda f:hashlib.file_digest(f.open('rb'),'sha256').hexdigest();pack=P('actual-fullr-input.download');assert pack.stat().st_size==21096 and h(pack)=='5c8d92783f5c7c44ae74ae03353366cf5bacca203251f0a256d68cb355c5ae07';
with tarfile.open(pack,'r:xz')as t:
 names=t.getnames();assert len(names)==len(set(names));rows={l.split('  ',1)[1]:l.split('  ',1)[0]for l in t.extractfile('SHA256SUMS').read().decode().splitlines()};assert set(rows)==set(names)-{'SHA256SUMS'}
 for name,sha in rows.items():
  q=PurePosixPath(name);assert not q.is_absolute()and '..'not in q.parts;dat=t.extractfile(name).read();assert H(dat)==sha;dst=p/q;assert not dst.exists();dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(dat)
plan=json.loads((p/'plan.json').read_text());sel=json.loads((p/'original-3-physical-full-r-restore-plan.json').read_text());flat=p/'raw';keep=sel['old_R5_overlap'];assert len(keep)==38 and all(plan['research_raw'][k]==v for k,v in keep.items());# Remove only the run's temporary copies of unused R5 donors, not any originals.
for name in set(plan['research_raw'])-keep.keys():(flat/(name+'.olean')).unlink()
actual=dict(keep)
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
for idx,g in enumerate(sel['native']):
 tmp=P('actual-sparse-provider-'+str(idx));wanted={m.removeprefix('./'):(n,raw,sz) for n,m,raw,sz in g['objects']};seen=set();assert len(wanted)==len(g['objects']);
 def member(m,b):
  n,hs,sz=wanted[m];assert m not in seen and n not in actual and len(b)==sz and H(b)==hs;assert n.isidentifier();dest=flat/(n+'.olean');assert not dest.exists();dest.write_bytes(b);actual[n]=hs;seen.add(m)
 if g['kind']=='public_split_zstd':
  def piece(d):
   b=get(g['commit'],g['path']+d['name'],size=d['bytes']);assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==d['git_blob'];return b
  parts=g['parts'];ch=hashlib.sha256();
  with tmp.open('xb') as out,concurrent.futures.ThreadPoolExecutor(max_workers=4)as ex:
   for start in range(0,len(parts),4):
    for b in ex.map(piece,parts[start:start+4]):ch.update(b);out.write(b)
  assert ch.hexdigest()==g['archive_sha256'];cp=subprocess.Popen(['zstd','-dc','--no-progress',str(tmp)],stdout=subprocess.PIPE)
  try:
   with tarfile.open(fileobj=cp.stdout,mode='r|')as t:
    for v in t:
     m=v.name.removeprefix('./')
     if m in wanted:
      assert v.isfile()and v.size==wanted[m][2];member(m,t.extractfile(v).read())
   while cp.stdout.read(131072):pass
   assert cp.wait()==0
  finally:
   cp.stdout.close()
   if cp.poll() is None:cp.terminate();cp.wait()
  tmp.unlink()
 else:
  dat=get(g['commit'],g['path'],size=g['bytes']);assert H(dat)==g['archive_sha256'];
  with tarfile.open(fileobj=io.BytesIO(dat),mode='r:xz')as t:
   for v in t:
    m=v.name.removeprefix('./')
    if m in wanted:
     assert v.isfile()and v.size==wanted[m][2];member(m,t.extractfile(v).read())
 assert seen==wanted.keys();print('H3_PHYSICAL_SPARSE_ORIGINS',g['archive'],len(seen),g['archive_sha256'],flush=True)
assert len(actual)==104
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
plan.update(research_raw=actual,expected=sel['expected'],order=sel['order'],terminal=sel['order'][-1],scope='Small-chart p0 only: SAME FULL r marks (not padded), genuine ambient and every selected postcut polar; original postmark kernel and quotient and full fourteen. Conditional on stated regular+physical center, not yet global existence. No accepted object recompiled.',recursive_standard_and_runtime_modules=4440,all_present_compiler_facets=26640,all_absent_compiler_facets=0,actual_compiler_facet_bytes=sel['standard_total_bytes']);
(p/'plan.json').write_text(json.dumps(plan,indent=1)+'\n');(p/'mathlib-cache-roots.txt').write_text('\n'.join(sel['mathlib_direct'])+'\n');files=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(h(f)+'  '+f.relative_to(p).as_posix()+'\n'for f in files));print('H3_EXACT_REAL_FULL_R_SAME_MARK_SUPPLIES',len(actual),len(rows),len(plan['order']),plan['actual_compiler_facet_bytes'],flush=True)
PYACTUALFULLRMARKS
python3 - <<'PYFIXPA1'
from pathlib import Path as P
import json,hashlib
p=P('capsule');j=json.loads((p/'plan.json').read_text());assert len(j['order'])==3 and len(j['research_raw'])==104
h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
for n in j['order']:
 f=p/'sources'/(n+'.lean');s=f.read_text()
 if n.startswith('OneRegularPZero'):
  old='''   rw [Fintype.card_fin]
   have a:=size
   simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at a
   omega'''
  new='''   rw [Fintype.card_fin]
   change Fintype.card (M2PartialLabels6592135 (B+1) u u ⊕ ((Set.range p)ᶜ:Set (Fin (B+1))))=r
   rw [card]
   have a:=size
   simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at a
   omega''';assert old in s;s=s.replace(old,new)
  old='''     simpa only [LinearMap.pi_apply,right_apply,y,pos,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,Pi.zero_apply,take,LinearMap.coe_mk,AddHom.coe_mk] using hh''';assert old in s;s=s.replace(old,'''     simp only [LinearMap.pi_apply,right_apply,Pi.zero_apply] at hh
     change (∑j,py (idx.symm (idx (.inl (.inl (lab i))))) j*F j (axis a))=0 at hh
     rw [Equiv.symm_apply_apply] at hh
     exact hh''')
  old='''     change (∑l,x (idx (.inl (.inl (lab i)))) l*F j l)=0 at hh''';assert old in s;s=s.replace(old,'''     simp only [LinearMap.pi_apply,left_apply,Pi.zero_apply] at hh
     change (∑l,x (idx (.inl (.inl (lab i)))) l*F j l)=0 at hh''')
 elif n.startswith('TheFirstRealDirection'):
  old='''   simpa only [z,L,LinearMap.lsum_apply,Submodule.subtype_apply] using h''';assert old in s;s=s.replace(old,'''   simpa only [z,L,LinearMap.lsum_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,Submodule.subtype_apply] using h''')
 else:
  assert n.startswith('TheVerySameAllRank')
  old=" refine ⟨(E.finrank_map_eq Z').symm.trans ((congrArg (finrank ℂ ·) zmap).trans dz),?_,?_,?_⟩";new=""" have zk:finrank ℂ Z'=t:=by
   calc
     finrank ℂ Z' = finrank ℂ (Z'.map E.toLinearMap) := (E.finrank_map_eq Z').symm
     _ = finrank ℂ Z := by rw [zmap]
     _ = t := dz
 refine ⟨zk,?_,?_,?_⟩""";assert old in s;s=s.replace(old,new)
  old="   have deq:finrank ℂ D=finrank ℂ D':=dmap ▸ e.finrank_map_eq D'";new="""   have deq:finrank ℂ D=finrank ℂ D':=by
     calc
       finrank ℂ D = finrank ℂ (D'.map e.toLinearMap) := by rw [dmap]
       _ = finrank ℂ D' := e.finrank_map_eq D'""";assert old in s;s=s.replace(old,new)
 f.write_text(s);j['expected'][n]['source_sha256']=h(f)
j['scope']='PA2 only actual PA1 failed proof terms at genuine 104 original native/26640 standard facets; no new hypotheses or weaker statement; all three unchanged exact-type audits and fresh independent K.'
(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n');files=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(h(f)+'  '+f.relative_to(p).as_posix()+'\n'for f in files));print('H3_PA2_KEEP_ALL_104_ORIGINALS_ONLY_FIX_THE_OBSERVED_TRUSTED_FORMULA_AND_EXPLICIT_PHYSICAL_DIMENSION',len(j['order']),len(j['research_raw']))
PYFIXPA1
cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh
