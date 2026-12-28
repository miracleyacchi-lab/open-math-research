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
plan=json.loads((p/'plan.json').read_text());sel=json.loads((p/'original-3-physical-full-r-restore-plan.json').read_text());flat=p/'raw';keep={'CauchyPlus': 'b462d3740020683b9ccb789202a3fccbd937e451d1a7cfbd2d549de773cf272d', 'ContactColumns': 'b6b08ae2dbc38d4a28740692c554e3afa795edd850b19753528ec94335ff1f5a', 'ContactOpen': '8fff6d48ccdb6a4b70850a2a76ad7b73a63947f59299464537d200a32dc8ca64', 'NodalGeneric': '6e9209a7e63ba6bc75afc2b6dfe85751a8a7144872094864b5f1ae62e57e0860', 'PencilCauchy': '1e213a6c3af8d59cf3cc60216ed98eaa98a4185fe6e5c52a1daa85b519a5b2ab'};assert len(keep)==5 and all(plan['research_raw'][k]==v for k,v in keep.items());
for name in set(plan['research_raw'])-keep.keys()-{'SharedSpineActualMatrixCoordinatePivot'}:(flat/(name+'.olean')).unlink()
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
# Sparse genuine original signed bits only. No Common64 archives in this run.
sparse=[['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part000', 65536, 'fad43c3e287905dd1e311bfc8a54abae5cba1b32a3fcd8e39e05aa982d539374'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part001', 65536, 'ef42cd384172e1604f415fb9b1fc27f5b9378e8c273621d9173d6f6f1843ab23'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part002', 65536, 'b75f81fc14ddb1a349f94da3558157b86dbdfcca1a7ea3a6b61774792ef214b8'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part003', 65536, 'cb031e9fab58fb84d7d8374b217c8c4eb7bdb82da90eb666ec941c598193a455'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part004', 65536, 'cb43475eb5f95cb9df29f2705fa7a9ab966a662b7530c701ebdd4441a9437fde'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part005', 65536, 'f4ffae1983be40d5009e9fffb01c2243aa9462393a397e37ca7d5aebdf84444e'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part006', 65536, 'f406862b0f5f9f495db83d1148176a4796c49a4694ab0e0e33991d6715a23b25'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part007', 65536, 'db266eba94536604facd90924ab878f7ee3b7f333ae716a6d6c4704430e38c30'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part008', 65536, '66ae183308b527733de4941781cd0fca8595e200bd4dbb53fcfe67fd6fc6d31f'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part009', 65536, 'cdd23a819604ec18a8775197c9dc5b4555ddd11db8ba322d80bba7a041e68d5c'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part010', 65536, 'b9f54499bd69d3885903f3e55c41b98f94ff693f21db6e2b17e9ad916e657fbf'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part011', 65536, 'ecffd25350039509ac07b4ac3eed74a5df2698a9cdf79cd718d4f0fbade11db5'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part012', 65536, 'fd7ad151a6022fa7d2be799fce84efc7817786802db14f3755b558247c473d5c'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part013', 65536, 'feb6b19f85d6685046a7dd8d7cb906a2a45abd8efb281ff57546229bd00a5e25'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part014', 65536, '298d3831915443d789a02f40cc0284d067fa947cba163c26bfb00ef526a11a7a'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part015', 65536, '32266ce3ce3640712070555049bf726ac137d2b1d1edc02247f589a4cee8dfc3'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part016', 65536, '0b8a476726c02ccfa56ad738f49d78113a44529fd31ceda9780378b97bdbd4f6'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part017', 65536, '24ea42e8a97dbfcd59d887d474078b4c76ca7080cd07b72fd2d174f1633b93ba'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part018', 65536, 'f7cb9b622a8353da2a1dfdb6af37ac71bdd1295302387564adfe025c4980e83f'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part019', 65536, '0e0653cca0bfed6247b56637da74ae97b8e2ee26c3e8848e647991a59e532fea'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part020', 65536, '4ee594acfc168973d8c5661ade0b733fef3a8489a07d4a3242244793cb046877'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part021', 65536, 'cf9fee0d074e862137f75641d28dcf45f2b395d5135f7974e5f9cafd93ceced0'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part022', 65536, '05d871beda80d30eed031485c03a3a780b345dedc8f67f4c7200b0365e250ce1'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part023', 65536, '1bbfb64f07799387e036c3cd272a3a143beb1c94744070da7913e3fac3899851'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part024', 65536, '5976a3168e78969c4f43e35498062f9644758a241e0859eaa9870b8a2c0d76ef'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part025', 65536, '8ef4223daa2bfe6f7b3c93601ee0b5880e3e1217ecd349859f8c4dadd8d75abb'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part026', 65536, '0f7e354c5b849ebb3c9ee8c5183ebab348f76e2b35692b8a6b42ef4b1af7e2ae'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part027', 65536, '145ce7906d5c1afbf7abcf9c0c7715a810069242f5e4610fe261b0d503f17b12'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part028', 65536, 'd1d37207c0e36823e53b311c01fddbf68e62f28d9c91a4ab204982d35c2ed938'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part029', 65536, 'caf553513336797ad6020559b898f3a36f8136100c6fde2ddc3a15184853782c'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part030', 65536, '9e9b6c268025b6701ec63f54cac5c4d2e0b3f8bb2ef74819a4b3ed0a65347ada'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part031', 65536, 'b66675a9b19a147e96ca70d9fed8349d20b177951d7fe0f2aaf7dd4d393289ae'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part032', 65536, 'a9d945010f053c37ac12142f65a125dcaed3372e4852c261c94d13be0e881fc7'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part033', 65536, '1ffbbadfce7efaf3b3bbd1382075536a0f2f41a55ac43a507003648a090f6797'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part034', 65536, 'e64793cd8a7dcdc2ae2fb8ba408caec14e13d8b6c47b4507a69822f3e1634d92'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part035', 65536, '48fed87cb9180b3ef7d6189f2bc2aa67ed2165749e4583bf7461f94540f72bb4'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part036', 65536, '9268c3e865cb603190214a2c0cc25400a2394b0cd38192209aa3e58aff118d45'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part037', 65536, '3e1f108baa9d8ded8ec57c89c8815397732a87d904edb80514eb21ca6063b9cf'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part038', 65536, '6c7fe161e306a6f3c254964f7654dc60dfff615fa4bd9d04db1b4454609fafbc'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part039', 65536, '59a0029d39eae9d7e76803b279a19e9d3fe6c2f564738a29fd64ccdd7790710d'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part040', 65536, '6ebb11770c5f9c5a9f735698b44349ee1cd34d068f28a37d168ebc6a3a7695c0'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part041', 65536, '9f7b268c87f5307f12c82416b296a10ca869046dcc00381209182b131916c19c'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part042', 65536, '847dfc73d349ad4449ae14785e4872853d0da9a8acb26a36b2ad93f4842da3c7'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part043', 65536, 'a5befde0a452917637fb0d28959a84a2f621c6cd16a7705a48118d9470af2f63'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part044', 65536, '18a6c17b330164e3e3e45a51dd627ef91f9defac6feb295f5e3f31a687052465'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part045', 65536, 'bec40d03dd5343fc1c52d61c83bfd228675d06f90964222f8a10122869b983ae'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part046', 65536, 'f7fdd266902847f847b8acf8a0f4fffd81d57bb70ed7bae22f7a072204f3a4dd'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part047', 65536, '8b902a74d9155527dd44f92c4f41e90a1028c0e46529dac1e34c4a8fcd3d5f69'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part048', 65536, 'e5e9a900565a92846104b72cc929d3b834521f9f24f971da4abce66e5dbbfce2'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part049', 65536, 'e6c76dc42189d894c80fbebf146e16dbc5f7702a6c390df3758c19443dd7e04c'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part050', 65536, '5e38f96dcaefed6bc0ac4a1f0821f08e88d51273a0c56c2e2339670f721d908c'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part051', 65536, '8645a6a7b1a6a00d95f3cf9530a5b4de546764e588b6c4c78aff2892732d4768'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part052', 65536, '2ae3982d9e2a3326e8bc3ddb9705930f8f5c70b8bd38228cc5c6f77220b70a66'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part053', 65536, '92c6cb7aebe0a926d000071628c0837989d7c0a8143986a325e89d02fa77a42e'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part054', 65536, '657f1fa568d2101a81cec1a6ff538b6443e1792e92cd19b0c688691fb2553f12'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part055', 65536, 'f45e695a301ce3e3cc5819a1bcc0ce626c9cb8cb549dadbd227dff948c9e0f08'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part056', 65536, 'e284d1354be7616ff934cf632b7dc708df69544db98dec0b3076047b4d241486'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part057', 65536, '9fe29a29a8a72c216b49c5cf01157daa506da22dcdfad875fb6a86d0af91c9c7'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part058', 65536, '271465366547c36b0fdd1809e971d7f8ad5bbf91dbbc8fb6f70bc78b1bb2919c'], ['H3-U2-Exact-42-Previously-Accepted-Common64-Objects-For-Same-Full-Mark-Kernel-And-Quotient-Eliminating-Repeated-811MB-Git-Transfer-Dec28.tar.xz.part059', 59184, '3da90bd3561f3498cb5486a5dea32330b273003d50682b377df72afa55c5d44f']]
off='ff6f6d26d9b56f144fbc234fba5a408e7cf67a21';scope='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/'
def pull(x):
 nm,sz,hh=x;b=get(off,scope+nm,size=sz);assert H(b)==hh;return b
with concurrent.futures.ThreadPoolExecutor(max_workers=4)as ex:
 payload=b''.join(ex.map(pull,sparse))
assert len(payload)==3925808 and H(payload)=='976a83c80550d6cb630bb794055062273cb10b2785aafb7adc8c25765f3b5a07'
original={n:(m,hs,sz,g['archive_sha256'])for g in sel['native'] for n,m,hs,sz in g['objects']}
with tarfile.open(fileobj=io.BytesIO(payload),mode='r:xz')as t:
 ns=t.getnames();assert len(ns)==len(set(ns));rows={l.split('  ',1)[1]:l.split('  ',1)[0]for l in t.extractfile('SHA256SUMS').read().decode().splitlines()};assert set(rows)==set(ns)-{'SHA256SUMS'}
 prov=json.loads(t.extractfile('ORIGINAL-PUBLIC-FIXED-ARCHIVE-AND-MEMBER-PROVENANCE.json').read());assert len(prov['members'])==42
 for n,k,sz,hs,prior,is_sha,m in prov['members']:
  assert original[n]==(m,hs,sz,is_sha) and rows[k]==hs and n not in actual
  buf=t.extractfile(k).read();assert len(buf)==sz and H(buf)==hs;out=flat/(n+'.olean');assert not out.exists();out.write_bytes(buf);actual[n]=hs
g=next(g for g in sel['native'] if g.get('bytes')==37408);n,m,hs,sz=g['objects'][0]
buf=get(g['commit'],g['path'],size=g['bytes']);assert H(buf)==g['archive_sha256']
with tarfile.open(fileobj=io.BytesIO(buf),mode='r:xz')as t:
 d=t.extractfile(m).read();assert len(d)==sz and H(d)==hs and n not in actual;out=flat/(n+'.olean');assert not out.exists();out.write_bytes(d);actual[n]=hs
assert len(actual)==48
print('H3_PA3_48_RESEARCH_ACTUAL_EXACT_5_R5_42_SPARSE_SMALL_1_37408_ARCHIVE_NO_COMMON64_REPEAT',len(actual),len(payload),flush=True)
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
p=P('capsule');j=json.loads((p/'plan.json').read_text());assert len(j['order'])==3 and len(j['research_raw'])==48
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
j['scope']='PA2 original corrections on sparse proven 48 original native/26640 standard facets; no new hypotheses or weaker statement; all three unchanged exact-type audits and fresh independent K.'
(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n');files=sorted(f for f in p.rglob('*')if f.is_file()and f!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(h(f)+'  '+f.relative_to(p).as_posix()+'\n'for f in files));print('H3_PA2_REUSE_ORIGINAL_TERMS_IN_REDUCED_PRECISE_NATIVE_SET_FIX_THE_OBSERVED_TRUSTED_FORMULA_AND_EXPLICIT_PHYSICAL_DIMENSION',len(j['order']),len(j['research_raw']))
PYFIXPA1
get 95235b653bed05185db30e73b26aafcdf9cc83f4 H3-U2-Six-True-All-r-Original-Equation-And-Rank-Tests-And-Ordinary-Grid-Payment-Reusing-Four-Genuine-Owner-Parents-And-Three-Already-K-Verified-Whole-Row-Theorems-PA4-Dec28.tar.xz pa4-guarded-input 10224
python3 - <<'PYSIXTRUEMARK'
from pathlib import Path as P
import io,json,hashlib,tarfile,urllib.request,concurrent.futures,gzip,time
p=P('capsule');j=json.loads((p/'plan.json').read_text());assert len(j['research_raw'])==48;H=lambda b:hashlib.sha256(b).hexdigest();raw=j['research_raw'];flat=p/'raw';k='SharedSpineActualMatrixCoordinatePivot';f=flat/(k+'.olean');h='c8a5fd4c39b7890078bdb665847b827083fe5fea67d82e44129b8c06b24ea19c';assert H(f.read_bytes())==h;raw[k]=h
def members(t):
 ns={m.name.removeprefix('./'):m for m in t if m.isfile()};assert len(ns)==sum(1 for m in t if m.isfile());d={l.split('  ',1)[1].removeprefix('./'):l.split('  ',1)[0]for l in t.extractfile(ns['SHA256SUMS']).read().decode().splitlines()};assert set(ns)==set(d)|{'SHA256SUMS'};return ns,d
pack=P('pa4-guarded-input.download').read_bytes();assert len(pack)==10224 and H(pack)=='6d5d02704baaffe4a26ed431a37306ca042743678c73f33157eb81b2fc589001'
with tarfile.open(fileobj=io.BytesIO(pack),mode='r:xz')as t:
 ns,d=members(t)
 for n,v in d.items():
  q=P(n);assert not q.is_absolute()and'..'not in q.parts and not (p/q).exists();b=t.extractfile(ns[n]).read();assert H(b)==v;(p/q).parent.mkdir(exist_ok=True,parents=True);(p/q).write_bytes(b)
# The prefix restored the two PA2 verified roots as transport only; they were
# intentionally not added to its 48 selected nonstandard entries in this fixture.
loc=json.loads(next(p.glob('seven-original-source-parents*json')).read_text());assert len(loc)==5;archive_root='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'
def get(g):
 url=archive_root+g['commit']+'/'+g['path'];err=None
 for i in range(4):
  try:
   b=urllib.request.urlopen(url,timeout=55).read(g['archive_bytes']+1);assert len(b)==g['archive_bytes']and H(b)==g['archive_sha256'];break
  except (AssertionError,OSError)as e:
   if i==3:raise
   time.sleep(2**i)
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
  ns,d=members(t);assert len(d)==g['verified_members']
  for n,v in d.items():assert H(t.extractfile(ns[n]).read())==v
  return [(n,h,t.extractfile(ns[m]).read())for n,m,h,size in g['objects'] if size==ns[m].size]
found=0
with concurrent.futures.ThreadPoolExecutor(max_workers=4)as ex:
 for batch in ex.map(get,loc):
  for n,h,b in batch:
   assert H(b)==h and n not in raw and not (flat/(n+'.olean')).exists();(flat/(n+'.olean')).write_bytes(b);raw[n]=h;found+=1
assert found==7 and len(raw)==56
q=json.loads((p/'pa4-six-unreduced-one-original-roster-next-only.json').read_text());prev=set(raw);std={l.split('\t')[0]for l in gzip.open(p/'all-actual-standard-and-runtime-facets-r2.tsv.gz','rt')};assert len(std)==4440
for n,z in q.items():
 assert set(z['imports'])<=prev|std,(n,set(z['imports'])-prev-std)
 assert H((p/'sources'/(n+'.lean')).read_bytes())==z['source_sha256']and H((p/'audit'/(n+'.audit.lean')).read_bytes())==z['audit_sha256'];assert n not in prev;prev.add(n)
j.update(expected=q,order=list(q),terminal=list(q)[-1],scope='Six true all-r native kernel, quotient, same-field rank lines and ordinary full-row Grid case; share original four row identities, not repeated among two consumers. No key, no release, no accepted proof replay.');(p/'plan.json').write_text(json.dumps(j,indent=1)+'\n');fs=sorted(x for x in p.rglob('*')if x.is_file()and x!=p/'SHA256SUMS');(p/'SHA256SUMS').write_text(''.join(H(x.read_bytes())+'  '+x.relative_to(p).as_posix()+'\n'for x in fs));print('PA4_GENUINE_56_OLD_4440_STANDARD_111_OLD_MEMBER_HASHES_6_NEW_FRONTENDS', len(raw),len(std),sum(g['verified_members']for g in loc),len(q),flush=True)
PYSIXTRUEMARK
cd capsule; sha256sum -c SHA256SUMS >/dev/null; exec bash ./standalone-paper661-pzero.sh
