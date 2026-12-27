from pathlib import Path as P
import hashlib,tarfile,io,sys,re,os
p=P(__file__).resolve().parent;r=p.parent;last=p/'actual-clipped-14319';logs=p/'actual-clipped-14319-logs';phase=sys.argv[1];assert phase in ['point','official-warm','official-cold']
a='U2EveryOriginalSecondOrdinaryAndAllUnboundedHighPivotPortAtEveryTrueScopeRetainsAllItsInitialGuardsOutsideTheWholeActualAnyOwnerBank89Dec27'
c='U2TheThirteenActualMarkedOwnerClippedV24BankSuppliesTheEntireNativeGridAtFourteenByThreeHundredNineteenDec27OnTheFullyUnfoldedOriginalChecksR3'
m='ActualH3AfterTheFiniteA22AndBothGenuineSecondOutsideNativeAnyOwnerPivotsAtAllWidthsDec27'
parent='OriginalH3OnActualCheckpointad63b3918aPayingExactlyFiniteA22CriticalPointDec27'
sha=lambda v:hashlib.sha256(v).hexdigest()
cold=p/'official-fa22-both-u2banks-cold';warm=p/'official-fa22-both-u2banks-warm';data={};pins=[]
def add(label,f):
 if not f.is_file():print('missing',f,flush=True);sys.exit(75)
 data[label]=f.read_bytes()
def stage(k,src,ldir,prefix):
 add(prefix+'/'+k+'.time',ldir/(src+k+'.time'))
 v=data[prefix+'/'+k+'.time'].decode().strip()
 if not v.endswith('exit=0'):print('not accepted:',k,v);sys.exit(75)
 add(prefix+'/'+k+'.log',ldir/(src+k+'.log'))
 if k=='audit':
  s=data[prefix+'/'+k+'.log'].decode()
  assert not re.search('sorryAx|Lean.ofReduceBool|nativeDecide',s)
  for ls in re.findall(r'depends on axioms:\s*\[([^\]]+)\]',s,re.S):assert set(x.strip() for x in ls.split(','))<={'propext','Classical.choice','Quot.sound'}
def sourceandobject(d,mod):
 for ext in ['.lean','.olean','.audit.lean']:add('delta/'+mod+ext,d/(mod+ext))
for mod in ((c,) if phase=='point' else (c,a)):
 for typ in ('strict','audit','K'):stage(typ,mod+'.',logs,'warm/'+mod)
 sourceandobject(last,mod)
bank=r/'u3-1227/cold-bank89'
for n in ['Arithmetic89.lean','U2Convex29.lean','U2Clipped29.lean','U2Wide29.lean','Grid89.lean','Gate29.lean']:
 add('original-input/physical-Bank89/'+n,bank/'raw'/n)
for n in ['external-canonical.pins.tsv','README.ja.txt']:
 add('original-input/physical-Bank89/'+n,bank/n)
add('original-input/physical-Bank89/original-bank-parent.olean',bank/'U3U5TheSelectivelyReplayedOriginalV24BankPayloadAndUpperFiveOwnerGateDec27.olean')
add('check-independent-point.py',p/'check-new-physical-clip-three-theorems-no-duplicate.py')
add('physical-paper-diagnostic-only.py',r/'h3-recovery-1227/cache40C/extracted/dp40/gate40.py')
add('build-this-custody.py',P(__file__))
names=[c];head=c;file='H3-U2-Original-Thirteen-Owner-Genuine-331-Clip-Checks-Mark-First-Grid-at-14-319-3741-Dec27.tar.xz'
if phase!='point':
 for typ in ('strict','audit','K'):stage(typ,'',warm,'warm/'+m)
 sourceandobject(warm,m);head=m;names=[c,a,m]
 for n in ['warm-or-cold-on-verified-7f881c8c-and-both-original-u2-payments.py','prepare-next-official-u2-after-fa22-keep-every-other-port-literal.py','check-clip-bridge-and-nonpay-original-ad63-parents.py']:add(n,p/n)
 for f in (p/'pending-fa22-and-u2-anybank-source').glob('*.tsv'):add('official-input/'+f.name,f)
 phys=r/'finite-high-1227/official-actual-FA22-on-ad63b391/official-on-ad63b391-verified-physical.path'; assert phys.is_file()
 parent_actual=next(P(q)/(parent+'.olean') for q in phys.read_text().strip().split(':') if (P(q)/(parent+'.olean')).is_file())
 digest=sha(parent_actual.read_bytes());assert digest=='7f881c8c0c5b06b31f00e64a95d34e24bca43846b2e32c10b801282c26f806aa'
 data['official-input/exact-parent.tsv']=(parent+'.olean\t'+digest+'\n').encode()
 file='H3-Official-Real-FA22-And-Second-Full-Ordinary-And-Arbitrary-Pivot-Residual-Outside-Every-Physical-Owner-Bank89-'+phase.removeprefix('official-')+'-Dec27.tar.xz'
 if phase=='official-cold':
  for typ in ('audit','K'):stage(typ,'',cold,'cold/'+m)
  for q in names:
   assert sha((cold/(q+'.olean')).read_bytes())==sha(data['delta/'+q+'.olean'])
data['recovery.ja.txt']=('固定Lean4.33.1/Mathlib0df444a360eaa60ab8c11dca51a86af692955474。標準3公理以内。H3-UNIFIED-RESTORE-MANIFEST から固定v395 closure、U3元Bank89 stock、11-grid parentを別ディレクトリへ復元。公式の場合あわせて上記7f881c8cの実全親を元manifestから復元；上書きしない。restore.pyへ固定Lean bin, 復元済みparent LEAN_PATHを渡す。点は標点先行、真owner13の331 clipped cutを元定義のまま消費。一点の旧W193非hit又は全域閉鎖を主張しない。warmは別dir結果とは別、coldの印があるもののみ遠隔member照合後の別dir結果を収録。巨大固定依存全体のoffline展開は未実施。\n').encode()
data['restore.py']=('from pathlib import Path as P\nimport sys,os,hashlib,subprocess as S\np=P(__file__).resolve().parent\nfor row in (p/"SHA256SUMS").read_text().splitlines():\n h,k=row.split("  ",1);assert hashlib.sha256((p/k).read_bytes()).hexdigest()==h,k\nb,lp=sys.argv[1:];assert "4.33.1" in S.check_output([b+"/lean","--version"],text=True)\nenv={**os.environ,"PATH":b+":"+os.environ["PATH"],"LEAN_PATH":str(p/"delta")+":"+lp}\nfor m in '+repr(names)+':\n for cmd in [["lean","-M6000","-j1","-DwarningAsError=true",m+".audit.lean"],["leanchecker","-v",m]]:S.run(cmd,cwd=p/"delta",env=env,check=True)\n').encode()
data['SHA256SUMS']=''.join(sha(v)+'  '+n+'\n' for n,v in sorted(data.items())).encode();f=p/file
if not f.exists():
 with tarfile.open(f,'x:xz') as T:
  for n,bts in sorted(data.items()):
   i=tarfile.TarInfo(n);i.size=len(bts);T.addfile(i,io.BytesIO(bts))
with tarfile.open(f) as T:
 assert sorted(T.getnames())==sorted(data)
 for n,v in data.items():assert T.extractfile(n).read()==v,n
print(f.name,f.stat().st_size,len(data),sha(f.read_bytes()),'object',sha(data['delta/'+head+'.olean']))
