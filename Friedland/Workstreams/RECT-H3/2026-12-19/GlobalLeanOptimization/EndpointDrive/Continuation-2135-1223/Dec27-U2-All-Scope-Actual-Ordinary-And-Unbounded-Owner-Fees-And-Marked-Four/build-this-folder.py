from pathlib import Path as P
import hashlib,tarfile,sys,os,lzma
p=P(__file__).resolve().parent;o=p/'git-true-u2-all-scopes-r2-point-and-fused-actual-frames';data={};s=lambda x:hashlib.sha256(x).hexdigest()
files=[('AllScope','H3-U2-All-Original-Scopes-Both-Second-Ports-Outside-The-Genuine-AnyOwnerBank89-And-The-Clipped-331-Point-warm-Dec27.tar.xz','68172b7663b5b128015ced42ca18819fe72ca8a40a9cd4d0ce64ee5d1afdd3a2','libfile_fde3_f-8f6f63f6d48881919b91d6bedb273593_d793ecd50af08191a0a41d7e23b43661','file_00000000dbc092a79fc49e466036b2ac'),('GenuineSameMarks','H3-U2-Actual-Physical-661-Postmark-Receiver-Charts-and-Last-Coefficients-four-same-table-and-first-d-cuts-Dec27.tar.xz','79d611d3dd99b5aef96c78d4189edeb05a603e1c2c6f99c430cc97fe07ddd1fc','libfile_fde3_f-b0802ea1ec5c8191b3d143dc4d508133_d793ecd50af08191a0a41d7e23b43661','file_00000000f77c9212a5e3247c053df8eb'),('NotAccepted','H3-U2-Slope-Free-Extra-Unit-V24-Fifty-All-Widths-And-Two-Endpoint-Areas-Fixed-Eleven-Infinite-True-Slack-2-Orbit-Working-Sources-Dec27.tar.xz','cc3ac8272d21c5982eb0ab37dc88d19ed8ccfb4ac82076883d01b4ed206f966d','libfile_fde3_f-302a22dd15f88191ab4ea2b8c03f529d_d793ecd50af08191a0a41d7e23b43661','file_000000009f4c92a78e5ba9e043d67038')]
ledger=[]
for key,name,sha,lid,fid in files:
 f=p/'remote-cold'/name;b=f.read_bytes();assert s(b)==sha
 data['archives/'+name]=b
 with tarfile.open(f)as tf:
  for ln in tf.extractfile('SHA256SUMS').read().decode().splitlines():
   a,n=ln.split('  ',1);v=tf.extractfile(n).read();assert s(v)==a
   if n.startswith('delta/') and n.endswith('.lean') or n.startswith('drafts/') or n.split('/')[-1] in ('obligations.ja.txt','exact-physical-imports.tsv','parents.tsv'):data[key+'/'+n]=v
  ledger.append((key,name,str(len(b)),str(len(tf.getmembers())),sha,lid,fid))
data['library-and-member-ledger.tsv']=('kind\tname\tbytes\tmembers\tsha256\tlibrary\tfile\n'+''.join('\t'.join(row)+'\n'for row in ledger)).encode()
data['README.ja.txt']='AllScopeは第二葉任意Scopeの二同値の通常7.777秒・型16.781秒・独K10.166秒。GenuineSameMarksは専用行4定理、通常3.815/型1.887/K2.483。点14×319は別dir型3.833/K5.948。NotAcceptedはV24の追加一単位の領域で二本の面積条件だけを用いる汎用原稿。候補や数学的草稿は公式根・九入力・cutに加えない。全アーカイブは実Library読戻し原本であり、archive内部にソース・object・証人・生成と検査・固定原入力・台帳が含まれる。完全offline総展開ではない。'.encode()
for n in ('audit','K'):
 for ext in ('log','time'):data['AllScope/separate-physical-point/'+n+'.'+ext]=(p/'cold-remote-verified-331cuts-point'/(n+'.'+ext)).read_bytes()
data['build-this-folder.py']=P(__file__).read_bytes()
data['SHA256SUMS']=''.join(s(v)+'  '+n+'\n' for n,v in sorted(data.items())).encode()
for k,b in data.items():
 f=o/k;f.parent.mkdir(parents=True,exist_ok=True)
 if f.exists():assert f.read_bytes()==b,f
 else:f.write_bytes(b)
print(len(data),sum(map(len,data.values())))
