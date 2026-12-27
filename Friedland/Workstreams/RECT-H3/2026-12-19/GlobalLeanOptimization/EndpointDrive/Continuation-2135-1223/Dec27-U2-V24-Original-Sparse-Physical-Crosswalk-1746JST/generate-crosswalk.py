from pathlib import Path as P
import sys,json,hashlib,tarfile,re,io,os
d=P(__file__).resolve().parent;p=d.parent;cold=p/'remote-cold';H=lambda b:hashlib.sha256(b).hexdigest()
prior=next(p.glob('*1717JST.txt'));assert H(prior.read_bytes())=='f094e824c81d7df3abcda881586202846e1544bad1c216d4f6584217452fa623'
rows=[
 ('元696標点・622単位セルと148自由セルの完全な分割','同じ770セルの順列・逆写像、実読戻しから同一objectを再生成。','5f50f103ea227675','257eeaae8e0d55823b0cfaf1659514fac686490d585178f3e336158cbc2e4514','cold'),
 ('元74 ownerの七座標・同一4 senderの三座標','同じ39,256個の係数を78個の整数語で保持。元74 ownerの指定七行と、全4 senderの末尾三行はそれぞれ単位行列。これだけではownerの全核表示を主張しない。','bc6f6711ab8f2dfe','eaf65a39c978ada9d28b3b0fc171aa96d02f510c1a987d60bd9ebf4d201e5163','warm'),
 ('元Gale行の分割・同じ最後の標点','実の7×74係数を標点順込みで検査。実の4 sender和・3 receiver和。3本の最後の辺は全て元owner63。','876a45d25e257f06','2dc9fe2ab3cc8a601b2a135dc369f183775feff6d8b46c932ce77de813ea64cd','warm'),
 ('4本の商前像と3本のreceiver商','元最後の標点63の7列を共有する4本の実商前像と3本の商から、既受理の6辺を回収。別dirで同一objectを再生成。元74 ownerを4本の実商前像に写す全行積は別の義務。','be431ca9c4e190d4','be40eb88e669870c96593665b9d7153a8582d173f5f30d75f179e708e51d2f4f','cold')]
times=[];records=[];lines=['長方形H3　第二入力のV24・Lean対応（17:17 JST版の差分。全体の完了報告ではない）','第二入力の全域閉鎖は未達。以下は同一(14,55,630;696)の元#133正側物理経路で、九入力閉鎖数や公式cutを増やすものではない。','前報SHA256: f094e824c81d7df3abcda881586202846e1544bad1c216d4f6584217452fa623','']
names=list(cold.glob('*696*'))+list(cold.glob('H3-U2-Independent-K-Verified-Genuine-Original-All-Three-Receiver*'))
for title,descr,prefix,raw,stage in rows:
 matches=[(f,h)for f in set(names)if f.is_file()and (h:=H(f.read_bytes())).startswith(prefix)];assert len(matches)==1
 arc,sha=matches[0]
 with tarfile.open(arc)as t:
  detail=json.load(t.extractfile('input-and-raw-pins.json'));detail.pop('scope');assert len(detail)==1
  n,spec=next(iter(detail.items()));assert spec['raw_sha256']==raw
  assert H(t.extractfile('delta/'+n+'.olean').read())==raw
 l=(p/'separate-unit-readbacks'/sha[:12]/'rebuild'/n) if stage=='cold' else (p/'future-ordinary-units'/n)
 if not (l/'K.time').exists():sys.exit('NOT READY: actual '+stage+' K still absent for '+n)
 assert H((l/(n+'.olean')).read_bytes())==raw
 actual={}
 for step in ['strict','audit','K']:
  f=l/(step+'.time');st=f.read_text().strip();assert st.endswith('exit=0'),st
  actual[step]=st;times.append(f.stat().st_mtime)
 lines+=['■ '+title,descr,'  代表Lean宣言：'+spec['terms'][-1],'  object SHA256: '+raw,'  '+('実読戻し・別dir再生成'if stage=='cold'else '通常strict・正確型/公理・独立K')+': '+' / '.join(actual.values()),'  入力保存：'+arc.name+' / SHA256 '+sha,'']
 records.append(dict(V24=title,verification=stage,module=n,terms=spec['terms'],objectSHA256=raw,archive=arc.name,archiveSHA256=sha,exec=actual))
from datetime import datetime,timezone,timedelta
j=datetime.fromtimestamp(max(times),timezone(timedelta(hours=9)));label=j.strftime('%H%M');lines+=['残る本線：元74×148の評価の(01)、真の74 ownerそれぞれの(02)/(03)で同一七座標を表示、4 senderの(04)、3 receiverの(05)/(06)、商前の元物理積(07)を同じ入力上で結合。全てを独立カーネルで受理するまでRawFieldDirectやこの696点GridSpanは未証明。','この点の元Gridが成立すれば、元rank窓 c=621…630 は同一Recoveryで接続できる候補。現時点で10幅を受理済みと数えない。','公式全域：第二入力の2分岐と他入力は別。完全offline総復元は未実施。','検証ログ時点：'+j.strftime('%Y-%m-%d %H:%M:%S JST')]
out=p/('長方形H3_第二入力_V24と真の物理証明の対応差分_20261227_'+label+'JST.txt');b=('\n'.join(lines)+'\n').encode()
if out.exists():assert out.read_bytes()==b
else:out.write_bytes(b)
jsondata={'stage':'partial only','previousUTF8ReportSHA256':H(prior.read_bytes()),'updatedThroughJST':j.isoformat(),'rows':records,'textSHA256':H(b)}
g=p/('git-u2-true-sparse-after-cold-four-before-images-crosswalk-'+label);g.mkdir(exist_ok=True)
for z,v in [(out.name,b),('original-physical-checkpoint-delta.json',(json.dumps(jsondata,ensure_ascii=False,indent=2)+'\n').encode()),('generate-crosswalk.py',P(__file__).read_bytes())]:
 t=g/z
 if t.exists():assert t.read_bytes()==v
 else:t.write_bytes(v)
print(json.dumps({'name':out.name,'sha':H(b),'bytes':len(b),'stageDir':g.name,'label':label},ensure_ascii=False))
