from pathlib import Path as P
import io, tarfile, hashlib,json
d=P(__file__).resolve().parent;t=d.parents[1]; b=d.parents[3]; u=b/'u3-1227/cold-official-bank89'; m='ActualH3OriginalFirstSecondThirdBankFourthSixMarkAndFifthShort500Dec27'; p='ActualH3AfterU1U2U4AndTheGenuineAnyOwnerQuotaBankOnTheEntireThirdDec27'; g='U5ExactRemainingHighExceptOriginalLower500AtAnyScopeDec27'; blob=lambda z: z.read_bytes(); sha=lambda data:hashlib.sha256(data).hexdigest()
assert all('exit=0' in (d/(l+'.time')).read_text() for l in ['strict','type','K']) and (d/'VERIFIED').is_file()
raw={}
for n in [m+'.lean',m+'.olean','AuditOfficialFourthAndFifth500Dec27.lean','make.py','run-on-accepted-parent.sh','strict.log','strict.time','type.log','type.time','K.log','K.time','VERIFIED','ACCEPTED-PARENT']:raw[n]=blob(d/n)
for n in [p+'.lean',p+'.olean','ROOT-AND-RESIDUAL.ja.txt','parent-pins.tsv']:raw['upstream-original/'+n]=blob(u/n)
for n in [g+'.lean',g+'.olean','AuditAnyScopeLower500Dec27.lean']:raw['upstream-high/'+n]=blob(t/'readback-any-high500/separate'/n)
raw['timestamp_run.py']=blob(t/'timestamp_run.py')
raw['pins.tsv']=f'{p}\t{sha(raw["upstream-original/"+p+".olean"])}\n{g}\t{sha(raw["upstream-high/"+g+".olean"])}\n'.encode();raw['VERSION.txt']=b'Lean v4.33.1 819816b2e0a3bf405af45ae5c7af2491d8f5bee6\nMathlib 0df444a360eaa60ab8c11dca51a86af692955474\n'
raw['upstream-archives.tsv']=(d/'official-upstream-archives.tsv').read_bytes()
raw['README.ja.txt']=('H3Exactを同値な残余に結び直した公式根。本パッケージ単独ではH3Exactの無条件証明ではない。九入力全称閉鎖はU6のみ1/9、cut変更なし。元U1、第二可変整数pivot、第三任意owner bank、第四六標点、FA22の一点分離、FB/FCを一切変更しない。第五高側だけ、本物のLower500格子（b≥500, 100(c−L)≤37b, D≥14）で除外し、真ScopeRankTop、hard、nonhit条件を保存。第五低次数元Scopeはそのまま。物理的に同じ元親をupstream-original/upstream-highサブフォルダに保存。上流カプセルの取得先・SHAはupstream-archives.tsv。原入出力は全てこのLeanソースと原親を消費し、数値証人の生成なし。ビルド種別は通常frontend strictであり、geometryの既存stockはdoCheck=trueにより実ケルネル再生。完全オフライン基底総展開未実施。全取得後、別空dirに展開しH3_LEAN_BIN/H3_LEAN_LOCK/H3_ROOT_LEAN_PATH（親全祖先パス）を設定しbash restore.shを実行。SOURCE=1は物理親から公式根のsource strictを再現し型及びKを再検査。').encode()
raw['restore.sh']=blob(d/'restore-official-root.sh')
raw['pack-verified-official.py']=blob(P(__file__))
raw['SHA256SUMS']=''.join(sha(v)+'  '+n+'\n' for n,v in sorted(raw.items())).encode()
out=d/'H3-Official-U1-U2-U3-AnyBank-U4-SixMark-And-U5-Actual-Short-Width500-Dec27.tar.xz';assert not out.exists()
with tarfile.open(out,'x:xz') as ar:
 for n,v in sorted(raw.items()):
  info=tarfile.TarInfo(n);info.size=len(v);info.mode=0o755 if n.endswith('.sh') else 0o644;ar.addfile(info,io.BytesIO(v))
print(out.name,len(raw),out.stat().st_size,sha(blob(out)))
