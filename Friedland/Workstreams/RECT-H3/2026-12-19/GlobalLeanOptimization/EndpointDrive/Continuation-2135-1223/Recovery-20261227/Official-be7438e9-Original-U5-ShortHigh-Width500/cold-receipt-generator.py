from pathlib import Path as P
import hashlib,tarfile,io
d=P(__file__).resolve().parent; remote=d/'remote-verified';c=remote/'retest-cold';g=c/'cold-generated';m='ActualH3OriginalFirstSecondThirdBankFourthSixMarkAndFifthShort500Dec27';sha=lambda data:hashlib.sha256(data).hexdigest()
arc=next(remote.glob('*.tar.xz'));assert sha(arc.read_bytes())=='94d9950109adab016e9442b9ad915288d6567cd1b25c1e754df6e3fab62e085f';assert sha((g/(m+'.olean')).read_bytes())==sha((c/(m+'.olean')).read_bytes())=='be7438e991c9adff62648d482c3fef9b77af14a8f1b0959903c686cbcb0821f5'
store={}
for s in ['strict','type','K']:
 assert 'exit=0' in (g/f'cold.{s}.time').read_text()
 for suff in ['log','time']:store[f'cold.{s}.{suff}']=(g/f'cold.{s}.{suff}').read_bytes()
for n in [m+'.lean',m+'.olean','AuditOfficialFourthAndFifth500Dec27.lean']:store['regenerated/'+n]=(g/n).read_bytes()
for n in ['SHA256SUMS','restore.sh','upstream-archives.tsv','pins.tsv']:store['source-capsule/'+n]=(c/n).read_bytes()
store['restore-summary.log']=(remote/'restore.log').read_bytes();store['pack-fresh-replay-receipt.py']=P(__file__).read_bytes()
store['README.ja.txt']=('公式be7438e9：遠隔Library実カプセル94d9950109adab016e9442b9ad915288d6567cd1b25c1e754df6e3fab62e085f、libfile_fde3_f-5bba2d20ea14819196674f11dd815c23_d793ecd50af08191a0a41d7e23b43661、file_000000002ef09212b2896f9df91e0d7f、27,632B。全27対象チェックサム実照合後、新空dirに展開した根原証明を固定親から通常strict再生成6.283秒→byte-identical、正確型/公理4.818秒→propext/Classical.choice/Quot.soundのみ、独立K7.367秒。再現は元カプセルでSOURCE=1 bash restore.sh。完全offline全基底総展開未実施。九入力1/9、cut据置。').encode()
store['SHA256SUMS']=''.join(sha(v)+'  '+n+'\n' for n,v in sorted(store.items())).encode();out=d/'H3-Official-First-Through-Fifth-ActualLower500-Remote-Cold-Regen-Receipt-Dec27.tar.xz';assert not out.exists()
with tarfile.open(out,'x:xz') as ar:
 for n,v in sorted(store.items()):
  ti=tarfile.TarInfo(n);ti.size=len(v);ar.addfile(ti,io.BytesIO(v))
print(out.name,len(store),out.stat().st_size,sha(out.read_bytes()))
