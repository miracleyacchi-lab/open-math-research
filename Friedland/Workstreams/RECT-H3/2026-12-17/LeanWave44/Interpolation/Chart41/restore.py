"""Restore flat sources after checking Git and SHA identities, without running them."""
import hashlib,re,sys
from pathlib import Path
if len(sys.argv)!=3:raise SystemExit('usage: python3 restore.py BASE_CHECKOUT NEW_DIRECTORY')
src=Path(__file__).resolve().parent
base=Path(sys.argv[1]).resolve()
dest=Path(sys.argv[2])
lines=lambda f:(src/f).read_text().splitlines()
rows=[l.split('\t') for l in lines('SOURCE_INDEX.tsv')[1:]]
pins={s[66:]:s[:64] for s in lines('Pin/SOURCE_SHA256')}
def check(test,name):
    if not test:raise SystemExit('mismatch: '+name)
check(len(rows)==177 and [r[0]for r in rows]==list(pins)==[m+'.lean' for m in lines('Pin/ORDER')], 'order')
dest.mkdir(exist_ok=False)
counts={'base':0,'new':0}
for n,h,g,size,kind,path in rows:
    check(re.fullmatch(r'[A-Za-z0-9_]+\.lean',n) and pins[n]==h and kind in counts,n)
    root=base if kind=='base' else src
    p=(root/path).resolve()
    check(p.is_relative_to(root),n)
    b=p.read_bytes()
    check(len(b)==int(size) and hashlib.sha256(b).hexdigest()==h and hashlib.sha1(('blob '+size+'\0').encode()+b).hexdigest()==g,n)
    with (dest/n).open('xb')as fp:fp.write(b)
    counts[kind]+=1
print('PASS',len(rows),'flat source files with original hashes:',counts['base'],'base,',counts['new'],'new. No transitive rebuild implied.')
