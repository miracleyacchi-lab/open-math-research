from pathlib import Path
import re,sys,hashlib
C=int(sys.argv[1]); B=C-32; A=B-32; D=C+32
def verbal(n):
    one=['','one','two','three','four','five','six','seven','eight','nine','ten','eleven','twelve','thirteen','fourteen','fifteen','sixteen','seventeen','eighteen','nineteen']
    ten=['','','twenty','thirty','forty','fifty','sixty','seventy','eighty','ninety']
    h,t=divmod(n,100)
    return '_'.join(filter(None,[one[h], 'hundred', (one[t] if t<20 else '_'.join(filter(None,[ten[t//10],one[t%10]])))]))
l=Path('h3-g29-rehydrate/left32')
a=l/f'next{B}'; b=l/f'next{C}'
if b.exists(): raise SystemExit(f'not overwriting {b}')
s=(a/f'emit_next{B}.py').read_text()
old=re.search(r"assert hashlib.sha256\(src\).hexdigest\(\)=='([0-9a-f]+)'",s)[1]
p=lambda n: f'first_{verbal(n)}_actual_joined'
oldNums=re.search(r'^numbers=.*',s,re.M)[0]
newNums='numbers={'+','.join(f"'{i}':'{i+32}'" for i in [A,B,C])+'}'
oldPhrases=re.search(r'^phrases=.*',s,re.M)[0]
newPhrases=f"phrases={{'{p(C)}':'{p(D)}','{p(B)}':'{p(C)}'}}"
m={f'next{A}':f'next{B}',f'G29Temporal32At{A}':f'G29Temporal32At{B}',f'at={B}':f'at={C}',oldNums:newNums,oldPhrases:newPhrases,
f"'G29Temporal01LActual32At{A}Core','G29Temporal01LActual{B}Joined','G29Small01LeftPolyPrefix{B}'":f"'G29Temporal01LActual32At{B}Core','G29Temporal01LActual{C}Joined','G29Small01LeftPolyPrefix{C}'",
f"tag='G29Temporal32At{B}_01L'":f"tag='G29Temporal32At{C}_01L'",
f"('G29Temporal01LActual{B}Joined','G29Small01LeftPolyPrefix{B}')":f"('G29Temporal01LActual{C}Joined','G29Small01LeftPolyPrefix{C}')",
old:hashlib.sha256((a/f'row-split/G29Temporal32At{B}_01LData.lean').read_bytes()).hexdigest()}
assert all(k in s for k in m),[k for k in m if k not in s]
b.mkdir(); (b/'obj').mkdir(); (b/'log').mkdir()
(b/f'emit_next{C}.py').write_text(re.sub('|'.join(map(re.escape,m)),lambda x:m[x[0]],s))
s=(a/'run.sh').read_text(); s=re.sub(f'{B}|{C}',lambda x:str(int(x[0])+32),s)
assert f'LEAN_PATH="$dst/obj:$old/left32/next{A}/obj:' in s
s=s.replace(f'LEAN_PATH="$dst/obj:$old/left32/next{A}/obj:',f'LEAN_PATH="$dst/obj:$old/left32/next{B}/obj:$old/left32/next{A}/obj:')
(b/'run.sh').write_text(s)
(b/'STAGING.txt').write_text(f'{C}→{D}; original deterministic, one module per guarded lease, all accepted proofs reused.\n')
