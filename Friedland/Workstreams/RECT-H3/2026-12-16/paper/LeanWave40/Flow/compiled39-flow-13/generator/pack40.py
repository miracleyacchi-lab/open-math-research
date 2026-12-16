from pathlib import Path
import re,sys
def transform(path):
    z=Path(path)
    text=z.read_text()
    if 'import EchoForestBundle40' in text:
        print('already packed',path)
        return
    lines=text.splitlines()
    name=z.stem
    n=int(re.search(r'def B : Sheet \d+ \d+ \d+ \d+ (\d+)',text)[1])
    def mats(kind):
        row=next(line for line in lines if line.startswith('def '+kind+' :'))
        _,strw,total=re.search(r'nth ((\d+)) (0x[0-9a-fA-F]+)',row).groups()
        w=int(strw);v=int(total,16)
        return row,[(v>>(i*w))%(1<<w) for i in range(n*n)]
    olda,A=mats('A');oldv,V=mats('V')
    base=2**64
    packedA=sum(v<<(64*i) for i,v in enumerate(A))
    packedV=sum(v<<(17*i) for i,v in enumerate(V))
    assert max(V)<=65537 and max(A)<=2**32 and n*65537*(2**32)<base
    repl=f'''def blocks : Nat → Nat := nth {64*n} 0x{packedA:x}
def A : Nat → Nat → Nat := Bundle.table {base} blocks'''
    newv=f'''def V (i : Nat) : Nat → Nat := nth 17 (nth {17*n} 0x{packedV:x} i)'''
    old9=next(line for line in lines if line.startswith('theorem a₉'))
    new9=f'''theorem small : Bundle.cap {n} {base} 4294967296 65537 blocks V := by decide +kernel
theorem products : run {n} (fun i => Bundle.product 65537 {n} {base} blocks V i)=true := by
  decide +kernel
theorem a₉ : run {n} (fun i => inverse 65537 {n} A V i)=true :=
  Bundle.checked small products'''
    text=text.replace(olda,repl).replace(oldv,newv).replace(old9,new9)
    text=text.replace('import EchoForestTicket39','import EchoForestTicket39\nimport EchoForestBundle40')
    text=text.replace('by natural kernel reduction','by packed natural kernel reduction')
    assert not z.with_suffix('.olean').exists()
    z.write_text(text)
    print(name,n,len(text))
if __name__=='__main__':
    for f in sys.argv[1:]:transform(f)

