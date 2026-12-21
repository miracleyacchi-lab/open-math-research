from pathlib import Path
import json,re,hashlib
s=Path('h3-g29-rehydrate/left32/next904/row-split/G29Temporal32At904_01LData.lean')
j=Path('h3-g29-rehydrate/left32/next904/G29Temporal32At904_01L.json')
q=Path('h3-publish-1552/G29/Cap22')
old=s.read_text(); x=json.loads(j.read_bytes())
lo,n=64,8
enc=lambda row:sum((k+(a<<12))<<(22*i) for i,(k,a) in enumerate(row))
fields=[('row',352,list(map(enc,x['rows']))),('state',1056,list(map(lambda a:int(a,16),x['state_t']))),('carry',1024,list(map(lambda a:int(a,16),x['carry'])))]
out='''import Init
namespace RectangularH3.Krylov.Cap22Aligned936
def lo : Nat := 64
def readTape (t w i : Nat) : Nat := (t >>> (w*i)) % 2^w
'''
p=[]
for name,width,ys in fields:
 tape=int(re.search(fr'^def {name}Tape : Nat := (0x[0-9a-f]+)$',old,re.M)[1],16)
 chunk=(tape>>(width*lo))%(1<<(width*n))
 words=ys[lo:lo+n]
 assert chunk==sum(a<<(width*i) for i,a in enumerate(words))
 out+=f'def {name}Chunk : Nat := {chunk:#x}\n'
 out+=f"def {name}Raw : List Nat := [{', '.join(hex(w) for w in words)}]\n"
 out+=f'''theorem {name}_aligned_readback (i : Fin 8) :
    readTape {name}Chunk {width} (lo + i.val - lo) = {name}Raw.getD i.val 0 := by
  have h : ∀ i : Fin 8, readTape {name}Chunk {width} (lo + i.val - lo) =
      {name}Raw.getD i.val 0 := by decide +kernel
  exact h i
#print axioms {name}_aligned_readback
'''
 p.append(f'{name}\t{width}\t{lo}\t{n}')
out+='end RectangularH3.Krylov.Cap22Aligned936\n'
(q/'G29Cap22Aligned936.lean').write_text(out)
(q/'ALIGNED-INPUT.tsv').write_text('field\twidth\tfirst_row\trows\n'+'\n'.join(p)+'\n'+''.join(f'{hashlib.sha256(f.read_bytes()).hexdigest()}\t{f}\n' for f in [s,j]))
