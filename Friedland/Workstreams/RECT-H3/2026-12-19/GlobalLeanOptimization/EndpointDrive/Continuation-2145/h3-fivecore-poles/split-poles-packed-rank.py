"""Split only the expensive checked arithmetic; keep the actual minor unchanged."""
from pathlib import Path
import re, sys
S=Path(sys.argv[1])/'src'
for tag in sys.argv[2:]:
    m='PolesPacked'+tag
    orig=(S/(m+'Rank.lean')).read_text()
    nm=tag.lower()
    n=int(re.search(r'ExactMinor : Matrix \(Fin (\d+)\)',orig)[1])
    pure=orig[:orig.index(f'theorem {nm}RankCheck')]
    (S/(m+'RankBase.lean')).write_text(pure+'end RectH3.Generated.Poles_Reserve\n')
    def prop(f,x):
        return [
            f'pack radix (List.ofFn (fun j => ({nm}ExactMinor {x} j).val)) = {nm}Pack {x}',
            f'∀ j : Fin {n}, (if {x}=j then 1 else 0) + 1009 * {nm}Carry {x} j < radix',
            f'(∑ k : Fin {n}, ({nm}RankInv {x} k).val * {nm}Pack k) = radix^({x}).val + 1009 * pack radix (List.ofFn ({nm}Carry {x}))'
        ][f]
    header='namespace RectH3.Generated.Poles_Reserve\nopen Matrix RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed\nopen scoped BigOperators\n'
    chunks=[]
    for k in range(0,n,4):
        s=min(4,n-k)
        chunk=m+f'RankChunk{k:02d}'
        chunks.append((chunk,k,s))
        txt=f'import {m}RankBase\nimport Lean.Elab.Tactic.Omega\n'+header
        txt+=f'set_option maxRecDepth 20000\nset_option maxHeartbeats 25000000\ndef {nm}Row{k:02d} (i : Fin {s}) : Fin {n} := ⟨{k}+i.val,by omega⟩\n'
        for f in range(3):
            txt+=f'theorem {nm}Check{f}_{k:02d} (i : Fin {s}) : '+prop(f,f'({nm}Row{k:02d} i)')+' := by\n'
            txt+='  fin_cases i <;> decide +kernel\n' if f!=1 else '  fin_cases i <;> decide +kernel\n'
            txt+=f'#print axioms {nm}Check{f}_{k:02d}\n'
        (S/(chunk+'.lean')).write_text(txt+'end RectH3.Generated.Poles_Reserve\n')
    txt=''.join(f'import {c}\n' for c,_,_ in chunks)+'import Lean.Elab.Tactic.Omega\n'+header
    for f in range(3):
        txt+=f'theorem {nm}Checked{f} (i : Fin {n}) : '+prop(f,'i')+' := by\n'
        for index,(_,k,s) in enumerate(chunks):
            last=index==len(chunks)-1
            sep='  ' if last else '  · '
            if not last: txt+=f'  by_cases h{k} : i.val < {k+s}\n'
            txt+=sep+f'let j : Fin {s} := ⟨i.val-{k}, by omega⟩\n'
            body='  ' if last else '    '
            txt+=body+f'have he : {nm}Row{k:02d} j = i := by apply Fin.ext; change {k}+(i.val-{k})=i.val; omega\n'
            txt+=body+f'simpa only [he] using {nm}Check{f}_{k:02d} j\n'
    txt+=f'''theorem {nm}RankCheck : {nm}RankInv * {nm}ExactMinor = 1 := by
  exact exact_inverse_of_packed_rows (by decide) {nm}ExactMinor {nm}RankInv {nm}Pack {nm}Carry {nm}Checked0 {nm}Checked1 {nm}Checked2
#print axioms {nm}RankCheck
end RectH3.Generated.Poles_Reserve
'''
    (S/(m+'RankSplit.lean')).write_text(txt)
    print(' '.join([m+'Data',m+'RankBase']+[c for c,_,_ in chunks]+[m+'RankSplit']))
