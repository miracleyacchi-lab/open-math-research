def quick_row(d,k,packet=8):
    ns=f'ResearchVerification.Friedland.SquareH2.GridAnchor{d}'
    header=f'''import FastRows
import MiniData{d}
namespace {ns}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
    spec=f'MiniCell.check minor candidate (address {k} j)=true'
    quick=f'''_root_.Friedland.Word.Multiplication.Direct.quick
      (minor.map (Int.castRingHom (ZMod 1009))) candidate (address {k} j)=true'''
    eq='_root_.Friedland.Word.Multiplication.Direct.quick_eq'
    if d==7 and k==1:
        return header+f'''theorem packet{k} : ∀ j, {spec} := by
  have h : ∀ j, {quick} := by
    decide +kernel
  intro j
  exact ({eq} _ _ _).symm.trans (h j)
#print axioms packet{k}
end {ns}
'''
    # Reset the kernel reduction cache between separate row theorems.
    cases=''
    for j in range(packet):
        name=f'line{k}_{j}'
        header+=f'''private theorem {name} : {spec.replace(' j)',f' {j})')} := by
  have h : {quick.replace(' j)',f' {j})')} := by
    decide +kernel
  exact ({eq} _ _ _).symm.trans h
'''
        cases+=f'  intro j\n  refine Fin.cases {name} ?_ j\n'
    return header+f'''theorem packet{k} : ∀ j, {spec} := by
{cases}  intro i
  exact Fin.elim0 i
#print axioms packet{k}
end {ns}
'''
