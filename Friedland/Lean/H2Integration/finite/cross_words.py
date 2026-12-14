import sys, re
from pathlib import Path
import numpy as np
from gram import checked

def packed_tree(values,l,r):
    if l+1==r:
        return hex(values[l])
    m=(l+r)//2
    return f'(if i<{m} then {packed_tree(values,l,m)} else {packed_tree(values,m,r)})'

def generate(work):
    a,h,q=13,7,8
    inp=(work/'ReuseHeadCoreAnchor13_23Input.lean').read_text()
    vs=[int(v) for v in re.search(r'pure := #\[(.*?)\]',inp,re.S)[1].split(',')]
    P=np.array(vs,dtype=np.int64).reshape(q,a,a+2*(h+2))
    assert all(0<=x<1024 for x in vs)
    bits=hex(sum(x<<(10*i) for i,x in enumerate(vs)))
    ns='ResearchVerification.Friedland.SquareH2.CrossWords13'
    header=f'''namespace {ns}
open _root_.Friedland.Word.Multiplication.Direct
set_option maxHeartbeats 0
set_option maxRecDepth 100000
'''
    code=f'''import CrossWords
{header}
def digits (i : ℕ) : ℕ := ({bits} >>> (10*i)) % 1024
'''
    for b in range(q):
        for c in range(q):
            if b==c:continue
            W=np.zeros((a,4,a,2,2),dtype=np.int64)
            for i in range(2):
                W[:,i,:,:,i]=P[b,:,:a,None]*P[b,:,None,a:a+2]
                W[:,i+2,:,i,:]=P[c,:,:a,None]*P[c,:,None,a+h+2:a+h+4]
            A=W.reshape(4*a,4*a)%1009
            X=checked(A.astype(float)).astype(np.int64)
            assert np.array_equal((A@X)%1009,np.eye(a*4))
            values=[sum(int(x)<<(39*j) for j,x in enumerate(row)) for row in X]
            code+=f'def inv{b}_{c} (i : ℕ) : ℕ := {packed_tree(values,0,4*a)}\n'
            code+=f'theorem pass{b}_{c} : ∀ i : Fin 52,fastTest digits 13 7 {b} {c} i inv{b}_{c} = true := by decide +kernel\n'
    code+='#print axioms pass7_6\nend '+ns+'\n'
    (work/'CrossComputations.lean').write_text(code)
    code='import CrossComputations\nimport ProductBridge\nimport ReuseHeadCoreAnchor13_23Input\n'+header
    code+='open HeadCoreFactorPort HeadCoreAnchor13_23\n'
    for b in range(104):
        code+=f'theorem read{b} : ∀ j : Fin 31,data.pure[{b}*31+j.val]?.getD 0=(digits ({b}*31+j.val) : ℤ) := by decide +kernel\n'
    code+='''theorem agree : ∀ i : Fin (8*13*(13+2*(7+2))), data.pure[i.val]?.getD 0=(digits i : ℤ) := by
  have aux (b : Fin 104) (j : Fin 31) : data.pure[b.val*31+j.val]?.getD 0=(digits (b.val*31+j.val) : ℤ) := by
    fin_cases b
'''
    code+=''.join(f'    · exact read{b} j\n' for b in range(104))
    code+='''  intro i
  let b : Fin 104 := ⟨i.val/31,by omega⟩
  let j : Fin 31 := ⟨i.val%31,by omega⟩
  have hu := aux b j
  rw [show b.val*31+j.val=i.val by simp only [b,j];omega] at hu
  exact hu

theorem all_cross (b c : Fin 8) (h : b≠c) :
    IsUnit ((crossMatrix (a:=13) (h:=7) (k:=17) data b c).map (Int.castRingHom ℂ)) := by
  fin_cases b <;> fin_cases c
'''
    for b in range(q):
        for c in range(q):
            code+='  · exact (h rfl).elim\n' if b==c else f'  · exact packed_unit data digits {b} {c} agree (by decide) inv{b}_{c} pass{b}_{c}\n'
    code+='#print axioms all_cross\nend '+ns+'\n'
    (work/'CrossVerified.lean').write_text(code)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    generate(Path(sys.argv[1]))
