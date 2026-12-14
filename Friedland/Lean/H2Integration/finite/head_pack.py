"""Produce clipped base-2^39 words for the four local products for (13,23).
Generate the large literals only on request. See local_products.py for source.
"""
from pathlib import Path
import sys
import numpy as np
from local_products import generate
from cross_words import packed_tree

def transpose_words(a):
    assert np.all((0<=a)&(a<1009)) and np.array_equal(a,a.astype(np.uint16))
    words=[sum(int(x)<<(39*j) for j,x in enumerate(col)) for col in a.T]
    for w,col in zip(words,a.T):
        assert all((w>>(39*j)) & 1023 == int(x) for j,x in enumerate(col))
    return words

def emit(work):
    entries=generate(work/'ReuseHeadCoreAnchor13_23Input.lean')
    ns='ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort'
    name='Head13Data'
    with (work/(name+'.lean')).open('w') as dest:
        dest.write(f'import Head13Words\nnamespace {ns}\nset_option maxRecDepth 50000\nset_option maxHeartbeats 3000000\n')
        def emit_word(name,xs):
            for o in range(0,len(xs),16):
                dest.write(f'def {name}At{o} (i : ℕ) : ℕ := {packed_tree(xs,o,min(o+16,len(xs)))}\n')
            def lookup(lo,hi):
                if lo+1==hi:return f'{name}At{lo*16} i'
                m=(hi+lo)//2
                return f'(if i<{m*16} then {lookup(lo,m)} else {lookup(m,hi)})'
            dest.write(f'def {name} (i : ℕ) : ℕ := {lookup(0,(len(xs)+15)//16)}\n')
        for k in ('U','V','R'):
            for i,a in enumerate(entries[k]):emit_word(f'word{k}{i}',transpose_words(a))
            dest.write(f'def rows{k} (b : Fin 8) (i : Fin {entries[k].shape[2]}) : ℕ :=\n')
            for j in range(7):dest.write(f'  if b.val={j} then word{k}{j} i else\n')
            dest.write(f'  word{k}7 i\n')
        emit_word('wordZ',transpose_words(entries['Z']))
        dest.write('''def rowsZ : Fin 459 ⊕ Fin 8 × Fin 55 → ℕ
  | .inl i => wordZ i.val
  | .inr (b,i) => wordZ (459+b.val*55+i.val)
def concreteWords : HeadWords := ⟨rowsU,rowsV,rowsR,rowsZ⟩
end '''+ns+'\n')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    emit(Path(sys.argv[1]))
