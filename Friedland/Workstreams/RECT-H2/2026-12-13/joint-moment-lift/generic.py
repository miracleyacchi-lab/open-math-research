"""Select the right chart in a prescribed nonempty principal open as well."""
from pathlib import Path
import sys,hashlib
from merge_poles import fuse

def once(s,b,a):
    if s.count(b)!=1:
        raise ValueError((b,s.count(b)))
    return s.replace(b,a)

def generalize(base,multi,poles):
    i=base.index('theorem exists_repaired_scalar_tests')
    end=base.index('end RepairedKernel',i)
    r=base[i:end]
    r=once(r,'(hQ : Q≠0)','(hQ : Q≠0) (U : MvPolynomial P ℂ) (hU : U≠0)')
    r=once(r,'∧\n      ∃ ell','∧ eval x U≠0 ∧\n      ∃ ell')
    r=once(r,'obtain ⟨x,hx,hmax⟩ := GenericRankOpen.simultaneous_maximal_ranks M Q hQ',
        '''obtain ⟨x,hxu,hmax⟩ := GenericRankOpen.simultaneous_maximal_ranks M (Q*U) (mul_ne_zero hQ hU)
  rw [map_mul,mul_ne_zero_iff] at hxu
  obtain ⟨hx,hu⟩ := hxu''')
    r=once(r,'⟨x,hx,ell,?_⟩','⟨x,hx,hu,ell,?_⟩')
    base=base[:i]+r+base[end:]
    base=once(base,'⟨p,hp,ell,hell⟩ := exists_repaired_scalar_tests','⟨p,hp,_,ell,hell⟩ := exists_repaired_scalar_tests')
    base=once(base,'(regularPolePoly_nonzero t lam)\n    (fun p hp S => actual_repaired','(regularPolePoly_nonzero t lam) 1 one_ne_zero\n    (fun p hp S => actual_repaired')
    multi=once(multi,'theorem joint_tests\n','theorem joint_tests (U : R t) (hU : U≠0)\n')
    multi=once(multi,'∧\n      ∃ ell','∧ eval p U≠0 ∧\n      ∃ ell')
    multi=once(multi,'⟨p,hp,ell,hell⟩ := exists_repaired_scalar_tests','⟨p,hp,hu,ell,hell⟩ := exists_repaired_scalar_tests')
    multi=once(multi,'(joint_nonzero t lam)\n    (fun p hp S','(joint_nonzero t lam) U hU\n    (fun p hp S')
    multi=once(multi,'⟨p,hp,ell,fun A','⟨p,hp,hu,ell,fun A')
    # Only the existential choice of extra nodes is needed.
    i=poles.index('theorem extend_joint_nodes')
    end=poles.index('    ∃ Q : MvPolynomial (Index s 1 × (A ⊕ G)) ℂ',i)
    poles=poles[:i]+'''def LeftOpen (L : I → Matrix G (Input s) ℂ) (lam : I → ℂ) : Prop :=
  ∀ {K : Type} [Fintype K] (e : Nodes t ⊕ K ≃ Index s 1),
    ∃ U : PolynomialRightChart.R t, U≠0 ∧
    ∀ p : Param t → ℂ, MvPolynomial.eval p (jointRegular t lam)≠0 →
      MvPolynomial.eval p U≠0 →
    ∃ z : Nodes t ⊕ K → ℂ, Function.Injective z ∧
      (∀ i,z i≠0) ∧ (∀ j i,z i≠lam j) ∧ (∀ i,z (.inl i)=node t p i) ∧
    let x : Index s 1 → ℂ := z ∘ e.symm
'''+poles[end:]
    poles=once(poles,'    (hinj : Function.Injective lam) (hlam : ∀ i,lam i≠0)\n    (hleft : LeftOpen L lam)','    (hleft : LeftOpen (B:=B) (D:=D) L lam)')
    poles=once(poles,'''  obtain ⟨p,hp,ell,hell⟩ := joint_tests s t L lam hpath hdim
  obtain ⟨z,hzi,hzn,hzl,hze⟩ := extend_joint_nodes (J:=J) p lam hinj hlam hp''','''  obtain ⟨U,hU,hL⟩ := hleft e
  obtain ⟨p,hp,hu,ell,hell⟩ := joint_tests s t L lam U hU hpath hdim
  obtain ⟨z,hzi,hzn,hzl,hze,Q,hQ,hopen⟩ := hL p hp hu''')
    poles=once(poles,'  obtain ⟨Q,hQ,hopen⟩ := hleft x hx hn hl\n','')
    poles=once(poles,'    LeftOpen L lam ∧','    LeftOpen (B:=Fin u) (D:=Fin d) L lam ∧')
    poles=once(poles,'⟨_,lam,hinj,hlam,L,hleft,hdim⟩','⟨_,lam,_,_,L,hleft,hdim⟩')
    poles=once(poles,'spans_of_joint_chart L lam hinj hlam hleft','spans_of_joint_chart L lam hleft')
    return base,multi,poles

if __name__=='__main__':
    root=Path(__file__).resolve().parent
    inp=Path(sys.argv[1]).read_text()
    if hashlib.sha256(inp.encode()).hexdigest()!='0bf7f5d2e60f313f38bf99647df38f2c7381a34b63ba0dec4d08e243db9c4499':
        raise ValueError('unexpected base')
    b,m,p=generalize(inp,(root/'Multi.lean').read_text(),(root/'Poles.lean').read_text())
    with Path(sys.argv[2]).open('x') as out:out.write(fuse(b,[m,p],derived=True))
