import Plateau818
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 150000
variable {a b c s : ℕ}

theorem reduce819 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (band:band772 a b c) (bad:¬GridSpan a b c (expected a b c))
    (long:216≤L a b) :
    ∃ s:ℕ, 11≤s ∧ s≤15 ∧ ¬Mini.book812 s=true := by
  obtain ⟨_,_,cap,_,_,_,n,_,area⟩:=bound800 st ha edge band bad
  obtain ⟨cc,big,small⟩:=band
  let s:=(deficit a b c+72)/L a b
  change 8≤s ∧ s≤21 ∧ b<cut s ∧ 3*s<a ∧ 3*s*(a-20)≤(a-3*s)*b+216 ∧ s*s≤L a b+3*s+12 at n
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have lp:0<L a b:=by omega
  have actual:=bound813 st ha edge ⟨cc,big,small⟩ bad
  have ht:s<16:=(Nat.div_lt_iff_lt_mul lp).mpr actual
  have hs:11≤s:=by
    have k:keep793 s a b:=area.2.resolve_left (by omega)
    have base:8≤s:=n.1
    by_contra! z
    have q:(ceilings s).2.2=215:=by interval_cases s <;> rfl
    have m:=k.2.2
    rw [q] at m
    omega
  refine ⟨s,hs,by omega,fun h=>?_⟩
  have low:s*L a b≤deficit a b c+72:=Nat.div_mul_le_self _ _
  have high:deficit a b c+72<(s+1)*L a b:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  obtain ⟨le,eq⟩:=top709 (c:=c) ha ab (by omega) (by omega)
  let x:=expected a b c*L a b/deficit a b c
  have ex : deficit a b x=deficit a b c:=by unfold deficit;rw [eq]
  have xtop : x=expected a b x*L a b/deficit a b x:=by rw [eq,ex]
  change c≤x at le
  obtain ⟨_,_,t,u,v,z⟩:=n
  have ok:=plateau818 (c:=x) ha ab (by omega) hs (by omega) long h t cap u v z (by omega)
    (by rw [ex];omega) (by rw [ex];omega) (by rw [ex];omega) xtop
  exact bad (grid_on_smaller_critical_plateau le eq.symm (complex_of_grid ok))

theorem dimensions819 {l r e:ℕ} (ha:48≤a) (ab:a≤b) (ll:l+2=a+b) (short:l<216)
    (eq:r+e=a*b) (price:c*e≤r*l) (big:8*l<e) : a≤108 ∧ b≤169 ∧ c≤1256 := by
  have lp:0<l:=by omega
  have v:=Nat.mul_le_mul_left c big.le
  have w:8*c≤r:=by
    apply Nat.le_of_mul_le_mul_right _ lp
    nlinarith only [v,price]
  have q:4*(a*b)≤(l+2)*(l+2):=by rw [ll];nlinarith only [sq_nonneg ((a:ℤ)-b)]
  have z:4*(a*b)≤32*l+40209:=by
    have g:=Nat.mul_le_mul (show l≤215 by omega) (show l-28≤187 by omega)
    zify [show 28≤l by omega] at g
    nlinarith only [q,g]
  omega
#print axioms reduce819
#print axioms dimensions819
end RectangularH3.Upper.Ridge
