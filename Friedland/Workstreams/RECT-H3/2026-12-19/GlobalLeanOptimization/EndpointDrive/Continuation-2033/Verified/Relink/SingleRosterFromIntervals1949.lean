import PureQuotaFixedClass1949
namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat

/-- Exact owner arithmetic for one width class. The quota column is deliberately
not an input: it will be constructed from interval feasibility. -/
structure SingleRosterOwner1949 (a b c r : ℕ) where
  ha : 8 ≤ a
  M : Fin a → ℕ
  hR : (∑ i, M i)=r
  w : ℕ
  Smax : ℕ
  Qmax : ℕ
  hS : ∀ i, M i ≤ Smax
  hminS : ∀ i, (((a+a-1)/a)+1)*(2*(w+1)-1) ≤ M i
  h₁ : (a+a-1)*(2*(w+1)-1)+(Smax+2*Qmax) ≤ r
  h₂ : (a+a-1)*(2*(w+1)-1)+(2*Smax+Qmax) ≤ r
  bm : ∀ g, M g ≤ b
  ct : ∀ g, M g+M ((finRotate a).symm g)<c
  full : ∀ g, b≤M g+M ((finRotate a).symm g)
  weights : ∀ i, w=M i+M (finRotate a i)-b
  hsize : ∀ g, 2*w+1≤c-(M g+M ((finRotate a).symm g))

/-- The box is tested on the literal residual capacity and signed demand,
not on independent surrogate row counts. -/
theorem single_roster_of_intervals1949 {a b c r : ℕ} (p : SingleRosterOwner1949 a b c r)
    (h : let C := fun g => b-p.M g
     let t := fun g => c-(p.M g+p.M ((finRotate a).symm g))
     let D := fun g => (((C g)*(t g) : ℕ):ℤ) -
        ((r-p.M g-p.M ((finRotate a).symm g):ℕ):ℤ)
     let lo := fun g => max (2*(2*(p.w+1)-1))
       (if p.w=0 then 0 else (D g).toNat ⌈/⌉ p.w)
     let up := fun g => min p.Qmax ((C g/(p.w+1))*t g)
     (p.w=0 → ∀ g,D g≤0) ∧ (∀ g,lo g≤up g) ∧ (∑ g,lo g)≤r ∧ r≤∑ g,up g) :
    Nonempty (PureNumericRoster1858 a b c r) := by
  let C := fun g => b-p.M g
  let t := fun g => c-(p.M g+p.M ((finRotate a).symm g))
  let D := fun g => (((C g)*(t g) : ℕ):ℤ) -
        ((r-p.M g-p.M ((finRotate a).symm g):ℕ):ℤ)
  have ht : ∀ g,0<t g := fun g => Nat.sub_pos_of_lt (p.ct g)
  have hx := (quota_fixed_class_feasible_iff1949 p.w p.Qmax r (fun _=>0) C t (fun _=>0) D ht).2
    (by refine ⟨fun _=>Nat.zero_le _,?_,?_,?_,?_⟩
        · exact h.1
        · simpa only [C,t,D,Nat.sub_zero,Int.ofNat_zero,sub_zero] using h.2.1
        · simpa only [C,t,D,Nat.sub_zero,Int.ofNat_zero,sub_zero] using h.2.2.1
        · simpa only [C,t,Nat.sub_zero] using h.2.2.2)
  obtain ⟨q,hq,hQ⟩ := hx
  let cls (j : Fin 1) : Fin a ≃ {i : Fin a // (0:Fin 1)=j} :=
    { toFun := fun i=>⟨i,Subsingleton.elim _ _⟩, invFun := Subtype.val,
      left_inv := fun _=>rfl, right_inv:=fun _=>Subtype.ext rfl }
  refine ⟨{
    ha := p.ha
    k := 1
    M := p.M
    hR := p.hR
    d := fun _ => 0
    Q := fun _ => q
    n := fun _ => a
    w := fun _ => p.w
    Smax := fun _ => p.Smax
    Qmax := fun _ => p.Qmax
    cls := cls
    hn := fun _ => by have := p.ha; omega
    hna := fun _ => le_rfl
    hS := ?_
    hQ := ?_
    balance := ?_
    hminS := ?_
    hminQ := ?_
    h₁ := ?_
    h₂ := ?_
    bm := p.bm
    ct := p.ct
    full := p.full
    weights := p.weights
    hsize := ?_
    hK := ?_
    hX := ?_ }⟩
  · intro j i
    exact p.hS i
  · intro _ g
    exact (hQ g).2.1
  · intro j
    exact p.hR.trans hq.symm
  · intro j i
    exact p.hminS i
  · intro _ g
    exact (hQ g).1
  · intro _
    rw [hq]
    exact p.h₁
  · intro _
    rw [hq]
    exact p.h₂
  · intro g _
    exact p.hsize g
  · intro g
    simpa only [Fin.sum_univ_one,zero_add] using (hQ g).2.2.1
  · intro g
    simpa only [Fin.sum_univ_one,zero_add,p.hR] using (hQ g).2.2.2

#print axioms single_roster_of_intervals1949
end RectangularH3.EarlyTransport46
