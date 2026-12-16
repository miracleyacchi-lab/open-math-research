import EchoForestLift39

/-! The number of extra arms grows exactly with the newly inserted
positions. The output is an actual chart with 1+jQ owners, not a
cost equality abstracted from a not-yet-realized cell. -/
namespace RectangularH3.Wide29.Forest39
open Echo37
noncomputable section
variable {R E K Y F : Type} {q Q T s j : ℕ} [NeZero q] [NeZero Q] [NeZero T] [Cyclic T]
    [Fintype E] [Fintype K] [Fintype F] [Fintype R] [Fintype Y]

omit [NeZero q] [NeZero Q] in
theorem grow_cost {y t k u : ℕ} (hi : 2*j+t=s+2)
    (hz : 2*(j*q+1)+y=(s+2)*k) (hQ : Q=q+u) :
    2*(j*Q+1)+(y+t*u)=(s+2)*(k+u) := by
  calc
    _ = (2*(j*q+1)+y)+(2*j+t)*u := by rw [hQ];ring
    _ = _ := by rw [hz,hi,Nat.mul_add]

theorem Insert.paid {B : Frame R E K q} {A : Frame R E (Expanded K F T) Q}
    {holes : Y → E × K} {c : K} {touch : F → K} {index : R → ZMod T}
    {r₀ : R}
    (I : Insert B A holes c touch index)
    (S : Resolves B.p B.U B.C B.x B.v B.w holes r₀ c)
    (hs : Fintype.card (Row R E)=s+2)
    (hk : Fintype.card K+s=q) (hr : Fintype.card R=j)
    (hz : 2*(j*q+1)+Fintype.card Y=(s+2)*Fintype.card K)
    (hQ : Q=q+Fintype.card F*T)
    (hc : Function.Injective A.C)
    (hn : ∀ r i k, A.value r i k≠0)
    (cover : Covers (label A.p A.U) A.C (low r₀) (.inl c)) :
    Scaled (s+2) Q (j*Q+1) 1 (Q-s) := by
  refine reduced_paid hc hn cover hs ?_ hr ?_ (I.lift S)
  · rw [Fintype.card_sum,Fintype.card_prod,ZMod.card]
    omega
  have ht : 2*j+Fintype.card E=s+2 := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,hr] at hs
    omega
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,ZMod.card,
    Fintype.card_sum,Fintype.card_prod,ZMod.card]
  exact grow_cost ht hz hQ

#print axioms grow_cost
#print axioms Insert.paid
end
end RectangularH3.Wide29.Forest39
