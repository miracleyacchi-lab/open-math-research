import FAV24SeatBalance2039
import SignedSeat2039

open scoped BigOperators
namespace RectangularH3.FA2039S

/-- Exact original outside-label subset fill, for a completely
arbitrary actual reserved type. This is the signed-seat variant too:
unused outside points are permitted; no saturation is assumed. -/
theorem fillActualOutsideSeats2039 {O R : Type*} [Fintype O] [Fintype R]
    {e K arms : ℕ} (pin : R↪O) (load : Fin e→ℕ)
    (cap : ∀s,load s≤K)
    (mass : (∑s,load s)=Fintype.card R+arms)
    (enough : K*e≤Fintype.card O+arms) :
    ∃fill : (Σs:Fin e,Fin (K-load s))↪O,
      ∀j i,fill j≠pin i := by
  classical
  let F := Σs:Fin e,Fin (K-load s)
  have cardF : Fintype.card F = ∑s:Fin e,(K-load s) := by
    simp [F,Fintype.card_sigma]
  have hsum : (∑s:Fin e,(K-load s))+(∑s:Fin e,load s)=K*e := by
    calc
      _ = ∑s:Fin e,((K-load s)+load s) := (Finset.sum_add_distrib).symm
      _ = ∑_s:Fin e,K := by
        apply Finset.sum_congr rfl
        exact fun s _=>Nat.sub_add_cancel (cap s)
      _ = _ := by simp [Nat.mul_comm]
  have hC : Fintype.card R+Fintype.card F≤Fintype.card O := by
    rw [cardF]
    omega
  let V := {o:O//o∉Set.range pin}
  have cardV : Fintype.card V=Fintype.card O-Fintype.card R := by
    dsimp [V]
    rw [Fintype.card_subtype_compl (fun o:O=>o∈Set.range pin),Fintype.card_range]
  have hF : Fintype.card F≤Fintype.card V := by rw [cardV];omega
  let f : F↪V := (Fintype.equivFin F).toEmbedding.trans
    ((Fin.castLEEmb hF).trans (Fintype.equivFin V).symm.toEmbedding)
  let v : V↪O := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨f.trans v,?_⟩
  intro j i eq
  exact (f j).property ⟨i,eq.symm⟩

/-- The actual union of reserved plus filler labels is a single
embedding into the original outside set. -/
def combinedPlaced2039 {O R F : Type*} (pin : R↪O) (fill : F↪O)
    (apart : ∀j i,fill j≠pin i) : R⊕F↪O where
  toFun := Sum.elim pin fill
  inj' := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (pin.injective h)
    · exact False.elim (apart y x h.symm)
    · exact False.elim (apart x y h)
    · exact congrArg Sum.inr (fill.injective h)

/-- The complete literal receiver placement (with correct available
label count) combines the actual row permutation capacity theorem and
outside subset fill. This is strictly finite combinatorial construction. -/
theorem actualBalancedPlacement2039 {O R : Type*} [Fintype O] [Fintype R]
    {n e K d arms : ℕ} (pin : R↪O) (w : Fin n → Fin e→ℕ)
    (spread : ∀i s t,w i s≤w i t+d+1)
    (mass : (∑i,∑s,w i s)=Fintype.card R+arms)
    (paid : (∑i,∑s,w i s)+(e-1)*d≤K*e)
    (enough : K*e≤Fintype.card O+arms) :
    ∃pi:Fin n → Equiv.Perm (Fin e),
      let load (s : Fin e) := ∑i,w i (pi i s)
      (∀s,load s≤K) ∧
      ∃fill : (Σs:Fin e,Fin (K-load s))↪O,
        ∀j i,fill j≠pin i := by
  classical
  obtain ⟨pi,cap⟩ := packetSeatsCapacityStrict2039 w d K spread paid
  let load (s : Fin e) := ∑i,w i (pi i s)
  have loadMass : (∑s,load s)=Fintype.card R+arms := by
    unfold load
    rw [Finset.sum_comm,←mass]
    apply Finset.sum_congr rfl
    intro i _
    exact Equiv.sum_comp (pi i) (w i)
  exact ⟨pi,cap,fillActualOutsideSeats2039 pin load cap loadMass enough⟩

#print axioms fillActualOutsideSeats2039
#print axioms actualBalancedPlacement2039
end RectangularH3.FA2039S
