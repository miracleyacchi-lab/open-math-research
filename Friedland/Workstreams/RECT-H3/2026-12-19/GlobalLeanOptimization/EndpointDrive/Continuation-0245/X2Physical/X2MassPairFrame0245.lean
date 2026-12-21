import X2PairBanksReadback0134
import Mathlib.LinearAlgebra.Pi

/-! Zero-mass version of the original paired W′ chart. An unused or a
left-pair label absorbs the singles; the actual paired left/right and
single labels themselves never move. -/
namespace RectangularH3.X2
open LinearMap
open scoped BigOperators
variable {k A B C : Type*} [Field k] [Fintype A] [Fintype B] [Fintype C]

def massAnchor0245 : A ⊕ C → PairLabels0134 A B C :=
  Sum.elim (fun a => .inl (.inl a)) (fun c => .inr (.inr c))

def massSign0245 : PairLabels0134 A B C → k
  | .inl (.inr _) => -1
  | _ => 1

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem anchor_ne_right_0245 (a : A ⊕ C) (i : A) :
    massAnchor0245 (B:=B) a ≠ .inl (.inr i) := by
  cases a <;> simp [massAnchor0245]

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem anchor_ne_single_0245 (a : A ⊕ C) (i : B) :
    massAnchor0245 a ≠ .inr (.inl i) := by
  cases a <;> simp [massAnchor0245]

noncomputable def massSingle0245 (a : A ⊕ C) : PairLabels0134 A B C → k := by
  classical
  exact Pi.single (massAnchor0245 a) 1

noncomputable def massCorrection0245 (a : A ⊕ C) :
    ((A → k) × (B → k)) →ₗ[k] (PairLabels0134 A B C → k) := by
  classical
  exact
    { toFun := fun v => (∑ i, v.2 i) • massSingle0245 a
      map_add' := by intro u v; rw [show (∑ i,(u+v).2 i) = (∑ i,u.2 i)+(∑ i,v.2 i) from Finset.sum_add_distrib]; exact add_smul _ _ _
      map_smul' := by
        intro r v
        change (∑ i, r * v.2 i) • _ = r • ((∑ i,v.2 i) • _)
        rw [← Finset.mul_sum, mul_smul] }

noncomputable def massPairFrame0245 (a : A ⊕ C) :
    ((A → k) × (B → k)) →ₗ[k] (PairLabels0134 A B C → k) :=
  pairedFrame0134 massSign0245 - massCorrection0245 a

noncomputable def massPairSubframe0245 (a : A ⊕ C) :
    (A → k) →ₗ[k] (PairLabels0134 A B C → k) :=
  massPairFrame0245 a ∘ₗ
    (LinearMap.id : (A → k) →ₗ[k] (A → k)).prod (0 : (A → k) →ₗ[k] (B → k))

omit [Fintype A] [Fintype C] in
private theorem correction_right_0245 (a : A ⊕ C) (i : A) (v : (A→k)×(B→k)) :
    massCorrection0245 a v (.inl (.inr i)) = 0 := by
  classical
  change (∑ j,v.2 j) * massSingle0245 a (.inl (.inr i)) = 0
  have hn := (anchor_ne_right_0245 (B:=B) a i).symm
  simp [massSingle0245,hn]

omit [Fintype A] [Fintype C] in
private theorem correction_single_0245 (a : A ⊕ C) (i : B) (v : (A→k)×(B→k)) :
    massCorrection0245 a v (.inr (.inl i)) = 0 := by
  classical
  change (∑ j,v.2 j) * massSingle0245 a (.inr (.inl i)) = 0
  have hn := anchor_ne_single_0245 a i
  simp [massSingle0245,Ne.symm hn]

omit [Fintype A] [Fintype C] in
theorem mass_pair_right_0245 (a : A ⊕ C) (i : A) (v : (A→k)×(B→k)) :
    massPairFrame0245 a v (.inl (.inr i)) = -v.1 i := by
  change (-1:k) * v.1 i - massCorrection0245 a v (.inl (.inr i)) = _
  rw [correction_right_0245,sub_zero,neg_one_mul]

omit [Fintype A] [Fintype C] in
theorem mass_pair_single_0245 (a : A ⊕ C) (i : B) (v : (A→k)×(B→k)) :
    massPairFrame0245 a v (.inr (.inl i)) = v.2 i := by
  change (1:k) * v.2 i - massCorrection0245 a v (.inr (.inl i)) = _
  rw [correction_single_0245,sub_zero,one_mul]

omit [Fintype A] [Fintype C] in
theorem mass_pair_frame_injective_0245 (a : A ⊕ C) :
    Function.Injective (massPairFrame0245 (B:=B) (k:=k) a) := by
  intro v w h
  apply Prod.ext
  · funext i
    have hx := congrFun h (.inl (.inr i))
    rwa [mass_pair_right_0245,mass_pair_right_0245,neg_inj] at hx
  · funext i
    have hx := congrFun h (.inr (.inl i))
    rwa [mass_pair_single_0245,mass_pair_single_0245] at hx

theorem mass_pair_total_zero_0245 (a : A ⊕ C) (v : (A→k)×(B→k)) :
    ∑ l, massPairFrame0245 a v l = 0 := by
  classical
  have hc : ∑ l, massCorrection0245 a v l = ∑ i,v.2 i := by
    change (∑ l, (∑ i,v.2 i) * massSingle0245 a l) = _
    rw [← Finset.mul_sum]
    simp [massSingle0245,Pi.single_apply]
  change (∑ l, (pairedFrame0134 massSign0245 v l - massCorrection0245 a v l)) = 0
  rw [Finset.sum_sub_distrib,hc, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [pairedFrame0134,LinearMap.coe_mk,AddHom.coe_mk,massSign0245,
    one_mul,neg_one_mul, Finset.sum_neg_distrib, Finset.sum_const_zero,
    add_neg_cancel,zero_add,add_zero,sub_self]

omit [Fintype A] [Fintype C] in
theorem mass_pair_forget_singles_0245 (a : A ⊕ C) (u : A → k)
    (l : PairLabels0134 A B C) :
    massPairFrame0245 a (u,0) l =
      massSign0245 l * pairedFrame0134 (fun _ => (1:k)) (u,0) l := by
  classical
  have hc : massCorrection0245 (A:=A) (B:=B) (C:=C) (k:=k) a (u,(0 : B → k)) = 0 := by
    change (∑ i : B, (0:k)) • massSingle0245 (B:=B) (k:=k) a = (0 : PairLabels0134 A B C → k)
    simp
  change pairedFrame0134 massSign0245 (u,0) l - massCorrection0245 a (u,0) l = _
  rw [hc]
  rcases l with (a|c)
  · cases a <;> simp [pairedFrame0134,massSign0245]
  · cases c <;> simp [pairedFrame0134,massSign0245]

end RectangularH3.X2
#print axioms RectangularH3.X2.mass_pair_frame_injective_0245
#print axioms RectangularH3.X2.mass_pair_total_zero_0245
#print axioms RectangularH3.X2.mass_pair_forget_singles_0245
