import Upper47RawProductMatrices
import Mathlib.Logic.Equiv.Basic
namespace RectangularH3.External.Upper47
theorem swap_fixes_high {a cut : ℕ} (l r : Fin a) (hl : l.val < cut) (hr : r.val < cut)
    (x : Fin a) (hx : cut ≤ x.val) : Equiv.swap l r x = x := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; subst x; omega
  · intro h; subst x; omega

theorem low_row_swap_preserves_low {a cut : ℕ} (l r x : Fin a)
    (hl : l.val < cut) (hr : r.val < cut) (hx : x.val < cut) : (Equiv.swap l r x).val < cut := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

theorem physical_one_mark_normalization {a cut : ℕ} (src zero : Fin a)
    (hs : src.val < cut) (hz : zero.val < cut) :
    ∃ ρ : Equiv.Perm (Fin a), ρ src = zero ∧ ∀ x : Fin a, cut ≤ x.val → ρ x = x :=
  ⟨Equiv.swap src zero, Equiv.swap_apply_left .., swap_fixes_high src zero hs hz⟩

theorem physical_two_mark_normalization {a cut : ℕ} (src tgt zero one : Fin a)
    (hs : src.val < cut) (ht : tgt.val < cut) (hz : zero.val < cut) (ho : one.val < cut)
    (hst : src ≠ tgt) (hzo : zero ≠ one) :
    ∃ ρ : Equiv.Perm (Fin a), ρ src = zero ∧ ρ tgt = one ∧ ∀ x : Fin a, cut ≤ x.val → ρ x = x := by
  let p := Equiv.swap src zero
  let q := Equiv.swap (p tgt) one
  have hp : p src = zero := Equiv.swap_apply_left ..
  have hlo : (p tgt).val < cut := low_row_swap_preserves_low src zero tgt hs hz ht
  have hne : zero ≠ p tgt := fun he => hst (p.injective (hp.trans he))
  refine ⟨p.trans q, ?_, ?_, ?_⟩
  · change q (p src) = zero
    rw [hp]
    exact Equiv.swap_apply_of_ne_of_ne hne hzo
  · exact Equiv.swap_apply_left ..
  · intro x hx
    change q (p x) = x
    rw [show p x = x from swap_fixes_high src zero hs hz x hx]
    exact swap_fixes_high (p tgt) one hlo ho x hx

section
open MvPolynomial
variable {G : Type*} (L : MarkedLayout G) (g h : G)
def relabelGroupRow (ρ : Equiv.Perm (Fin L.a)) (k : G) (v : GroupVar L k) : GroupVar L k :=
  (v.1, Sum.map ρ id v.2)
def relabelPairRow (ρ : Equiv.Perm (Fin L.a)) (v : PairVar L g h) : PairVar L g h :=
  ⟨⟨v.val.1, relabelGroupRow L ρ v.val.1 v.val.2⟩, v.property⟩
abbrev relabelCellRow (ρ : Equiv.Perm (Fin L.a)) (k : G) (i : Cell L k) : Cell L k := (ρ i.1, i.2)
variable {K : Type*} [CommRing K]
theorem relabel_rawR_eval (ρ : Equiv.Perm (Fin L.a)) (x : PairVar L g h → K)
    (l : Fin (L.unmarked g)) (i : Cell L g) :
    eval₂Hom (Int.castRingHom K) (x ∘ relabelPairRow L g h ρ) (rawR L g h (.inl l) i) =
    eval₂Hom (Int.castRingHom K) x (rawR L g h (.inl l) (relabelCellRow L ρ g i)) := by
  simp only [read_R_unmarked]
  rfl

theorem relabel_rawD_eval (ρ : Equiv.Perm (Fin L.a)) (x : PairVar L g h → K)
    (l : Fin (L.unmarked h)) (i : Cell L h) :
    eval₂Hom (Int.castRingHom K) (x ∘ relabelPairRow L g h ρ) (rawD L g h (.inl l) i) =
    eval₂Hom (Int.castRingHom K) x (rawD L g h (.inl l) (relabelCellRow L ρ h i)) := by
  simp only [read_D_unmarked]
  rfl

theorem relabel_rawPrivate_eval_fixed (ρ : Equiv.Perm (Fin L.a)) (x : PairVar L g h → K)
    (k s : ℕ) (fixHigh : ∀ i : Fin L.a, k ≤ i.val → ρ i = i)
    (i : {i : Cell L g // k ≤ i.1.val ∧ s ≤ i.2.val}) (l : Fin (L.unmarked g)) :
    eval₂Hom (Int.castRingHom K) (x ∘ relabelPairRow L g h ρ) (rawPrivate L g h k s i l) =
    eval₂Hom (Int.castRingHom K) x (rawPrivate L g h k s i l) := by
  simp only [read_private, Function.comp_apply]
  change x (srcVar L g h (l, Sum.inl (ρ i.val.1))) * x (srcVar L g h (l, Sum.inr i.val.2)) = _
  rw [fixHigh _ i.property.1]
end
section
open MvPolynomial
variable {G : Type*} (L : MarkedLayout G) (g h : G)
abbrev relabelLayoutRows (ρ : Equiv.Perm (Fin L.a)) : MarkedLayout G :=
  { L with mark := fun k => (L.mark k).map (relabelCellRow L ρ k) }
theorem relabelCellRow_injective (ρ : Equiv.Perm (Fin L.a)) (k : G) :
    Function.Injective (relabelCellRow L ρ k) := by
  intro x y he
  have e₁ : ρ x.1 = ρ y.1 := congrArg (fun w : Cell L k => w.1) he
  have e₂ : x.2 = y.2 := congrArg (fun w : Cell L k => w.2) he
  exact Prod.ext (ρ.injective e₁) e₂

theorem relabel_markPolynomial (ρ : Equiv.Perm (Fin L.a)) (k : G) (i : Cell L k) :
    markPolynomial L g h k i = markPolynomial (relabelLayoutRows L ρ) g h k (relabelCellRow L ρ k i) := by
  have hall : (relabelLayoutRows L ρ).mark k = some (relabelCellRow L ρ k i) ↔ L.mark k = some i := by
    change (L.mark k).map (relabelCellRow L ρ k) = some (relabelCellRow L ρ k i) ↔ L.mark k = some i
    cases L.mark k with
    | none => simp
    | some m =>
      constructor
      · intro hm
        exact congrArg some (relabelCellRow_injective L ρ k (Option.some.inj hm))
      · intro hm
        exact congrArg (fun j => some (relabelCellRow L ρ k j)) (Option.some.inj hm)
  simp only [markPolynomial]
  by_cases hm : L.mark k = some i
  · rw [if_pos hm, if_pos (hall.mpr hm)]
  · rw [if_neg hm, if_neg (fun hn => hm (hall.mp hn))]
end
#print axioms physical_two_mark_normalization
#print axioms relabel_rawR_eval
#print axioms relabel_rawD_eval
#print axioms relabel_rawPrivate_eval_fixed
#print axioms relabel_markPolynomial
end RectangularH3.External.Upper47
