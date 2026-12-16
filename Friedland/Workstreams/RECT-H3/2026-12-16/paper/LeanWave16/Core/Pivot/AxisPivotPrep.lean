import AxisPivotLocal
import AxisGraphCoverage
import GenericPivots
import OverlapLift

/-! Transfer the overlapped test to every ordered choice of the actual
labels. Common openness also bounds the normal dimension at each pivot.
Only an upper bound is needed for the disjoint descent. -/
namespace RectangularH3.AxisGraph.Pivot
open Gale Nodal
noncomputable section
variable {a b d q R : ℕ}

theorem realize_overlap (ha : 4 ≤ a) (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hN : q+(d+1) ≤ b) (hL : L a b=d*q+1) (hR : a*b=R+(L a b+d))
    (e : Keys q d ↪ Fin R) :
    ∃ x : Fin R → Fin a → ℂ, ∃ y : Fin R → Fin b → ℂ,
      GaleDirect (overlap e) charge x y := by
  have hslots : d*q ≤ b+(a-3) := by unfold L at hL; omega
  obtain ⟨s,P,hr,hc⟩ := slot_data hd hq hN hslots
  let r := fun g => s (.inr g)
  obtain ⟨x,y,H⟩ := overlap_witness s P hc
  let f : Fin R ≃ Label P r := Fintype.equivOfCardEq (by
    rw [label_card P r hr,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    have he : (a-3)*(b-1) + a + 3*b = a*b+3 := by
      calc
        _ = (a-3)*(b-1) + ((a-3)+3) + 3*((b-1)+1) :=
          congrArg₂ (· + ·) (congrArg ((a-3)*(b-1) + ·) (show a = a-3+3 by omega))
            (congrArg (3 * ·) (show b = b-1+1 by omega))
        _ = ((a-3)+3)*((b-1)+1)+3 := by ring
        _ = _ := by rw [Nat.sub_add_cancel (show 3 ≤ a by omega),
          Nat.sub_add_cancel (show 1 ≤ b by omega)]
    unfold L at hR
    omega)
  let A : Fin a ≃ Row (Fin (a-3)) := Fintype.equivOfCardEq (by
    simp only [Row,Fintype.card_option,Fintype.card_fin]
    omega)
  let l := labelMarks s P r
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (f ∘ e) l
    (f.injective.comp e.injective) l.injective
  let z := f.trans σ
  have ht (k : Keys q d) : z.symm (l k) = e k := z.symm_apply_eq.mpr (hσ k).symm
  have he : z.symm ∘ overlap l = overlap e := by
    funext t
    rcases t with ⟨i,_|j⟩|_
    · exact ht (.inr i.succ)
    · exact ht (.inl j)
    · exact ht (.inr 0)
  rw [← he]
  exact ⟨_,_,gale_relabel A (Equiv.refl _) z H⟩

theorem prepared (ha : 4 ≤ a) (hb : a ≤ b) (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hN : q+(d+1) ≤ b) (hL : L a b=d*q+1) (hR : a*b=R+(L a b+d)) (hbR : b ≤ R) :
    ∃ z : Vars (Fin a) (Fin b) (Fin R) → ℂ,
      (∀ p, Module.finrank ℂ (normal z p) ≤ d) ∧
      (∀ s : Group q ↪ Fin R, Direct s (Xat z) (Yat z)) ∧
      (∀ e : Keys q d ↪ Fin R, GaleDirect (overlap e) charge (Xat z) (Yat z)) := by
  classical
  have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  let Z := Vars (Fin a) (Fin b) (Fin R) → ℂ
  have hD : Contact.Generic (fun z : Z => ∀ s : Group q ↪ Fin R,
      Direct s (Xat z) (Yat z)) := by
    apply Contact.generic_forall
    intro s
    apply generic_direct
    exact marked_direct ha hb hd hR (by omega : 2≤q) (by omega) (by simp [Group]) s
  have hO : Contact.Generic (fun z : Z => ∀ e : Keys q d ↪ Fin R,
      GaleDirect (overlap e) charge (Xat z) (Yat z)) :=
    Contact.generic_forall (fun e =>
      generic_gale (overlap e) charge (realize_overlap ha hd hq hN hL hR e))
  have hRad : Contact.Generic (fun z : Z =>
      Module.finrank ℂ (radSpace z) = (q+1)*d+1) := by
    have hh : Fintype.card (Fin R) ≤ Fintype.card (Fin a)*Fintype.card (Fin b) := by
      simp only [Fintype.card_fin]; omega
    apply (generic_radial hh).mono
    intro z hz
    rw [radSpace_dim z hz,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
      Nat.add_mul q 1 d,one_mul,Nat.mul_comm q d]
    omega
  obtain ⟨z,hdir,hW⟩ := (hD.and hRad).nonempty
  obtain ⟨s⟩ : Nonempty (Group q ↪ Fin R) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Group,Fintype.card_option,Fintype.card_fin];omega)
  have hex : ∃ p, Module.finrank ℂ (normal z p) ≤ d := by
    by_contra! h
    have hle := Submodule.finrank_mono (normalSum_le_rad z s)
    rw [normalSum_dim z s (hdir s),hW] at hle
    have hge : (∑ _ : Group q, (d+1)) ≤ ∑ t : Group q, Module.finrank ℂ (normal z (s t)) :=
      Finset.sum_le_sum (fun t _ => h (s t))
    have hh := hge.trans hle
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,
      smul_eq_mul,Nat.mul_add (q+1) d,mul_one] at hh
    omega
  obtain ⟨p,hp⟩ := hex
  have hdim : Contact.Generic (fun z : Z => ∀ p, Module.finrank ℂ (normal z p) ≤ d) :=
    (all_normals_le z p).mono (fun _ h p => (h p).trans hp)
  exact (hdim.and (hD.and hO)).nonempty

#print axioms prepared
end
end RectangularH3.AxisGraph.Pivot
