import ManyEndpoints
import GraphSlotsG59

namespace RectangularH3.ShortEdges.Many
open scoped BigOperators
open G59
noncomputable section
variable {a k ell r : ℕ}

abbrev ESide (r ell : ℕ) := (Fin (r-ell) ⊕ Fin ell) × Bool

theorem slots_count (ha : 2*ell≤a) :
    Fintype.card (Slot ell (a-2*ell) k) = a*k+(a-ell) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fintype.sum_sum_type]
  change (∑ _x : Fin ell, k) + ((∑ _x : Fin ell, (k+1)) + (∑ _x : Fin (a-2*ell), (k+1))) = _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change ell*k + (ell*(k+1) + (a-2*ell)*(k+1)) = _
  have hs : a=ell+ell+(a-2*ell) := by omega
  have hp : a*k=ell*k+ell*k+(a-2*ell)*k := by
    conv_lhs => rw [hs]
    ring
  rw [Nat.mul_add,Nat.mul_add]
  omega

def slotsEquiv (hk : 0<k) (ha : 2*ell≤a) (hle : ell≤r) (hcount : 2*r=a*k+(a-ell))
    (f : Fin (r-ell) ⊕ Fin (r-ell) ≃ PSlot ell (a-2*ell) k) :
    ESide r ell ≃ Slot ell (a-2*ell) k := by
  apply Equiv.ofBijective (endSlot hk f)
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨endSlot_inj hk f,?_⟩
  rw [slots_count ha]
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
  omega

def verticesEquiv (ha : 2*ell≤a) : Fin a ≃ Vert ell (a-2*ell) :=
  Fintype.equivOfCardEq (by simp [Vert]; omega)

def edgesEquiv (hle : ell≤r) : Fin r ≃ Fin (r-ell) ⊕ Fin ell :=
  Fintype.equivOfCardEq (by simp; omega)

def backLabels {u : ℕ} (p : Fin r ≃ Fin (r-ell) ⊕ Fin ell)
    (V : Fin a ≃ Vert ell u) (F : ESide r ell ≃ Slot ell u k) :
    Fin r → Bool → Fin a := fun t s => V.symm (F (p t,s)).1

theorem degree {u : ℕ} (p : Fin r ≃ Fin (r-ell) ⊕ Fin ell)
    (V : Fin a ≃ Vert ell u) (F : ESide r ell ≃ Slot ell u k) (i : Fin a) :
    Fintype.card (Inc r (backLabels p V F) i) = deg k (V i) := by
  let U := (p.prodCongr (Equiv.refl Bool)).trans F
  let equiv : Inc r (backLabels p V F) i ≃ {t : Fin r × Bool // (U t).1=V i} :=
    Equiv.subtypeEquivRight (fun t => by
      change V.symm (U t).1=i ↔ (U t).1=V i
      exact V.symm_apply_eq)
  exact (Fintype.card_congr equiv).trans (card_inc_of_slots (deg k) U (V i))

theorem label_iff (e : Fin r → Bool → Fin a) (i : Fin a) (t : Fin r) :
    t ∈ labels e i ↔ ∃ b, e t b=i := by
  classical
  unfold labels
  constructor
  · intro h
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨s.val.2,s.property⟩
  · rintro ⟨b,hb⟩
    exact Finset.mem_image.mpr ⟨⟨(t,b),hb⟩,Finset.mem_univ _,rfl⟩

end
end RectangularH3.ShortEdges.Many
