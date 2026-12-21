import GaleBlocks
import OddSecondOverlap1000
import Mathlib.Logic.Equiv.Fin.Basic

namespace RectangularH3.BandPilotGale
open Gale
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

abbrev T := Fin 7 ⊕ Fin 1
def d (_ : T) : Nat := 5
def o (t : T) : Nat := t.elim (fun _ => 12) (fun _ => 11)
abbrev D (t : T) := Fin (d t)
abbrev O (t : T) := Fin (o t)
abbrev I (t : T) := D t ⊕ O t
abbrev Big := Fin 5 ⊕ Fin 12
abbrev Small := Fin 5 ⊕ Fin 11

private def a : Array (Array Nat) := #[#[477,516,761,959,35,145,830,957,251,314,876,427],#[275,835,259,412,649,554,86,27,873,760,845,542],#[824,332,456,795,125,305,125,457,985,135,386,406],#[912,205,506,264,20,757,62,282,502,489,117,989],#[755,970,92,731,295,546,933,279,732,162,325,978]]
def coeff12 (i : Fin 5) : Big → ℂ :=
  Sum.elim (fun j => if j=i then 1 else 0) (fun j => ((a[i.val]!)[j.val]! : Nat))

def keep : Small ↪ Big where
  toFun := Sum.map id (Fin.castLE (by decide))
  inj' := by
    intro x y h
    cases x <;> cases y
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · rename_i x y
      have hh := Sum.inr.inj h
      have he : x = y := Fin.ext (congrArg (@Fin.val 12) hh)
      exact congrArg Sum.inr he

def coeff11 (i : Fin 5) (t : Small) : ℂ := coeff12 i (keep t)

def coeff : ∀ t : T, D t → I t → ℂ
  | .inl _ => coeff12
  | .inr _ => coeff11

theorem coeff_donor (t : T) (i j : D t) : coeff t i (.inl j) = if j=i then 1 else 0 := by
  cases t <;> rfl

/-- Exact zero extension of the omitted owner. Donors, all ambient pair
equations, and retained mark coordinates are unchanged. -/
theorem nested_gale_1353 (s : Big ↪ Fin 135)
    (x y : Fin 135 → Fin 13 → ℂ) (h : GaleDirect s coeff12 x y) :
    GaleDirect (keep.trans s) coeff11 x y := by
  classical
  intro F hF hsum t
  let E (u : Big) : Fin 13 → Fin 13 → ℂ :=
    if hu : u ∈ Set.range keep then F (Classical.choose hu) else 0
  have he (t : Small) : E (keep t) = F t := by
    have hh : keep t ∈ Set.range keep := ⟨t,rfl⟩
    simp only [E,dif_pos hh]
    exact congrArg F (keep.injective (Classical.choose_spec hh))
  have hz (u : Big) (hu : u ∉ Set.range keep) : E u = 0 := dif_neg hu
  have hE (u : Big) : Nodal.Ann x y (s u) (E u) := by
    by_cases hu : u ∈ Set.range keep
    · obtain ⟨a,rfl⟩ := hu
      rw [he]
      exact hF a
    · rw [hz _ hu]
      exact Nodal.ann_zero x y _
  have hS (r : Fin 5) (j i : Fin 13) : ∑ u, coeff12 r u * E u j i = 0 := by
    refine Eq.trans ?_ (hsum r j i)
    symm
    apply Fintype.sum_of_injective keep keep.injective
    · intro u hu
      rw [hz _ hu]
      simp
    · intro u
      rw [he]
      rfl
  rw [← he]
  exact h E hE hS (keep t)

private theorem change_marks {U J : Type*} [Fintype U]
    (M : J → U → ℂ) (a b : U ↪ Fin 135)
    (h : ∃ x : Fin 135 → Fin 13 → ℂ, ∃ y : Fin 135 → Fin 13 → ℂ, GaleDirect a M x y) :
    ∃ x : Fin 135 → Fin 13 → ℂ, ∃ y : Fin 135 → Fin 13 → ℂ, GaleDirect b M x y := by
  classical
  obtain ⟨x,y,h⟩ := h
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair b a b.injective a.injective
  have he : π.symm ∘ a = b := by funext i; exact π.symm_apply_eq.mpr (hπ i).symm
  have H := Gale.gale_relabel (Equiv.refl (Fin 13)) (Equiv.refl (Fin 13)) π h
  change GaleDirect (π.symm ∘ a) M _ _ at H
  rw [he] at H
  exact ⟨_,_,H⟩

theorem grid_13_13_95_of_one_gale_witness1422
    (hBig : ∃ s : Big ↪ Fin 135, ∃ x y : Fin 135 → Fin 13 → ℂ,
      GaleDirect s coeff12 x y) : GridSpan 13 13 95 135 := by
  classical
  have hc : Fintype.card (Σ t : T, O t) = 95 := by decide +kernel
  have hd : Fintype.card (Σ t : T, D t) = 40 := by decide +kernel
  let eC : (Σ t : T, O t) ≃ Fin 95 :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hc)
  let eR : Fin 95 ⊕ (Σ t : T, D t) ≃ Fin 135 :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, hd, Fintype.card_fin])
  let eF (t : T) (u : I t) : Fin 95 ⊕ (Σ t : T, D t) :=
    u.elim (fun i => .inr ⟨t,i⟩) (fun i => .inl (eC ⟨t,i⟩))
  let eLabel (t : T) : I t ↪ Fin 135 :=
    ⟨eR ∘ eF t, by
      intro u v h
      have hh := eR.injective h
      cases u <;> cases v <;> simp_all [eF, eC.injective.eq_iff]⟩
  let ownerW (l : Σ t : T, D t) (j : Fin 95) : ℂ :=
    let t := eC.symm j
    if h : t.1=l.1 then coeff l.1 l.2 (.inr (h ▸ t.2)) else 0
  have hlocal (t : T) : ∃ x : Fin 135 → Fin 13 → ℂ,
      ∃ y : Fin 135 → Fin 13 → ℂ, GaleDirect (eLabel t) (coeff t) x y := by
    cases t with
    | inl b => obtain ⟨s,h⟩ := hBig; exact change_marks coeff12 s (eLabel (.inl b)) h
    | inr b =>
      obtain ⟨s,x,y,h⟩ := hBig
      exact change_marks coeff11 (keep.trans s) (eLabel (.inr b)) ⟨x,y,nested_gale_1353 s x y h⟩
  refine Gale.grid_of_gale_blocks eR ownerW eLabel coeff hlocal ?_ ?_ ?_
  · intro t j u
    rcases u with i|i
    · change ownerRelation eR ownerW ⟨t,j⟩ (eR (.inr ⟨t,i⟩)) = coeff t j (.inl i)
      simp [ownerRelation,coeff_donor]
    · change ownerRelation eR ownerW ⟨t,j⟩ (eR (.inl (eC ⟨t,i⟩))) = coeff t j (.inr i)
      simp only [ownerRelation,Equiv.symm_apply_apply]
      unfold ownerW
      have h := congrArg (fun z : Σ t : T, O t =>
        if hz : z.1=t then coeff t j (.inr (hz ▸ z.2)) else 0)
        (eC.symm_apply_apply (⟨t,i⟩ : Σ t : T, O t))
      exact h.trans (dif_pos rfl)
  · intro t j p hp
    obtain ⟨p,rfl⟩ := eR.surjective p
    rcases p with p|⟨t',i⟩
    · obtain ⟨⟨t',i⟩,rfl⟩ := eC.surjective p
      have h : t' ≠ t := by
        intro eq; subst t'
        exact hp ⟨.inr i,rfl⟩
      simp [ownerRelation,ownerW,h]
    · have h : t' ≠ t := by
        intro eq; subst t'
        exact hp ⟨.inl i,rfl⟩
      have h' : (⟨t',i⟩ : Σ t : T, D t) ≠ ⟨t,j⟩ :=
        fun eq => h (congrArg Sigma.fst eq)
      simp [ownerRelation,h']
  · intro p
    obtain ⟨p,rfl⟩ := eR.surjective p
    rcases p with p|⟨t,j⟩
    · obtain ⟨⟨t,j⟩,rfl⟩ := eC.surjective p
      exact ⟨t,.inr j,rfl⟩
    · exact ⟨t,.inl j,rfl⟩

#print axioms nested_gale_1353
#print axioms grid_13_13_95_of_one_gale_witness1422
end
end RectangularH3.BandPilotGale
