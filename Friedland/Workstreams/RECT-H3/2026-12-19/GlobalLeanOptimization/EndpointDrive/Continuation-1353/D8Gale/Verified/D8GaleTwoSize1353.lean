import GaleBlocks
import OddSecondOverlap1000
import Mathlib.Logic.Equiv.Fin.Basic

namespace RectangularH3.Case3aD8Gale
open Gale
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

abbrev T := Fin 3 ⊕ Fin 19
def d (t : T) : Nat := t.elim (fun _ => 8) (fun _ => 2)
def o (t : T) : Nat := t.elim (fun _ => 49) (fun _ => 12)
abbrev D (t : T) := Fin (d t)
abbrev O (t : T) := Fin (o t)
abbrev I (t : T) := D t ⊕ O t
abbrev I8 := Fin 8 ⊕ Fin 49
abbrev I2 := Fin 2 ⊕ Fin 12

private def a8 : Array (Array Nat) := #[#[477,516,761,959,35,145,830,957,251,314,876,427,275,835,259,412,649,554,86,27,873,760,845,542,824,332,456,795,125,305,125,457,985,135,386,406,912,205,506,264,20,757,62,282,502,489,117,989,755],#[970,92,731,295,546,933,279,732,162,325,978,424,520,295,116,428,629,459,783,366,618,779,925,431,39,724,533,879,463,371,62,461,647,777,860,216,598,811,262,347,847,586,514,679,515,989,759,54,149],#[549,827,69,689,766,794,881,193,560,809,361,193,483,82,221,862,673,869,847,884,313,476,622,276,927,7,845,651,255,726,416,843,1007,284,474,217,698,645,852,812,985,972,902,151,42,486,348,902,804],#[426,580,594,898,24,494,679,457,927,959,834,468,893,73,666,270,247,685,775,896,213,879,838,317,63,778,832,464,165,147,378,763,319,31,697,750,180,565,399,505,5,640,264,559,424,615,106,367,638],#[774,383,24,731,509,659,160,435,891,875,319,637,84,817,270,344,974,548,882,198,764,1005,77,245,148,259,313,73,905,260,929,769,174,704,780,129,130,379,69,424,484,670,577,460,222,591,459,847,704],#[733,576,368,284,452,576,371,147,110,44,205,411,286,178,316,720,315,927,581,139,980,889,781,158,798,706,766,719,602,344,925,989,695,361,504,565,77,89,492,566,214,266,133,924,510,277,792,967,297],#[906,775,801,530,918,150,88,973,494,405,736,297,642,854,810,125,977,740,704,189,931,396,949,233,94,848,588,393,984,983,11,630,815,699,606,526,538,311,144,399,702,949,971,203,30,997,677,765,821],#[363,873,647,649,384,346,384,720,508,20,16,194,498,605,980,786,288,518,754,892,446,722,211,463,913,385,16,796,306,442,1008,390,264,235,856,216,611,239,813,724,635,429,365,958,767,395,26,129,450]]
private def a2 : Array (Array Nat) := #[#[464,375,992,481,800,128,378,224,144,567,142,391],#[692,798,564,610,297,869,186,738,89,607,253,290]]
private def table (A : Array (Array Nat)) (i j : Nat) : ℂ := ((A[i]!)[j]! : Nat)

def coeff8 (i : Fin 8) : I8 → ℂ :=
  Sum.elim (fun j => if j=i then 1 else 0) (fun j => table a8 i.val j.val)
def coeff2 (i : Fin 2) : I2 → ℂ :=
  Sum.elim (fun j => if j=i then 1 else 0) (fun j => table a2 i.val j.val)

def coeff : ∀ t : T, D t → I t → ℂ
  | .inl _ => coeff8
  | .inr _ => coeff2

theorem coeff_donor (t : T) (i j : D t) : coeff t i (.inl j) = if j=i then 1 else 0 := by
  cases t <;> rfl

private theorem change_marks {U J : Type*} [Fintype U]
    (M : J → U → ℂ) (a b : U ↪ Fin 437)
    (h : ∃ x : Fin 437 → Fin 13 → ℂ, ∃ y : Fin 437 → Fin 38 → ℂ, GaleDirect a M x y) :
    ∃ x : Fin 437 → Fin 13 → ℂ, ∃ y : Fin 437 → Fin 38 → ℂ, GaleDirect b M x y := by
  classical
  obtain ⟨x,y,h⟩ := h
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair b a b.injective a.injective
  have he : π.symm ∘ a = b := by funext i; exact π.symm_apply_eq.mpr (hπ i).symm
  have H := Gale.gale_relabel (Equiv.refl (Fin 13)) (Equiv.refl (Fin 38)) π h
  change GaleDirect (π.symm ∘ a) M _ _ at H
  rw [he] at H
  exact ⟨_,_,H⟩

theorem grid_13_38_375_of_two_gale_witnesses1353
    (h8 : ∃ s : I8 ↪ Fin 437, ∃ x : Fin 437 → Fin 13 → ℂ,
      ∃ y : Fin 437 → Fin 38 → ℂ, GaleDirect s coeff8 x y)
    (h2 : ∃ s : I2 ↪ Fin 437, ∃ x : Fin 437 → Fin 13 → ℂ,
      ∃ y : Fin 437 → Fin 38 → ℂ, GaleDirect s coeff2 x y) :
    GridSpan 13 38 375 437 := by
  classical
  have hc : Fintype.card (Σ t : T, O t) = 375 := by decide +kernel
  have hd : Fintype.card (Σ t : T, D t) = 62 := by decide +kernel
  let eC : (Σ t : T, O t) ≃ Fin 375 :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hc)
  let eR : Fin 375 ⊕ (Σ t : T, D t) ≃ Fin 437 :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, hd, Fintype.card_fin])
  let eF (t : T) (u : I t) : Fin 375 ⊕ (Σ t : T, D t) :=
    u.elim (fun i => .inr ⟨t,i⟩) (fun i => .inl (eC ⟨t,i⟩))
  let eLabel (t : T) : I t ↪ Fin 437 :=
    ⟨eR ∘ eF t, by
      intro u v h
      have hh := eR.injective h
      cases u <;> cases v <;> simp_all [eF, eC.injective.eq_iff]⟩
  let ownerW (l : Σ t : T, D t) (j : Fin 375) : ℂ :=
    let t := eC.symm j
    if h : t.1=l.1 then coeff l.1 l.2 (.inr (h ▸ t.2)) else 0
  have hlocal (t : T) : ∃ x : Fin 437 → Fin 13 → ℂ,
      ∃ y : Fin 437 → Fin 38 → ℂ, GaleDirect (eLabel t) (coeff t) x y := by
    cases t with
    | inl b => obtain ⟨s,h⟩ := h8; exact change_marks coeff8 s (eLabel (.inl b)) h
    | inr b => obtain ⟨s,h⟩ := h2; exact change_marks coeff2 s (eLabel (.inr b)) h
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

#print axioms grid_13_38_375_of_two_gale_witnesses1353
end
end RectangularH3.Case3aD8Gale
