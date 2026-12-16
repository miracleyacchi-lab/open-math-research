import ComboFrameGrid
import Mathlib.Logic.Equiv.Set

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section

private abbrev Co {A B : Type*} (f : A → B) := {b // b ∉ Set.range f}
private noncomputable def splitAnchor {A B : Type*} (f : A → B)
    (hf : Function.Injective f) : B ≃ A ⊕ Co f := by
  classical
  exact ((Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range f))).symm

private theorem splitAnchor_head {A B : Type*} (f : A → B)
    (hf : Function.Injective f) (a : A) : (splitAnchor f hf).symm (.inl a)=f a := by
  classical
  simp [splitAnchor]


theorem four_first_gap_of_combo_marks {b : ℕ} {D : Type} [Fintype D]
    (we : D ≃ Fin 3) (m : Option (Fin b) → D → ℂ)
    (anchor : D → Option (Fin b)) (hA : Function.Injective anchor)
    (hm : ∀ k d, m (anchor k) d = if we d=we k then 1 else 0)
    (color : Fin b → Fin 2) (hc : Function.Surjective color)
    (s : Option (Fin b) → ℂ) (hs : Function.Injective s)
    (lam : Fin b → ℂ) (hl : Function.Injective lam)
    (hG : Contact.Generic (ComboKills m s lam))
    (hWitness : ∃ v, HKills color s v) :
    GridSpan 4 b (b+3) (2*b+1) := by
  classical
  choose rep hrep using hc
  have hr : Function.Injective rep := fun a b h => by simpa only [hrep] using congrArg color h
  let pindex := splitAnchor rep hr
  let jindex' := splitAnchor anchor hA
  let U := Co rep
  let V := Co anchor
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype V := Fintype.ofFinite V
  have hD : Fintype.card D=3 := by simpa using Fintype.card_congr we
  have hcard : Fintype.card V = Fintype.card U := by
    have hp := Fintype.card_congr pindex
    have hj := Fintype.card_congr jindex'
    simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_option,hD] at hp hj
    change b = 2 + Fintype.card U at hp
    change b + 1 = 3 + Fintype.card V at hj
    omega
  let e := Fintype.equivOfCardEq hcard
  let jindex : Option (Fin b) ≃ U ⊕ Fin 3 :=
    jindex'.trans ((Equiv.sumComm _ _).trans (Equiv.sumCongr e we))
  refine four_first_gap_of_combo_frames pindex jindex we m ?_ color ?_ s hs lam hl hG hWitness
  · intro k d
    have hq : jindex.symm (.inr (we k)) = anchor k := by
      dsimp [jindex]
      simp
      exact splitAnchor_head anchor hA k
    rw [hq,hm]
  · intro d
    change color ((splitAnchor rep hr).symm (.inl d)) = d
    rw [splitAnchor_head,hrep]

#print axioms four_first_gap_of_combo_marks
end
end RectangularH3.OneSided
