import RawFrameGrid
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

theorem four_first_gap_of_raw_marks {b : ℕ} {T : Type*}
    [Nonempty T]
    (recv : Fin 3 → T → Option (Fin b)) (mark : Option (Fin b) → Fin 3)
    (hm : ∀ k i, mark (recv k i) = k)
    (color : Fin b → Fin 2) (hc : Function.Surjective color)
    (s : Option (Fin b) → ℂ) (hs : Function.Injective s)
    (lam : Fin b → ℂ) (hl : Function.Injective lam)
    (hG : ∀ k, Contact.Generic (MarkBlock (recv k) s lam))
    (hWitness : ∃ v, HKills color s v) :
    GridSpan 4 b (b+3) (2*b+1) := by
  classical
  choose rep hrep using hc
  let i₀ : T := Classical.choice inferInstance
  let anchor : Fin 3 → Option (Fin b) := fun k => recv k i₀
  have hr : Function.Injective rep := fun a b h => by simpa only [hrep] using congrArg color h
  have hA : Function.Injective anchor := by
    intro k l h
    simpa [anchor,hm k i₀,hm l i₀] using congrArg mark h
  let pindex := splitAnchor rep hr
  let jindex' := splitAnchor anchor hA
  let U := Co rep
  let V := Co anchor
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : Fintype.card V = Fintype.card U := by
    have hp := Fintype.card_congr pindex
    have hj := Fintype.card_congr jindex'
    simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_option] at hp hj
    change b = 2 + Fintype.card U at hp
    change b + 1 = 3 + Fintype.card V at hj
    omega
  let e := Fintype.equivOfCardEq hcard
  let jindex : Option (Fin b) ≃ U ⊕ Fin 3 :=
    jindex'.trans ((Equiv.sumComm _ _).trans (Equiv.sumCongr e (Equiv.refl _)))
  refine four_first_gap_of_raw_frames pindex jindex recv mark ?_ hm color ?_ s hs lam hl hG hWitness
  · intro k
    change mark (jindex'.symm (.inl k)) = k
    rw [splitAnchor_head]
    exact hm k i₀
  · intro d
    change color ((splitAnchor rep hr).symm (.inl d)) = d
    rw [splitAnchor_head,hrep]

#print axioms four_first_gap_of_raw_marks
end
end RectangularH3.OneSided
