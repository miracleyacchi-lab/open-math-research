import A4ManyGrid
import Mathlib.Logic.Equiv.Set

namespace RectangularH3.OneSided.Many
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

theorem grid_of_blocks {b m : ℕ} (hpos : 0<m) {T P : Type*} [Fintype P] [DecidableEq P]
    [Nonempty T] (hb : Fintype.card P=b) (g : P → Fin m)
    (recv : Bucket m → T → P) (mark : Labels P m → Bucket m)
    (hm : ∀ k i, mark (.inl (recv k i)) = k)
    (color : P → Fin 2) (hc : Function.Surjective color)
    (s : Option P → ℂ) (hs : Function.Injective s)
    (lam : P → ℂ) (hl : Function.Injective lam)
    (hG : ∀ k, Contact.Generic (Blocks g (some ∘ recv k) s lam))
    (hWitness : ∃ v, HKills color s v) :
    GridSpan 4 b (b+m+2) (2*b+m) := by
  classical
  choose rep hrep using hc
  let i₀ : T := Classical.choice inferInstance
  let anchor : Bucket m → Labels P m := fun k => .inl (recv k i₀)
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
    simp only [Labels,Bucket,Fintype.card_fin,Fintype.card_sum,hb] at hp hj
    change b = 2 + Fintype.card U at hp
    change b + m = (2 + m) + Fintype.card V at hj
    omega
  let e := Fintype.equivOfCardEq hcard
  let jindex : Labels P m ≃ U ⊕ Bucket m :=
    jindex'.trans ((Equiv.sumComm _ _).trans (Equiv.sumCongr e (Equiv.refl _)))
  refine grid_of_frames hpos hb pindex jindex g recv mark ?_ hm color ?_ s hs lam hl hG hWitness
  · intro k
    change mark (jindex'.symm (.inl k)) = k
    rw [splitAnchor_head]
    exact hm k i₀
  · intro d
    change color ((splitAnchor rep hr).symm (.inl d)) = d
    rw [splitAnchor_head,hrep]

#print axioms grid_of_blocks
end
end RectangularH3.OneSided.Many
