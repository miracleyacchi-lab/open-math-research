import FourMaskedGale1059
import FourBlockCrossTwo1059

namespace RectangularH3.Four.Multirow
open scoped BigOperators
open Nodal Gale

noncomputable section
variable {R : Type*}

/-- The seven native pairs and five independent foreign labels share the
    same physical masked row block. No foreign y-label enters the radial
    equations for this block. -/
theorem foreign_five_masked_witness1059 (own : R→Prop) [DecidablePred own]
    (native : Fin 7↪R) (s : Fin 5↪R)
    (hn : ∀ q, own (native q)) (hs : ∀ t, ¬own (s t)) :
    ∃ x : R→Fin 4→ℂ, ∃ y : R→Fin 3→ℂ,
      GaleDirect s gammaForeign1059 x (fun p j=>if own p then y p j else 0) := by
  classical
  let x0 := Function.extend s xForeign1059 0
  let x := Function.extend native xNative1059 x0
  let y := Function.extend native yNative1059 0
  have hxn (q : Fin 7) : x (native q)=xNative1059 q :=
    native.injective.extend_apply _ _ _
  have hyn (q : Fin 7) : y (native q)=yNative1059 q :=
    native.injective.extend_apply _ _ _
  have hsf (t : Fin 5) : s t ∉ Set.range native := by
    rintro ⟨q,hq⟩
    apply hs t
    rw [←hq]
    exact hn q
  have hxf (t : Fin 5) : x (s t)=xForeign1059 t := by
    unfold x x0
    rw [Function.extend_apply' _ _ _ (hsf t),s.injective.extend_apply]
  refine ⟨x,y,?_⟩
  intro F hF hΓ
  apply cross_five_two_rows1059 F ?_ ?_ hΓ
  · intro t q
    simpa [hn q,hxn q,hyn q] using (hF t).1 (native q)
  · intro t j
    simpa [hxf t] using (hF t).2.2 j

theorem foreign_two_masked_witness1059 (own : R→Prop) [DecidablePred own]
    (native : Fin 7↪R) (s : Fin 2↪R)
    (hn : ∀ q, own (native q)) (hs : ∀ t, ¬own (s t)) :
    ∃ x : R→Fin 4→ℂ, ∃ y : R→Fin 3→ℂ,
      GaleDirect s (fun (_ : Fin 1) (_ : Fin 2)=>1) x (fun p j=>if own p then y p j else 0) := by
  classical
  let xPair (t : Fin 2) := xForeign1059 (Fin.castLE (by decide : 2≤5) t)
  let x0 := Function.extend s xPair 0
  let x := Function.extend native xNative1059 x0
  let y := Function.extend native yNative1059 0
  have hxn (q : Fin 7) : x (native q)=xNative1059 q :=
    native.injective.extend_apply _ _ _
  have hyn (q : Fin 7) : y (native q)=yNative1059 q :=
    native.injective.extend_apply _ _ _
  have hsf (t : Fin 2) : s t ∉ Set.range native := by
    rintro ⟨q,hq⟩
    apply hs t
    rw [←hq]
    exact hn q
  have hxf (t : Fin 2) : x (s t)=xPair t := by
    unfold x x0
    rw [Function.extend_apply' _ _ _ (hsf t),s.injective.extend_apply]
  refine ⟨x,y,?_⟩
  intro F hF hΓ
  have H := cross_two_one_row1059 (F 0) (F 1)
    (fun q=> by simpa [hn q,hxn q,hyn q] using (hF 0).1 (native q))
    (fun j=> by simpa [hxf 0,xPair] using (hF 0).2.2 j)
    (fun j=> by simpa [hxf 1,xPair] using (hF 1).2.2 j)
    (fun j i=>by simpa [Fin.sum_univ_two] using hΓ 0 j i)
  intro t
  fin_cases t
  · exact H.1
  · exact H.2

end

#print axioms foreign_five_masked_witness1059
#print axioms foreign_two_masked_witness1059
end RectangularH3.Four.Multirow
