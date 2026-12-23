import FourBlockCrossEight1225
import FourForeignWitness1059
namespace RectangularH3.Four.Multirow
open scoped BigOperators
open Nodal Gale
noncomputable section
variable {R S J : Type*} [Fintype S]

/-- An eighth literal native mark in the same width-three block. -/
theorem foreign_with_extra_masked_witness1225 (own : R→Prop) [DecidablePred own]
    (native : Fin 7↪R) (extra : R) (s : S↪R)
    (hn : ∀ q, own (native q)) (he : own extra)
    (hne : extra∉Set.range native) (hs : ∀ t, ¬own (s t))
    (xF : S→Fin 4→ℂ) (Γ : J→S→ℂ)
    (hzero : ∀ F : S→Fin 3→Fin 4→ℂ,
      (∀ t,radial1059 (F t)) →
      (∀ t,F t 0 3+F t 1 3=0) →
      (∀ t j,∑ i,xF t i * F t j i=0) →
      (∀ l j i,∑ t,Γ l t*F t j i=0) → ∀ t,F t=0) :
    ∃ x : R→Fin 4→ℂ, ∃ y : R→Fin 3→ℂ,
      GaleDirect s Γ x (fun p j=>if own p then y p j else 0) := by
  classical
  let x0 := Function.extend s xF 0
  let x := Function.update (Function.extend native xNative1059 x0) extra ![0,0,0,1]
  let y := Function.update (Function.extend native yNative1059 0) extra ![1,1,0]
  have hnne (q : Fin 7) : native q≠extra := fun h=>hne ⟨q,h⟩
  have hxn (q : Fin 7) : x (native q)=xNative1059 q := by
    unfold x
    rw [Function.update_of_ne (hnne q),native.injective.extend_apply]
  have hyn (q : Fin 7) : y (native q)=yNative1059 q := by
    unfold y
    rw [Function.update_of_ne (hnne q),native.injective.extend_apply]
  have hsf (t : S) : s t ∉ Set.range native := by
    rintro ⟨q,hq⟩
    apply hs t
    rw [←hq]
    exact hn q
  have hsne (t : S) : s t≠extra := fun h=>hs t (h.symm ▸ he)
  have hxf (t : S) : x (s t)=xF t := by
    unfold x x0
    rw [Function.update_of_ne (hsne t),Function.extend_apply' _ _ _ (hsf t),s.injective.extend_apply]
  have hxe : x extra=![0,0,0,1] := Function.update_self _ _ _
  have hye : y extra=![1,1,0] := Function.update_self _ _ _
  refine ⟨x,y,?_⟩
  intro F hF hΓ
  apply hzero F ?_ ?_ ?_ hΓ
  · intro t q
    simpa [hn q,hxn q,hyn q] using (hF t).1 (native q)
  · intro t
    have h := (hF t).1 extra
    simp only [if_pos he,hxe,hye,Fin.sum_univ_three,Fin.sum_univ_four] at h
    norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,
      Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at h
    exact h
  · intro t j
    simpa [hxf t] using (hF t).2.2 j

theorem foreign_eight_masked_witness1225 (own : R→Prop) [DecidablePred own]
    (native : Fin 7↪R) (extra : R) (s : Fin 2×Fin 4↪R)
    (hn : ∀ q, own (native q)) (he : own extra)
    (hne : extra∉Set.range native) (hs : ∀ t, ¬own (s t)) :
    ∃ x : R→Fin 4→ℂ, ∃ y : R→Fin 3→ℂ,
      GaleDirect s gammaEight1225 x (fun p j=>if own p then y p j else 0) :=
  foreign_with_extra_masked_witness1225 own native extra s hn he hne hs
    (fun p=>xForeign1059 (Fin.castLE (by decide : 4≤5) p.2)) gammaEight1225
    cross_eight_two_rows1225

theorem foreign_four_masked_witness1225 (own : R→Prop) [DecidablePred own]
    (native : Fin 7↪R) (extra : R) (s : Fin 4↪R)
    (hn : ∀ q, own (native q)) (he : own extra)
    (hne : extra∉Set.range native) (hs : ∀ t, ¬own (s t)) :
    ∃ x : R→Fin 4→ℂ, ∃ y : R→Fin 3→ℂ,
      GaleDirect s (fun (_ : Fin 1) (_ : Fin 4)=>1) x (fun p j=>if own p then y p j else 0) := by
  refine foreign_with_extra_masked_witness1225 own native extra s hn he hne hs
    (fun p=>xForeign1059 (Fin.castLE (by decide : 4≤5) p)) _ ?_
  intro F hr he ha hΓ
  exact cross_four_one_row1140 F hr he ha (fun j i=>by simpa only [one_mul] using hΓ 0 j i)

#print axioms foreign_with_extra_masked_witness1225
#print axioms foreign_eight_masked_witness1225
#print axioms foreign_four_masked_witness1225
end
end RectangularH3.Four.Multirow
