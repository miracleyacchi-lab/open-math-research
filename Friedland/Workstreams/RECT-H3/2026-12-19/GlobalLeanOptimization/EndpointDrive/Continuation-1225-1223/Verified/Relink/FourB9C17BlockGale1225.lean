import FourB9C17SharedRaw1225
namespace RectangularH3.Four.Multirow
open Nodal Gale
noncomputable section
open scoped BigOperators

variable {U W J : Type*} [Fintype U] [Fintype W]

theorem gale_native_foreign_partition17 (s : U→RR17) (n : Fin 7↪RR17)
    (f : W↪U) (g : J→U→ℂ) (L : J→W→ℂ)
    (x : RR17→Fin 4→ℂ) (y : RR17→Fin 3→ℂ)
    (hN : ∀ i : Fin 7, GaleDirect (fun (_ : Fin 1)=>n i)
      (fun (_ : Fin 0) (_ : Fin 1)=>0) x y)
    (hF : GaleDirect (s ∘ f) L x y)
    (hc : ∀ p : U, (∃ i,n i=s p) ∨ ∃ w,f w=p)
    (hg : ∀ l w, g l (f w)=L l w) :
    GaleDirect s g x y := by
  intro V hV hsum
  have hn (p : U) (i : Fin 7) (hi : n i=s p) : V p=0 := by
    have ha : ∀ j : Fin 1, Ann x y (n i) (V p) := fun _=>by simpa only [hi] using hV p
    exact hN i (fun _=>V p) ha (by intro j;exact Fin.elim0 j) 0
  have hz (l : J) (j : Fin 3) (i : Fin 4) : ∑ w,L l w*V (f w) j i=0 := by
    refine Eq.trans ?_ (hsum l j i)
    apply Fintype.sum_of_injective f f.injective
    · intro p hp
      rcases hc p with ⟨q,hq⟩|⟨w,hw⟩
      · rw [hn p q hq]; simp
      · exact (hp ⟨w,hw⟩).elim
    · intro w
      rw [hg]
  have hzero := hF (fun w=>V (f w)) (fun w=>hV (f w)) hz
  intro p
  rcases hc p with ⟨q,hq⟩|⟨w,hw⟩
  · exact hn p q hq
  · rw [←hw]
    exact hzero w

theorem base_block_gale17 (t : Fin 3) (x : RR17→Fin 4→ℂ) (y : RR17→Fin 3→ℂ)
    (h : tests17 t x y) : GaleDirect base17 gammaBase17 x y := by
  induction t using Fin.lastCases with
  | last =>
    have ho := h.2
    change GaleDirect (base17 ∘ baseEight17) gammaEight1225 x y ∧ GaleDirect (extra17 ∘ extraFour17) (fun (_ : Fin 1) (_ : Fin 4)=>1) x y at ho
    have hf := ho.1
    apply gale_native_foreign_partition17 base17 (native17 2) baseEight17 _ _ x y h.1 hf ?_ gamma_eight17
    intro p
    by_cases hp : owner17 (base17 p)=2
    · exact .inl (base_native_cover17 2 p hp)
    · exact .inr (base_eight_cover17 p hp)
  | cast q =>
    have ho := h.2
    simp only [otherTests17, Fin.lastCases_castSucc] at ho
    change GaleDirect (base17 ∘ baseFive17 q) gammaForeign1059 x y ∧ GaleDirect (extra17 ∘ extraTwo17 q) (fun (_ : Fin 1) (_ : Fin 2)=>1) x y at ho
    have hf := ho.1
    apply gale_native_foreign_partition17 base17 (native17 q.castSucc) (baseFive17 q) _ _ x y h.1 hf ?_ (gamma_five17 q)
    intro p
    by_cases hp : owner17 (base17 p)=q.castSucc
    · exact .inl (base_native_cover17 q.castSucc p hp)
    · exact .inr (base_five_cover17 q p hp)

theorem extra_block_gale17 (t : Fin 3) (x : RR17→Fin 4→ℂ) (y : RR17→Fin 3→ℂ)
    (h : tests17 t x y) : GaleDirect extra17 (fun (_ : Fin 1) (_ : VV17)=>1) x y := by
  induction t using Fin.lastCases with
  | last =>
    have ho := h.2
    change GaleDirect (base17 ∘ baseEight17) gammaEight1225 x y ∧ GaleDirect (extra17 ∘ extraFour17) (fun (_ : Fin 1) (_ : Fin 4)=>1) x y at ho
    have hf := ho.2
    apply gale_native_foreign_partition17 extra17 (native17 2) extraFour17 _ _ x y h.1 hf ?_ (by intros; rfl)
    intro p
    by_cases hp : owner17 (extra17 p)=2
    · exact .inl (extra_native_cover17 2 p hp)
    · exact .inr (extra_four_cover17 p hp)
  | cast q =>
    have ho := h.2
    simp only [otherTests17, Fin.lastCases_castSucc] at ho
    change GaleDirect (base17 ∘ baseFive17 q) gammaForeign1059 x y ∧ GaleDirect (extra17 ∘ extraTwo17 q) (fun (_ : Fin 1) (_ : Fin 2)=>1) x y at ho
    have hf := ho.2
    apply gale_native_foreign_partition17 extra17 (native17 q.castSucc) (extraTwo17 q) _ _ x y h.1 hf ?_ (by intros; rfl)
    intro p
    by_cases hp : owner17 (extra17 p)=q.castSucc
    · exact .inl (extra_native_cover17 q.castSucc p hp)
    · exact .inr (extra_two_cover17 q p hp)

#print axioms gale_native_foreign_partition17
#print axioms base_block_gale17
#print axioms extra_block_gale17
end
end RectangularH3.Four.Multirow
