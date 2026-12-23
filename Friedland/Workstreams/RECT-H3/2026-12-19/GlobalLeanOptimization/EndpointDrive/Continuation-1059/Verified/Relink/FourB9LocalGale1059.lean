import FourB9SharedRaw1059

namespace RectangularH3.Four.Multirow
open Nodal Gale

noncomputable section
theorem b9_one_block_gale1059 (t : Fin 3)
    (x : RR1059→Fin 4→ℂ) (y : RR1059→Fin 3→ℂ)
    (h : allLocalTests1059 t x y) :
    GaleDirect id gamma1059 x y := by
  intro F hF hΓ
  have hNative (p : RR1059) (hp : owner1059 p=t) : F p=0 := by
    obtain ⟨i,hi⟩ := native_cover1059 t p hp
    have ha : ∀ j : Fin 1, Ann x y (native1059 t i) (F p) := fun _ =>
      by simpa [hi] using hF p
    exact h.1 i (fun _ => F p) ha (by intro j; exact Fin.elim0 j) 0
  have hFive (q : Fin 3) (hq : q≠t) (u : Fin 5) : F (crossFive1059 q t u)=0 := by
    let s := crossFive1059 q t
    have hSum (l : Fin 2) (j : Fin 3) (i : Fin 4) :
        ∑ v : Fin 5, gammaForeign1059 l v * F (s v) j i=0 := by
      refine Eq.trans ?_ (hΓ (q,l) j i)
      apply Fintype.sum_of_injective s s.injective
      · intro p hp
        by_cases hq0 : p.1=q
        · by_cases ht : owner1059 p=t
          · rw [hNative p ht]
            simp
          · obtain ⟨v,hv⟩ := crossFive_cover1059 q t hq p hq0 ht
            exact (hp ⟨v,hv⟩).elim
        · rw [gamma_wrong_period1059 q l p hq0,zero_mul]
      · intro v
        rw [gamma_five_match1059 q t l v]
    exact h.2.1 q hq (fun v=>F (s v)) (fun v=>hF (s v)) hSum u
  have hTwo (r : Fin 2) (u : Fin 2) : F (crossTwo1059 t r u)=0 := by
    let s := crossTwo1059 t r
    have hSum (l : Fin 1) (j : Fin 3) (i : Fin 4) :
        ∑ v : Fin 2, (1:ℂ)*F (s v) j i=0 := by
      refine Eq.trans ?_ (hΓ (t,r) j i)
      apply Fintype.sum_of_injective s s.injective
      · intro p hp
        by_cases ht : owner1059 p=t
        · rw [hNative p ht]
          simp
        · have hz : gammaI1059 (t,r) p=0 := gamma_two_zero_off1059 t r p ht hp
          simp [gamma1059,hz]
      · intro v
        rw [gamma_two_match1059 t r v]
    exact h.2.2 r (fun v=>F (s v)) (fun v=>hF (s v)) hSum u
  intro p
  by_cases ht : owner1059 p=t
  · exact hNative p ht
  by_cases hq : p.1=t
  · obtain ⟨r,u,hu⟩ := crossTwo_cover1059 t p hq ht
    rw [←hu]
    exact hTwo r u
  · obtain ⟨u,hu⟩ := crossFive_cover1059 p.1 t hq p rfl ht
    rw [←hu]
    exact hFive p.1 hq u

#print axioms b9_one_block_gale1059
end
end RectangularH3.Four.Multirow
