import FourBlockCrossFour1140
namespace RectangularH3.Four.Multirow
open scoped BigOperators
noncomputable section

def gammaEight1225 (l : Fin 2) (p : Fin 2 × Fin 4) : ℂ :=
  gammaForeign1059 l (Fin.castLE (by decide : 4≤5)
    (p.2 + if p.1=0 then 0 else 1))

theorem cross_eight_two_rows1225
    (F : Fin 2 × Fin 4→Fin 3→Fin 4→ℂ)
    (hr : ∀ p, radial1059 (F p))
    (he : ∀ p, F p 0 3+F p 1 3=0)
    (ha : ∀ p j, ∑ i,xForeign1059 (Fin.castLE (by decide : 4≤5) p.2) i * F p j i=0)
    (hs : ∀ l j i, ∑ p,gammaEight1225 l p*F p j i=0) :
    ∀ p,F p=0 := by
  let G (l : Fin 2) (t : Fin 4) (j : Fin 3) (i : Fin 4) : ℂ :=
    gammaEight1225 l (0,t)*F (0,t) j i+gammaEight1225 l (1,t)*F (1,t) j i
  have hGr (l : Fin 2) (t : Fin 4) : radial1059 (G l t) := by
    intro q
    have h0 := hr (0,t) q
    have h1 := hr (1,t) q
    simp only [Fin.sum_univ_three,Fin.sum_univ_four] at h0 h1 ⊢
    dsimp [G]
    linear_combination (gammaEight1225 l (0,t))*h0+(gammaEight1225 l (1,t))*h1
  have hGe (l : Fin 2) (t : Fin 4) : G l t 0 3+G l t 1 3=0 := by
    dsimp [G]
    linear_combination (gammaEight1225 l (0,t))*(he (0,t))+(gammaEight1225 l (1,t))*(he (1,t))
  have hGa (l : Fin 2) (t : Fin 4) (j : Fin 3) :
      ∑ i,xForeign1059 (Fin.castLE (by decide : 4≤5) t) i * G l t j i=0 := by
    have h0:=ha (0,t) j
    have h1:=ha (1,t) j
    simp only [Fin.sum_univ_four] at h0 h1 ⊢
    dsimp [G]
    linear_combination (gammaEight1225 l (0,t))*h0+(gammaEight1225 l (1,t))*h1
  have hGs (l : Fin 2) (j : Fin 3) (i : Fin 4) : ∑ t,G l t j i=0 := by
    have h:=hs l j i
    rw [Fintype.sum_prod_type,Fin.sum_univ_two] at h
    simpa only [G,Finset.sum_add_distrib] using h
  have hG (l : Fin 2) (t : Fin 4) : G l t=0 :=
    cross_four_one_row1140 (G l) (hGr l) (hGe l) (hGa l) (hGs l) t
  rintro ⟨o,t⟩
  funext j i
  have h0:=congrFun (congrFun (hG 0 t) j) i
  have h1:=congrFun (congrFun (hG 1 t) j) i
  change gammaEight1225 0 (0,t)*F (0,t) j i+gammaEight1225 0 (1,t)*F (1,t) j i=0 at h0
  change gammaEight1225 1 (0,t)*F (0,t) j i+gammaEight1225 1 (1,t)*F (1,t) j i=0 at h1
  fin_cases t
  · change (1:ℂ)*F (0,0) j i+(0:ℂ)*F (1,0) j i=0 at h0
    change (0:ℂ)*F (0,0) j i+(1:ℂ)*F (1,0) j i=0 at h1
    norm_num at h0 h1
    fin_cases o
    · change F (0,0) j i=0
      exact h0
    · change F (1,0) j i=0
      exact h1
  · change (0:ℂ)*F (0,1) j i+(1:ℂ)*F (1,1) j i=0 at h0
    change (1:ℂ)*F (0,1) j i+(1:ℂ)*F (1,1) j i=0 at h1
    norm_num at h0 h1
    fin_cases o
    · change F (0,1) j i=0
      linear_combination h1-h0
    · change F (1,1) j i=0
      exact h0
  · change (1:ℂ)*F (0,2) j i+(1:ℂ)*F (1,2) j i=0 at h0
    change (1:ℂ)*F (0,2) j i+(-1:ℂ)*F (1,2) j i=0 at h1
    norm_num at h0 h1
    fin_cases o
    · change F (0,2) j i=0
      linear_combination (1/2:ℂ)*(h0+h1)
    · change F (1,2) j i=0
      linear_combination (1/2:ℂ)*(h0-h1)
  · change (1:ℂ)*F (0,3) j i+(1:ℂ)*F (1,3) j i=0 at h0
    change (-1:ℂ)*F (0,3) j i+(0:ℂ)*F (1,3) j i=0 at h1
    norm_num at h0 h1
    fin_cases o
    · change F (0,3) j i=0
      exact h1
    · change F (1,3) j i=0
      linear_combination h0-h1

#print axioms cross_eight_two_rows1225
end
end RectangularH3.Four.Multirow
