import PairLowSplit40

/-! Exact cardinals and marked transport for the lower double chamber.
The two cross columns can never be assigned independent low vectors. -/
namespace RectangularH3.Split26.Pair39
noncomputable section
open Matrix
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {I J K R A B C : Type}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable [Fintype I] [Fintype J] [Fintype K]
variable [Fintype R] [Fintype A] [Fintype B] [Fintype C]

theorem double_move {I' J' K' R' A' B' C' : Type}
    [DecidableEq I'] [DecidableEq J'] [DecidableEq K']
    [Fintype I'] [Fintype J'] [Fintype K'] [Fintype R']
    [Fintype A'] [Fintype B'] [Fintype C']
    {d' e' : C'} (h : Double I' J' K' R' A' B' C' d' e')
    (i : I ≃ I') (j : J ≃ J') (k : K ≃ K') (r : R ≃ R') (a : A ≃ A')
    (b : B ≃ B') (c : C ≃ C') {d e : C} (hu : d ≠ e) (hv : d' ≠ e') :
    Double I J K R A B C d e := by
  obtain ⟨p,v,hp⟩ := h
  obtain ⟨f,hd,he⟩ := directed_two c hu hv
  refine ⟨p ∘ parRelabel i j k r a b f,v ∘ k,
    reindex_surj (Equiv.prodCongr i (Equiv.prodCongr j k))
      (Equiv.sumCongr (colRelabel i j k r a b f) (.refl _)) _ _ hp ?_⟩
  rintro ⟨u,w,m⟩ ((⟨t,u'|w'|m'⟩|⟨t,u'⟩|⟨t,w'⟩|⟨t,m'⟩)|flag)
  all_goals try cases flag
  all_goals simp [doubleMat,matrix,x,y,z,parRelabel,colRelabel,hd,he]

theorem chamber40 (a p k t u d e : ℕ)
    (h₀ : NatRealized 1 p k 0 (t+1) 0 (d+1))
    (h₁ : NatRealized a p k t 0 u (e+1)) :
    Extra (Unit ⊕ Fin a) (Fin p) (Fin k) (Fin 0 ⊕ Fin t) (Fin 0 ⊕ Fin 0)
      (Fin 0 ⊕ (Fin 0 ⊕ Fin u)) (Fin (d+1) ⊕ Fin (e+1))
      (.inl 0) (.inr 0) := by
  have l : Realized (Fin p) (Fin k) Unit (Fin 0) (Fin 0) (Fin (d+1))
      (((Fin 0 ⊕ Fin 0) ⊕ Fin t) ⊕ Unit) := by
    apply by_card (realized_bc (realized_ab h₀)) <;> simp
  have r : Realized (Fin p) (Fin k) (Fin a) (Fin t) (Fin 0 ⊕ Fin u) (Fin (e+1))
      ((Fin 0 ⊕ Fin 0) ⊕ Fin 0) := by
    apply by_card (realized_bc (realized_ab h₁)) <;> simp
  exact extra_ab (low_join (0 : Fin (e+1)) (0 : Fin (d+1)) l r)

theorem double_ready (a p q k t u d e f g : ℕ)
    (h₀ : NatRealized 1 p k 0 (t+1) 0 (d+1))
    (h₁ : NatRealized a p k t 0 u (e+1))
    (h₂ : NatRealized 1 q k 0 (u+1) 0 (f+1))
    (h₃ : NatRealized a q k u 0 t (g+1))
    (hi : Fintype.card I = a+1) (hj : Fintype.card J = p+q) (hk : Fintype.card K = k)
    (hr : Fintype.card R = t+u) (ha : Fintype.card A = 0) (hb : Fintype.card B = 0)
    (hc : Fintype.card C = (d+1+(e+1)) + (f+1+(g+1))) {x y : C} (hxy : x ≠ y) :
    Double I J K R A B C x y := by
  have l := chamber40 a p k t u d e h₀ h₁
  have r := chamber40 a q k u t f g h₂ h₃
  refine double_move (two_chambers l r) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_)
    (ec ?_) (ec ?_) hxy (by simp)
  all_goals simp
  all_goals omega

#print axioms double_move
#print axioms chamber40
#print axioms double_ready
end
end RectangularH3.Split26.Pair39
