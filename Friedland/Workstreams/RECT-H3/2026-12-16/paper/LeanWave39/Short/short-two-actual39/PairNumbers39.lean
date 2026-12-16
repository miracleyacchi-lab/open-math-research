import Mathlib.Data.Fintype.Sum
import PairLow39
import PairTop39
import SplitGridBridge26

/-! Size transport. The free axes and labels are relabelled by actual
bijections. In particular two different requested labels remain different. -/
namespace RectangularH3.Split26.Pair39
noncomputable section
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {I J K L R S A B C U V : Type}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [Fintype R] [Fintype S] [Fintype A] [Fintype B] [Fintype C]
variable [Fintype U] [Fintype V]

def ec {M N : Type} [Fintype M] [Fintype N] (e : Fintype.card M = Fintype.card N) : M ≃ N :=
  (Fintype.equivFinOfCardEq e).trans (Fintype.equivFin N).symm

theorem directed_two {M N : Type} (e : M ≃ N) {a b : M} {u v : N}
    (h : a ≠ b) (g : u ≠ v) : ∃ f : M ≃ N, f a = u ∧ f b = v := by
  let d := direct e a u
  have hd : d a = u := direct_at _ _ _
  have ne : d a ≠ d b := fun q => h (d.injective q)
  refine ⟨direct d b v,?_,direct_at _ _ _⟩
  change Equiv.swap (d b) v (d a) = u
  rw [Equiv.swap_apply_of_ne_of_ne ne (by rw [hd];exact g),hd]

theorem extra_move {I' J' K' R' A' B' C' : Type}
    [DecidableEq I'] [DecidableEq J'] [DecidableEq K']
    [Fintype I'] [Fintype J'] [Fintype K'] [Fintype R']
    [Fintype A'] [Fintype B'] [Fintype C']
    {d' e' : C'} (h : Extra I' J' K' R' A' B' C' d' e')
    (i : I ≃ I') (j : J ≃ J') (k : K ≃ K') (r : R ≃ R') (a : A ≃ A')
    (b : B ≃ B') (c : C ≃ C') {d e : C} (hu : d ≠ e) (hv : d' ≠ e') :
    Extra I J K R A B C d e := by
  obtain ⟨p,v,hp⟩ := h
  obtain ⟨f,hd,he⟩ := directed_two c hu hv
  refine ⟨p ∘ parRelabel i j k r a b f,v ∘ k,
    reindex_surj (Equiv.prodCongr i (Equiv.prodCongr j k))
      (Equiv.sumCongr (colRelabel i j k r a b f) (.refl _)) _ _ hp ?_⟩
  rintro ⟨u,w,m⟩ ((⟨t,u'|w'|m'⟩|⟨t,u'⟩|⟨t,w'⟩|⟨t,m'⟩)|t) <;>
    simp [extraMat,matrix,x,y,z,parRelabel,colRelabel,hd,he]

theorem pairedC {C' : Type} [Fintype C'] {r s : R}
    (h : Paired I J K R A B C' r s) (e : C ≃ C') :
    Paired I J K R A B C r s := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨p ∘ parRelabel (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) e,
    reindex_surj (.refl _) (colRelabel (.refl _) (.refl _) (.refl _)
      (.refl _) (.refl _) (.refl _) e) _ _ hp ?_, he⟩
  rintro ⟨u,w,m⟩ (⟨t,u'|w'|m'⟩|⟨t,u'⟩|⟨t,w'⟩|⟨t,m'⟩) <;>
    simp [matrix,x,y,z,parRelabel,colRelabel]

theorem low_ready (a b k u d e : ℕ)
    (h₀ : NatRealized a 1 k 0 0 (u+1) (d+1))
    (h₁ : NatRealized a b k u 0 0 (e+1))
    (hi : Fintype.card I = a) (hj : Fintype.card J = b+1) (hk : Fintype.card K = k)
    (hr : Fintype.card R = u) (ha : Fintype.card A = 0) (hb : Fintype.card B = 0)
    (hc : Fintype.card C = d+1+(e+1)) {x y : C} (hxy : x ≠ y) : Extra I J K R A B C x y := by
  have l : Realized (Fin a) (Fin k) Unit (Fin 0) (Fin 0) (Fin (d+1))
      ((Fin 0 ⊕ Fin u) ⊕ Unit) := by
    apply by_card (realized_bc h₀) <;> simp
  have q : Realized (Fin a) (Fin k) (Fin b) (Fin u) (Fin 0) (Fin (e+1))
      (Fin 0 ⊕ Fin 0) := by
    apply by_card (realized_bc h₁) <;> simp
  have h := low_join (0 : Fin (e+1)) (0 : Fin (d+1)) l q
  refine extra_move h (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) hxy
    (by simp)
  all_goals simp
  all_goals omega

theorem mark_ready (a p k m x g f z t w : ℕ)
    (h₀ : NatRealized 1 p k 0 x (g+1) 0)
    (h₁ : NatRealized a p k (x+1) 0 f (z+t))
    (h₂ : NatRealized (a+1) p m t 0 w (z+(x+1)))
    (hi : Fintype.card I = a+1) (hj : Fintype.card J = p)
    (hk : Fintype.card K = k+m) (hr : Fintype.card R = x+1+t)
    (ha : Fintype.card A = 0) (hb : Fintype.card B = g+1+f+w) (hc : Fintype.card C = z)
    (r : R) (b : B) : Marked I J K R A B C r b := by
  let e : Fin x ↪ Fin 0 ⊕ (Unit ⊕ Fin x) := Function.Embedding.inr.trans .inr
  have ne : ∀ i, e i ≠ .inr (.inl ()) := by intro i; simp [e]
  have l : Realized (Fin p) (Fin k) Unit (Fin 0) (Unit ⊕ Fin g) (Fin 0) (Fin x) := by
    apply by_card (realized_bc (realized_ab h₀)) <;> simp
    all_goals omega
  have q : Realized (Fin p) (Fin k) (Fin a) (Unit ⊕ Fin x) (Fin f)
      (Fin (z+t)) (Fin 0 ⊕ Fin 0) := by
    apply by_card (realized_bc (realized_ab h₁)) <;> simp
    all_goals omega
  have h := marked_first_axis (.inl ()) (.inl ()) e ne l q
  have u : Marked (Fin (a+1)) (Fin p) (Fin k) (Fin (x+1)) (Fin 0)
      (Fin (g+1+f)) (Fin z ⊕ Fin t) (0 : Fin (x+1)) ⟨0,by omega⟩ := by
    refine mark_move h (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) _ _
    all_goals simp <;> omega
  have v : Realized (Fin (a+1)) (Fin p) (Fin m) (Fin t) (Fin 0) (Fin w)
      (Fin z ⊕ Fin (x+1)) := by
    apply by_card h₂ <;> simp
  have W := marked_third_axis _ _ u v
  refine mark_move W (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) r b
  all_goals simp
  all_goals omega

#print axioms low_ready
#print axioms mark_ready
end
end RectangularH3.Split26.Pair39
