import PairNumbers39

/-! A nested two-owner route. Both marked third arms stay in the first
B-chamber. Its genuine linked extra column projects to zero on the other
chamber. There is no identification of parameters with the second chamber. -/
namespace RectangularH3.Split26.Pair39
noncomputable section
open Matrix
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {I J K L R S A B C U V : Type}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [Fintype R] [Fintype S] [Fintype A] [Fintype B] [Fintype C]
variable [Fintype U] [Fintype V]

theorem extra_ab {d e : C} (h : Extra I J K R A B C d e) :
    Extra J I K R B A C e d := by
  obtain ⟨p,v,hp⟩ := h
  refine ⟨p ∘ parAB,v,reindex_surj rowAB (Equiv.sumCongr colAB (.refl _)) _ _ hp ?_⟩
  rintro ⟨j,i,k⟩ ((⟨r,u|w|t⟩|⟨b,u⟩|⟨a,w⟩|⟨c,t⟩)|v') <;>
    simp [rowAB,colAB,parAB,matrix,x,y,z,mul_comm,extraMat]

def eBC : Par I K J R A C B ↪ Par I J K R A B C where
  toFun := parBC
  inj' := by
    have hinv : ∀ t : Par I K J R A C B, parBC (parBC t) = t := by
      rintro (⟨r|c|b,i⟩|t|t) <;> rfl
    exact Function.LeftInverse.injective (g:=parBC) hinv

theorem side_of_extra (p : Par I J K R A B C → ℂ) (v : J → ℂ) (d e : B)
    (h : Function.Surjective (extraMat (p ∘ eBC) v d e).mulVec) :
    Function.Surjective (sideMat p v d e).mulVec := by
  refine reindex_surj rowBC (Equiv.sumCongr colBC (.refl _)) _ _ h ?_
  rintro ⟨i,j,k⟩ ((⟨r,u|w|t⟩|⟨a,u⟩|⟨b,w⟩|⟨c,t⟩)|v') <;>
    simp [rowBC,colBC,eBC,parBC,matrix,x,y,z,mul_comm,extraMat,sideMat]

theorem nest_extra {d e : B}
    (hl : Extra I K J R A (C ⊕ S) B d e)
    (hr : Realized I L J S U (C ⊕ R) V) :
    Extra I (K ⊕ L) J (R ⊕ S) (A ⊕ U) C (B ⊕ V) (.inl d) (.inl e) := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  let Ω := Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C
  let f : (Par I K J R A (C ⊕ S) B ⊕ J) ↪ (Ω ⊕ J) :=
    .sumMap (eBC.trans injLeft) (.refl J)
  let g : Par I J L S U V (C ⊕ R) ↪ (Ω ⊕ J) := injRight.trans .inl
  obtain ⟨p,hp,hq⟩ := ((generic_extra f hl).and (Split26.generic g (realized_bc hr))).nonempty
  let w : Ω → ℂ := p ∘ Sum.inl
  let v : J → ℂ := p ∘ Sum.inr
  have h := side_of_extra (w ∘ injLeft) v d e hp
  refine side_bc (zeroInactive w) v (.inl d) (.inl e) ?_
  refine supplied rowSplit _ _ _ h hq ?_ ?_
  · rintro (t|⟨⟩)
    · refine ⟨pick (.inl (colSplit (.inl t))) 1,?_,?_⟩
      · intro i
        rw [at_unit]
        exact left_left w i t
      · intro i
        rw [at_unit]
        exact right_left w i t
    · refine ⟨pick (.inr ()) 1,?_,?_⟩
      · rintro ⟨i,j,k⟩
        rw [at_unit]
        rfl
      · rintro ⟨i,j,l⟩
        rw [at_unit]
        change x w (.inr (.inl (.inl d))) i * 0 * v j = 0
        rw [mul_zero,zero_mul]
  · intro t
    refine ⟨pick (.inl (colSplit (.inr t))) 1,?_⟩
    intro i
    rw [at_unit]
    exact right_right w i t

theorem nested_ready (a p b k v u w n m : ℕ)
    (h₀ : NatRealized 1 p k 0 (v+1) 0 (w+1))
    (h₁ : NatRealized a p k v 0 u (n+1))
    (h₂ : NatRealized (a+1) b k u 0 v m)
    (hi : Fintype.card I = a+1) (hj : Fintype.card J = p+b) (hk : Fintype.card K = k)
    (hr : Fintype.card R = v+u) (ha : Fintype.card A = 0) (hb : Fintype.card B = 0)
    (hc : Fintype.card C = w+1+(n+1)+m) {x y : C} (hxy : x ≠ y) :
    Extra I J K R A B C x y := by
  have h : Realized (Fin p) (Fin k) Unit (Fin 0) (Fin 0) (Fin (w+1))
      ((Fin 0 ⊕ Fin v) ⊕ Unit) := by
    apply by_card (realized_bc (realized_ab h₀)) <;> simp
  have g : Realized (Fin p) (Fin k) (Fin a) (Fin v) (Fin u) (Fin (n+1))
      (Fin 0 ⊕ Fin 0) := by
    apply by_card (realized_bc (realized_ab h₁)) <;> simp
  have z := extra_ab (low_join (0 : Fin (n+1)) (0 : Fin (w+1)) h g)
  have q : Realized (Unit ⊕ Fin a) (Fin b) (Fin k) (Fin u) (Fin 0)
      (Fin 0 ⊕ (Fin 0 ⊕ Fin v)) (Fin m) := by
    apply by_card h₂ <;> simp
    all_goals omega
  refine extra_move (nest_extra z q) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_) (ec ?_)
    (ec ?_) hxy (by simp)
  all_goals simp
  all_goals omega

#print axioms extra_ab
#print axioms nest_extra
#print axioms nested_ready
end
end RectangularH3.Split26.Pair39
