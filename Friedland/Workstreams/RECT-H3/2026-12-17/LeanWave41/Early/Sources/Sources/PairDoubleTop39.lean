import PairDoubleSpec39
import PairTop39

/-! Two defect units, still only one tied high pair and one shared low
vector. The second actual velocity is the negative of the reversed
two-owner collision: its high component vanishes independently. -/
namespace RectangularH3.Split26.Pair39
noncomputable section
open Matrix MvPolynomial
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {I J K L R S A B C U V : Type}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [Fintype R] [Fintype S] [Fintype A] [Fintype B] [Fintype C]
variable [Fintype U] [Fintype V]

theorem generic_double {σ : Type} (f : (Par I J K R A B C ⊕ K) ↪ σ)
    {d e : C} (h : Double I J K R A B C d e) :
    Contact.Generic (fun p : σ → ℂ =>
      Function.Surjective (doubleMat (p ∘ f ∘ Sum.inl) (p ∘ f ∘ Sum.inr) d e).mulVec) := by
  let xvar : σ → MvPolynomial σ ℂ := MvPolynomial.X
  let m := doubleMat (xvar ∘ f ∘ Sum.inl) (xvar ∘ f ∘ Sum.inr) d e
  have he (p : σ → ℂ) : m.map (eval p) =
      doubleMat (p ∘ f ∘ Sum.inl) (p ∘ f ∘ Sum.inr) d e := by
    ext row col
    rcases row with ⟨i,j,k⟩
    rcases col with (⟨r,u|v|w⟩|⟨a,u⟩|⟨b,v⟩|⟨c,w⟩)|b₀
    all_goals try cases b₀
    all_goals simp only [m, xvar, Matrix.map_apply, doubleMat,matrix,x,y,z,Function.comp_apply]
    all_goals first | (split <;> simp) | simp
  have hm : ∃ p : σ → ℂ, Function.Surjective (m.map (eval p)).mulVec := by
    obtain ⟨q,v,hq⟩ := h
    obtain ⟨p,hp⟩ := extend_parameter f (Sum.elim q v)
    refine ⟨p,?_⟩
    rw [he,← Function.comp_assoc, ← Function.comp_assoc, hp]
    exact hq
  simpa only [he] using Contact.generic_surjective m hm

variable (p : Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C → ℂ) (v : K → ℂ) (r s : S)

theorem low_back (hn : r ≠ s) (i : Row I J K) :
    (matrix (kick p v s) *ᵥ (-crossVelocity (kick p v s) (.inr s) (.inr r)))
      (rowSplit (.inl i)) =
    doubleMat (p ∘ injLeft) v (.inr r) (.inr s) i (.inr false) := by
  obtain ⟨i,j,k⟩ := i
  rw [mulVec_neg,Pi.neg_apply]
  change -((matrix (kick p v s) *ᵥ crossVelocity (kick p v s) (.inr s) (.inr r)) (i,j,.inl k)) = _
  rw [cross_formula]
  have hv : z (kick p v s) (.inl (.inr s)) (.inl k) = v k := by
    simp [z,kick]
  have hz : z (kick p v s) (.inl (.inr r)) (.inl k) = 0 := by
    simp [z,kick,hn]
  rw [hv,hz,zero_sub,mul_neg,neg_neg]
  rfl

theorem high_back
    (he : ∀ k : L, z p (.inl (.inr r)) (.inr k) = z p (.inl (.inr s)) (.inr k))
    (i : Row I J L) :
    (matrix (kick p v s) *ᵥ (-crossVelocity (kick p v s) (.inr s) (.inr r)))
      (rowSplit (.inr i)) = 0 := by
  obtain ⟨i,j,k⟩ := i
  rw [mulVec_neg,Pi.neg_apply]
  change -((matrix (kick p v s) *ᵥ crossVelocity (kick p v s) (.inr s) (.inr r)) (i,j,.inr k)) = 0
  rw [cross_formula]
  have h : z (kick p v s) (.inl (.inr r)) (.inr k) =
      z (kick p v s) (.inl (.inr s)) (.inr k) := he k
  rw [h,sub_self,mul_zero,neg_zero]

theorem paired_double_join (r s : S) (hn : r ≠ s)
    (hl : Double I J K R A B (C ⊕ S) (.inr r) (.inr s))
    (hr : Paired I J L S U V (C ⊕ R) r s) :
    Realized I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  let Ω := Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C
  let f : Ω → Ω := tieZ (.inl (.inr r)) (.inl (.inr s))
  let g : (Par I J K R A B (C ⊕ S) ⊕ K) ↪ (Ω ⊕ K) := .sumMap injLeft (.refl K)
  let h : Par I J L S U V (C ⊕ R) → (Ω ⊕ K) := Sum.inl ∘ f ∘ injRight
  have he : f ∘ (injLeft : Par I J K R A B (C ⊕ S) ↪ Ω) = injLeft := by
    funext t
    rcases t with t | t | ⟨r'|a|b,k⟩ <;> simp [f,tieZ,injLeft,leftZ]
  have D : ∃ p : Ω → ℂ,
      At (p ∘ f ∘ (injRight : Par I J L S U V (C ⊕ R) ↪ Ω)) := by
    obtain ⟨p,hp,hq⟩ := hr
    refine pull_tied _ _ _ p hp (exactZ hq) ?_
    funext t
    rcases t with t | t | ⟨r'|a|b,k⟩
    · rfl
    · rfl
    · change f (.inr (.inr (.inl (.inr r'),.inr k))) = _
      by_cases ht : r'=r <;> simp [f,tieZ,ht] <;> rfl
    · simp [f,tieZ,injRight,rightZ]; rfl
    · simp [f,tieZ,injRight,rightZ]; rfl
  have D' : ∃ p : (Ω ⊕ K) → ℂ, At (p ∘ h) := by
    obtain ⟨p,hp⟩ := D
    exact ⟨Sum.elim p (fun _ => 0),hp⟩
  obtain ⟨p,hp,hq⟩ := ((generic_double g hl).and (generic_pull h D')).nonempty
  let w : Ω → ℂ := (p ∘ Sum.inl) ∘ f
  let v : K → ℂ := p ∘ Sum.inr
  have lgood : Function.Surjective (doubleMat (w ∘ injLeft) v (.inr r) (.inr s)).mulVec := by
    unfold w
    rw [Function.comp_assoc,he]
    exact hp
  have hgood : At (w ∘ injRight) := hq
  refine ⟨kick w v s,supplied rowSplit _ _ _ lgood hgood ?_ ?_⟩
  · rintro (t|b)
    · refine ⟨pick (colSplit (.inl t)) 1,?_,?_⟩
      · intro i
        rw [at_unit]
        exact kick_left w v s i t
      · intro i
        rw [at_unit,kick_high]
        exact right_left w i t
    · cases b
      · refine ⟨-crossVelocity (kick w v s) (.inr s) (.inr r),low_back w v r s hn,?_⟩
        exact high_back w v r s (fun k =>
          tiedZ (p ∘ Sum.inl) (.inl (.inr r)) (.inl (.inr s)) (.inr k))
      refine ⟨crossVelocity (kick w v s) (.inr r) (.inr s),?_,?_⟩
      · rintro ⟨i,j,k⟩
        exact kick_low_cross w v r s hn (i,j,k)
      exact kick_high_cross w v r s (fun k =>
        tiedZ (p ∘ Sum.inl) (.inl (.inr r)) (.inl (.inr s)) (.inr k))
  · intro t
    refine ⟨pick (colSplit (.inr t)) 1,?_⟩
    intro i
    rw [at_unit,kick_high]
    exact right_right w i t

#print axioms generic_double
#print axioms low_back
#print axioms high_back
#print axioms paired_double_join
end
end RectangularH3.Split26.Pair39
