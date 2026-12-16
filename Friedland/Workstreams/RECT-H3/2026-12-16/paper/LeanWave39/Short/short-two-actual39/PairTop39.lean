import PairMarked39
import PairGlue39

/-! A single genuine tangent correction couples the two chambers. No
rank extrapolation or independent assignment of two uses of a label. -/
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

theorem generic_extra {σ : Type} (f : (Par I J K R A B C ⊕ K) ↪ σ)
    {d e : C} (h : Extra I J K R A B C d e) :
    Contact.Generic (fun p : σ → ℂ =>
      Function.Surjective (extraMat (p ∘ f ∘ Sum.inl) (p ∘ f ∘ Sum.inr) d e).mulVec) := by
  let xvar : σ → MvPolynomial σ ℂ := MvPolynomial.X
  let m := extraMat (xvar ∘ f ∘ Sum.inl) (xvar ∘ f ∘ Sum.inr) d e
  have he (p : σ → ℂ) : m.map (eval p) =
      extraMat (p ∘ f ∘ Sum.inl) (p ∘ f ∘ Sum.inr) d e := by
    ext row col
    rcases row with ⟨i,j,k⟩
    rcases col with (⟨r,u|v|w⟩|⟨a,u⟩|⟨b,v⟩|⟨c,w⟩)|t
    all_goals simp only [m, xvar, Matrix.map_apply, extraMat,matrix,x,y,z,Function.comp_apply]
    all_goals first | (split <;> simp) | simp
  have hm : ∃ p : σ → ℂ, Function.Surjective (m.map (eval p)).mulVec := by
    obtain ⟨q,v,hq⟩ := h
    obtain ⟨p,hp⟩ := extend_parameter f (Sum.elim q v)
    refine ⟨p,?_⟩
    rw [he,← Function.comp_assoc, ← Function.comp_assoc, hp]
    exact hq
  simpa only [he] using Contact.generic_surjective m hm

variable (p : Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C → ℂ) (v : K → ℂ) (r s : S)

def kick (p : Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C → ℂ)
    (v : K → ℂ) (s : S) :
    Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C → ℂ
  | .inr (.inr (.inl (.inr t),.inl k)) => if t=s then v k else 0
  | a => zeroInactive p a

omit  [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R] [Fintype S] [Fintype A] [Fintype B] [Fintype C] [Fintype U] [Fintype V] in
theorem kick_left (i : Row I J K) (t : Col I J K R A B (C ⊕ S)) :
    matrix (kick p v s) (rowSplit (.inl i)) (colSplit (.inl t)) =
      matrix (p ∘ injLeft) i t := by
  rw [← left_left p]
  obtain ⟨i,j,k⟩ := i
  rcases t with ⟨u,i'|j'|k'⟩|⟨a,i'⟩|⟨b,j'⟩|⟨c|q,k'⟩ <;> rfl

omit  [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R] [Fintype S] [Fintype A] [Fintype B] [Fintype C] [Fintype U] [Fintype V] in
theorem kick_high (i : Row I J L) (t : Col I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C) :
    matrix (kick p v s) (rowSplit (.inr i)) t =
      matrix (zeroInactive p) (rowSplit (.inr i)) t := by
  obtain ⟨i,j,k⟩ := i
  rcases t with ⟨u|u,i'|j'|k'⟩|⟨a,i'⟩|⟨b,j'⟩|⟨c,k'⟩ <;> rfl

theorem kick_low_cross (hn : r ≠ s) (i : Row I J K) :
    (matrix (kick p v s) *ᵥ crossVelocity (kick p v s) (.inr r) (.inr s))
      (rowSplit (.inl i)) =
    extraMat (p ∘ injLeft) v (.inr r) (.inr s) i (.inr ()) := by
  obtain ⟨i,j,k⟩ := i
  change (matrix (kick p v s) *ᵥ crossVelocity (kick p v s) (.inr r) (.inr s)) (i,j,.inl k) = _
  rw [cross_formula]
  have hv : z (kick p v s) (.inl (.inr s)) (.inl k) = v k := by
    simp [z,kick]
  have hz : z (kick p v s) (.inl (.inr r)) (.inl k) = 0 := by
    simp [z,kick,hn]
  rw [hv,hz,sub_zero]
  rfl

theorem kick_high_cross
    (he : ∀ k : L, z p (.inl (.inr r)) (.inr k) = z p (.inl (.inr s)) (.inr k))
    (i : Row I J L) :
    (matrix (kick p v s) *ᵥ crossVelocity (kick p v s) (.inr r) (.inr s))
      (rowSplit (.inr i)) = 0 := by
  obtain ⟨i,j,k⟩ := i
  change (matrix (kick p v s) *ᵥ crossVelocity (kick p v s) (.inr r) (.inr s)) (i,j,.inr k) = _
  rw [cross_formula]
  have h : z (kick p v s) (.inl (.inr r)) (.inr k) =
      z (kick p v s) (.inl (.inr s)) (.inr k) := he k
  rw [h,sub_self,mul_zero]

theorem paired_join (r s : S) (hn : r ≠ s)
    (hl : Extra I J K R A B (C ⊕ S) (.inr r) (.inr s))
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
  obtain ⟨p,hp,hq⟩ := ((generic_extra g hl).and (generic_pull h D')).nonempty
  let w : Ω → ℂ := (p ∘ Sum.inl) ∘ f
  let v : K → ℂ := p ∘ Sum.inr
  have lgood : Function.Surjective (extraMat (w ∘ injLeft) v (.inr r) (.inr s)).mulVec := by
    unfold w
    rw [Function.comp_assoc,he]
    exact hp
  have hgood : At (w ∘ injRight) := hq
  refine ⟨kick w v s,supplied rowSplit _ _ _ lgood hgood ?_ ?_⟩
  · rintro (t|⟨⟩)
    · refine ⟨pick (colSplit (.inl t)) 1,?_,?_⟩
      · intro i
        rw [at_unit]
        exact kick_left w v s i t
      · intro i
        rw [at_unit,kick_high]
        exact right_left w i t
    · refine ⟨crossVelocity (kick w v s) (.inr r) (.inr s),kick_low_cross w v r s hn,?_⟩
      exact kick_high_cross w v r s (fun k =>
        tiedZ (p ∘ Sum.inl) (.inl (.inr r)) (.inl (.inr s)) (.inr k))
  · intro t
    refine ⟨pick (colSplit (.inr t)) 1,?_⟩
    intro i
    rw [at_unit,kick_high]
    exact right_right w i t

#print axioms generic_extra
#print axioms kick_low_cross
#print axioms kick_high_cross
#print axioms paired_join
end
end RectangularH3.Split26.Pair39
