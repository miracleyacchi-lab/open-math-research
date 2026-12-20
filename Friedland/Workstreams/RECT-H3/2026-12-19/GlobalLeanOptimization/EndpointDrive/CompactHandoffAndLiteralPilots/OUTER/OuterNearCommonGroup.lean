import OuterNearClearPhysical
import OuterNearCollisionMinor
import ContactOpen

namespace RectangularH3.PaperOuter44.Receiver
open Matrix MvPolynomial RectangularH3.Contact
noncomputable section
variable {J W K G σ : Type} [Fintype J] [DecidableEq J]
  [Fintype W] [DecidableEq W] [Fintype G]

/-- Real divided-difference block in one group, with the exact common
middle projection columns Y. The selected labels are the actual source
labels, not reranked abstract classes. -/
def nearGroupBlock {I : Type}
    (e : I → J) (q : CollisionIndex I W → K)
    (s v : J → ℂ) (w : W → J → ℂ) (Y : K → J → ℂ) :
    Matrix (CollisionIndex I W) (CollisionIndex I W) ℂ :=
  fun r c => match r with
  | .inl i => Y (q c) (e i)
  | .inr (u,i) =>
      ∑ j, w u j*((v j-v (e i))/(s j-s (e i)))*Y (q c) j

def nearGroupClear {I : Type}
    (e : I → J) (q : CollisionIndex I W → K)
    (s v : J → MvPolynomial σ ℂ) (w : W → J → MvPolynomial σ ℂ)
    (Y : K → J → MvPolynomial σ ℂ) :
    Matrix (CollisionIndex I W) (CollisionIndex I W) (MvPolynomial σ ℂ) :=
  fun r c => match r with
  | .inl i => Y (q c) (e i)
  | .inr (u,i) => nearClearPart s v (w u) (Y (q c)) (e i)

theorem near_group_det_clear {I : Type} [Fintype I] [DecidableEq I]
    (e : I → J) (q : CollisionIndex I W → K)
    (s v : J → MvPolynomial σ ℂ) (w : W → J → MvPolynomial σ ℂ)
    (Y : K → J → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hx : Function.Injective (eval x ∘ s)) :
    eval x (nearGroupClear e q s v w Y).det ≠ 0 ↔
      (nearGroupBlock e q (eval x ∘ s) (eval x ∘ v)
        (fun u => eval x ∘ w u) (fun k => eval x ∘ Y k)).det ≠ 0 := by
  classical
  let scale : CollisionIndex I W → ℂ :=
    Sum.elim (fun _ => 1) (fun p => nearDen (eval x ∘ s) (e p.2))
  let A := nearGroupBlock e q (eval x ∘ s) (eval x ∘ v)
    (fun u => eval x ∘ w u) (fun k => eval x ∘ Y k)
  have hMat : (nearGroupClear e q s v w Y).map (eval x) = diagonal scale * A := by
    apply Matrix.ext
    intro r c
    rw [Matrix.diagonal_mul]
    rcases r with i | ⟨u,i⟩
    · simp [nearGroupClear,scale,A,nearGroupBlock]
    · exact (near_eval_clear_part s v (w u) (Y (q c)) x (e i)).trans
        (near_clear_part_eq _ _ _ _ hx _)
  have hscale : (diagonal scale).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    rintro (i|⟨u,i⟩) _
    · exact one_ne_zero
    · exact near_den_ne _ hx _
  rw [RingHom.map_det,RingHom.mapMatrix_apply,hMat,Matrix.det_mul]
  exact ⟨right_ne_zero_of_mul,mul_ne_zero hscale⟩

/-- A single pole-free witness gives the pole-free principal open for
all ordered pairs of physical source labels. -/
omit [Fintype W] [DecidableEq W] [Fintype G] in
theorem near_generic_source_slopes
    (s : J → MvPolynomial σ ℂ)
    (h : ∃ x : σ → ℂ, Function.Injective (eval x ∘ s)) :
    Generic (fun x : σ → ℂ => Function.Injective (eval x ∘ s)) := by
  obtain ⟨x₀,h₀⟩ := h
  let F : J × J → MvPolynomial σ ℂ := fun p =>
    if p.1=p.2 then 1 else s p.1-s p.2
  have hf : ∀ p, eval x₀ (F p) ≠ 0 := by
    intro p
    by_cases he : p.1=p.2
    · simp [F,he]
    · exact by simpa [F,he] using sub_ne_zero.mpr (h₀.ne he)
  have hn : eval x₀ (∏ p,F p) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun p _ => hf p)
  refine ⟨∏ p,F p,fun hz => hn (by rw [hz,map_zero]),?_⟩
  intro x hx i j hij
  by_contra he
  rw [map_prod] at hx
  have hp := Finset.prod_ne_zero_iff.mp hx (i,j) (Finset.mem_univ _)
  apply hp
  simp only [F,if_neg he,map_sub]
  exact sub_eq_zero.mpr hij

/-- One parameter list for all literal collision blocks. The witnesses
are allowed to differ by group; all evaluated coefficients of the output
are identical functions of the single returned parameter list. -/
theorem near_common_group_det
    {I : G → Type} [∀ g,Fintype (I g)] [∀ g,DecidableEq (I g)]
    (e : ∀ g,I g → J) (q : ∀ g,CollisionIndex (I g) W → K)
    (s v : J → MvPolynomial σ ℂ)
    (w : W → J → MvPolynomial σ ℂ) (Y : K → J → MvPolynomial σ ℂ)
    (hs : ∃ x : σ → ℂ, Function.Injective (eval x ∘ s))
    (hLocal : ∀ g,∃ x : σ → ℂ, Function.Injective (eval x ∘ s) ∧
      (nearGroupBlock (e g) (q g) (eval x ∘ s) (eval x ∘ v)
        (fun u => eval x ∘ w u) (fun k => eval x ∘ Y k)).det ≠ 0) :
    ∃ x : σ → ℂ, Function.Injective (eval x ∘ s) ∧
      ∀ g, (nearGroupBlock (e g) (q g) (eval x ∘ s) (eval x ∘ v)
        (fun u => eval x ∘ w u) (fun k => eval x ∘ Y k)).det ≠ 0 := by
  classical
  have hg (g : G) : Generic (fun x : σ → ℂ =>
      eval x (nearGroupClear (e g) (q g) s v w Y).det ≠ 0) := by
    obtain ⟨x,hx,hn⟩ := hLocal g
    have h₀ := (near_group_det_clear (e g) (q g) s v w Y x hx).mpr hn
    exact ⟨_,fun he => h₀ (by rw [he,map_zero]),fun _ h => h⟩
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨x,hx,hg⟩ := ((near_generic_source_slopes s hs).and (generic_forall hg)).nonempty
  exact ⟨x,hx,fun g => (near_group_det_clear (e g) (q g) s v w Y x hx).mp (hg g)⟩

#print axioms near_generic_source_slopes
#print axioms near_group_det_clear
#print axioms near_common_group_det
end
end RectangularH3.PaperOuter44.Receiver
