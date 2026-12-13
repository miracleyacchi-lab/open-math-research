import ResearchVerification.Friedland.RectH2.AdjacentPlane
import ResearchVerification.Friedland.RectH2.FiniteDeformation

/-! Pinned c8501590fc9141b0284fc1a4922fe5e88107041e,
common-column-amplification/PROOF.md §1 and §2, X22 for a=3.
The cross columns really are the C arms of one group and the B
arms of the other group. This specializes the paper's same
cyclic first factors and distinct slopes; no new search. -/
namespace ResearchVerification.Friedland.RectH2.AdjacentCross

open scoped BigOperators
open Matrix MvPolynomial

abbrev CrossCol (J K R S : Type) := (R × K) ⊕ (S × J)

def crossMatrix {A : Type} [CommRing A] {I J K R S : Type}
    [DecidableEq J] [DecidableEq K]
    (x : R → I → A) (y : R → J → A)
    (x' : S → I → A) (z : S → K → A) :
    Matrix (I × J × K) (CrossCol J K R S) A :=
  fun q c => match c with
    | .inl (t,k) => if k=q.2.2 then x t q.1*y t q.2.1 else 0
    | .inr (t,j) => if j=q.2.1 then x' t q.1*z t q.2.2 else 0

def CrossSpan (I J K R S : Type) [Fintype R] [Fintype S]
    [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] : Prop :=
  ∃ x : R → I → ℂ, ∃ y : R → J → ℂ,
    ∃ x' : S → I → ℂ, ∃ z : S → K → ℂ,
      Function.Surjective (crossMatrix x y x' z).mulVec

/-- The genuine cross matrix is polynomial in the same point factors
as the diagonal block matrix. This is needed for common specialization. -/
theorem eval_cross {I J K R S P : Type}
    [DecidableEq J] [DecidableEq K]
    (x : R → I → MvPolynomial P ℂ) (y : R → J → MvPolynomial P ℂ)
    (x' : S → I → MvPolynomial P ℂ) (z : S → K → MvPolynomial P ℂ)
    (p : P → ℂ) :
    (crossMatrix x y x' z).map (eval p)=
      crossMatrix (fun t i => eval p (x t i)) (fun t j => eval p (y t j))
        (fun t i => eval p (x' t i)) (fun t k => eval p (z t k)) := by
  ext q c
  rcases c with ⟨t,k⟩|⟨t,j⟩
  · by_cases hk : k=q.2.2 <;> simp [crossMatrix,hk]
  · by_cases hj : j=q.2.1 <;> simp [crossMatrix,hj]

/-- The X22 calculation in the original paper for the first axis 3.
Use (1,t) on both planes and e_t+e_(t+1) on the right.
The 12 conormal equations are eliminated symbolically over ℂ.
This is the same actual factors as the paper, not a modular oracle. -/
theorem plane_cross_three :
    CrossSpan (Fin 3) (Fin 2) (Fin 2) (Fin 3) (Fin 3) := by
  classical
  let x : Fin 3 → Fin 3 → ℂ := fun t i => if t=i then 1 else 0
  let y : Fin 3 → Fin 2 → ℂ := fun t j => if j=0 then 1 else (t.val:ℂ)
  let x' : Fin 3 → Fin 3 → ℂ :=
    ![![1,1,0],![0,1,1],![1,0,1]]
  refine ⟨x,y,x',y,?_⟩
  have hi : Function.Injective (crossMatrix x y x' y).transpose.mulVec := by
    apply FiniteDeformation.injective_of_zero
    intro F hf
    have hl (t : Fin 3) (k : Fin 2) :=
      congrFun hf (.inl (t,k) : CrossCol (Fin 2) (Fin 2) (Fin 3) (Fin 3))
    have hr (t : Fin 3) (j : Fin 2) :=
      congrFun hf (.inr (t,j) : CrossCol (Fin 2) (Fin 2) (Fin 3) (Fin 3))
    have h0 := hl 0 0
    have h1 := hl 0 1
    have h2 := hl 1 0
    have h3 := hl 1 1
    have h4 := hl 2 0
    have h5 := hl 2 1
    have h6 := hr 0 0
    have h7 := hr 0 1
    have h8 := hr 1 0
    have h9 := hr 1 1
    have h10 := hr 2 0
    have h11 := hr 2 1
    norm_num [Matrix.mulVec,dotProduct,Matrix.transpose_apply,crossMatrix,
      Fintype.sum_prod_type,Fin.sum_univ_succ,x,y,x'] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    have hn12 : (1 : Fin 3)≠2 := by decide
    have hn20 : (2 : Fin 3)≠0 := by decide
    have hn21 : (2 : Fin 3)≠1 := by decide
    simp only [hn12,hn20,hn21,if_false,zero_add,add_zero] at h2 h3 h4 h5
    have v101 : vecCons (1:ℂ) (vecCons 0 (fun _ : Fin 1 => 1)) (2:Fin 3)=1 := by rfl
    have v110 : vecCons (1:ℂ) (vecCons 1 (fun _ : Fin 1 => 0)) (2:Fin 3)=0 := by rfl
    have v011 : vecCons (0:ℂ) (vecCons 1 (fun _ : Fin 1 => 1)) (2:Fin 3)=1 := by rfl
    simp only [v101,v110,v011,one_mul,zero_mul,zero_add,add_zero] at h10 h11
    have z000 : F (0,0,0)=0 := by linear_combination h0
    have z001 : F (0,0,1)=0 := by linear_combination h1
    have z010 : F (0,1,0)=0 := by linear_combination -h0-h2+h6+h7
    have z011 : F (0,1,1)=0 := by
      linear_combination (1/4:ℂ)*h0-(1/2:ℂ)*h1+(1/2:ℂ)*h2-
        (1/4:ℂ)*h4-(1/2:ℂ)*h5-(1/2:ℂ)*h6-(1/2:ℂ)*h7+
        (1/4:ℂ)*h10+(1/2:ℂ)*h11
    have z100 : F (1,0,0)=0 := by linear_combination -h0+h6
    have z101 : F (1,0,1)=0 := by
      linear_combination h0+2*h2+2*h3+h4+h5-h6-h8-2*h9
    have z110 : F (1,1,0)=0 := by linear_combination h0+h2-h6
    have z111 : F (1,1,1)=0 := by
      linear_combination -h0-2*h2-h3-h4-h5+h6+h8+2*h9
    have z200 : F (2,0,0)=0 := by
      linear_combination h0+2*h1-4*h2-4*h3-2*h4-2*h5+4*h8+4*h9-h10
    have z201 : F (2,0,1)=0 := by
      linear_combination -h0-2*h1+2*h2+2*h3+h4+h5-2*h8-2*h9+h10
    have z210 : F (2,1,0)=0 := by
      linear_combination -(1/2:ℂ)*h0-h1+2*h2+2*h3+(3/2:ℂ)*h4+
        h5-2*h8-2*h9+(1/2:ℂ)*h10
    have z211 : F (2,1,1)=0 := by
      linear_combination (1/2:ℂ)*h0+h1-h2-h3-(1/2:ℂ)*h4+
        h8+h9-(1/2:ℂ)*h10
    funext q
    rcases q with ⟨i,j,k⟩
    change F (i,j,k)=0
    fin_cases i <;> fin_cases j <;> fin_cases k <;> assumption
  simpa only [Matrix.transpose_transpose] using
    FiniteDeformation.transpose_surjective _ hi

#print axioms eval_cross
#print axioms plane_cross_three
end ResearchVerification.Friedland.RectH2.AdjacentCross
