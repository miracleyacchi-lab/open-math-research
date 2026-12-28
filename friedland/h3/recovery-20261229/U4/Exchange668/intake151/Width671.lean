import Advance657
import Gap648
namespace RectangularH3.Upper.Ridge
open Paper89 Move Link
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 128000

/-- The arithmetic in (98a), (100) with H zero. D is the denominator of
    K = k - k*(k-1)/(L-W), N is its numerator. This definition carries
    no geometric conclusion. -/
def smallWidth671 (l c e k : ℕ) : Prop :=
  let w:=2*k-3
  let d:=l-w
  let n:=k*d-k*(k-1)
  w<l ∧ k*(k-1)≤k*d ∧ e≤k*(l-k+1) ∧ e≤(k-1)*l ∧
    k*(e-l)*l≥e*e ∧ ((k-1)*l-e)*(c-l)≥l*l ∧ (e-l)*(c-l)≥l*l ∧
    n*l*(e-l)≥d*(e*e) ∧ n*l≤2*e*d ∧ n*l*l+2*e*d*w≤d*l*(e+c)+n*l*w

/-- A separation between the two width tests, not a counterexample to U4. -/
theorem separation671 :
    smallWidth671 94 289 565 8 ∧ fuel 48 48 565 7 ∧ ticket654 48 48 565 7 ∧
    (∀ w : ℕ,w≤2*8-3 → full655 48 48 289 1739 8 w=true) ∧
    full655 48 48 289 1739 8 43=false ∧ ¬paid655 48 48 289 := by
  refine ⟨?_,by decide +kernel,by decide +kernel,?_,by decide +kernel,?_⟩
  · unfold smallWidth671
    dsimp only
    decide +kernel
  · have h : (List.range 14).all (full655 48 48 289 1739 8)=true:=by decide +kernel
    exact fun w hw=>List.all_eq_true.mp h w (List.mem_range.mpr (by omega))
  rintro ⟨j,h,t⟩
  have jb : j*j-47≤47:=h.2.2.2.2.2.1
  have j9 : j≤9:=by
    by_contra! bad
    have w:=Nat.mul_le_mul (show 10≤j by omega) (show 10≤j by omega)
    omega
  have jk : 6≤j+1:=t.1
  rcases (show j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact absurd h (by decide +kernel)
  · exact absurd h (by decide +kernel)
  · exact gap648.2.2.2.2 ⟨7,by decide +kernel,t⟩
  · exact absurd h (by decide +kernel)
  · exact absurd h (by decide +kernel)
#print axioms separation671
end RectangularH3.Upper.Ridge
