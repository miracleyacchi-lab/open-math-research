import Mathlib.Algebra.MvPolynomial.Monad
import X2OrderedPhysicalLift0453
import ContactOpen
namespace RectangularH3.X2
open Matrix MvPolynomial RectangularH3.Contact

/-- The actual residual minor is evaluated with η restored, while θ and
ρ are still zero. This preserves its common denominator for the same
source-slope guard. The top physical strips are then supplied before
restoring θ and ρ. -/
theorem short_fixed_eta_axis0711
    {K I J : Type*} [Field K] [Infinite K] [Fintype I] [DecidableEq I]
    (M : Matrix I I (MvPolynomial (Fin 3) K))
    (d : MvPolynomial (Fin 3) K)
    (L : (Fin 3→K)→Matrix I J K) (pick : I↪J)
    (h0 : eval 0 (d*M.det)≠0)
    (hRead : ∀ t,t 0≠0→eval t d≠0→M.map (eval t)=eval t d • (L t).submatrix id pick) :
    ∃ η : K, η≠0 ∧
      let t : Fin 3→K := Function.update 0 0 η
      eval t d≠0 ∧ Function.Surjective ((L t).submatrix id pick).mulVec := by
  classical
  let p := d * M.det
  let g : Fin 3→MvPolynomial Unit K := fun i=>if i=0 then X () else 0
  let q := bind₁ g p
  have he (x : Unit→K) : eval x q = eval (Function.update 0 0 (x ())) p := by
    change eval₂Hom (RingHom.id K) x (bind₁ g p)=_
    rw [eval₂Hom_bind₁]
    change eval (fun i=>eval x (g i)) p = _
    have hi : (fun i=>eval x (g i)) = Function.update (0 : Fin 3→K) 0 (x ()) := by
      funext i
      by_cases h : i=0 <;> simp [g,Function.update,h]
    rw [hi]
  have hq : q≠0 := by
    intro hn
    have h := he 0
    rw [hn,map_zero] at h
    apply h0
    change eval 0 p=0
    have hzero : Function.update (0 : Fin 3→K) 0 0 = 0 := by
      funext i
      by_cases hi : i=0 <;> simp [Function.update,hi]
    change (0 : K)=eval (Function.update (0 : Fin 3→K) 0 0) p at h
    rw [hzero] at h
    exact h.symm
  have hG : Generic (fun x : Unit→K=>eval x (X ()*q)≠0) :=
    ⟨X ()*q,mul_ne_zero (X_ne_zero _) hq,fun _ hx=>hx⟩
  obtain ⟨x,hx⟩ := hG.nonempty
  rw [map_mul,eval_X,he] at hx
  let η := x ()
  let t : Fin 3→K := Function.update 0 0 η
  have hη : η≠0 := left_ne_zero_of_mul hx
  have hp : eval t p≠0 := right_ne_zero_of_mul hx
  rw [show p=d*M.det from rfl,map_mul] at hp
  have hd := left_ne_zero_of_mul hp
  have hdet := right_ne_zero_of_mul hp
  have ht : t 0≠0 := by simpa [t] using hη
  rw [(eval t).map_det,RingHom.mapMatrix_apply,hRead t ht hd,Matrix.det_smul] at hdet
  exact ⟨η,hη,hd,Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet)))⟩
#print axioms short_fixed_eta_axis0711
end RectangularH3.X2
