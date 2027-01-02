import U2RegularRelation
namespace RectangularH3.U2Jan.RowMove
open Interpolate Finset MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option maxRecDepth 30000
variable {I H K : Type} [Fintype I] [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    {R : Type} [CommRing R] (useRow : H → Prop) [DecidablePred useRow]
    (L : Matrix H I R) (Y : Matrix I K R) (U : H → Matrix K I R)

def minor (h : H) : R := if useRow h then (U h * Y).det else 1

def scale : R := ∏ h, minor useRow Y U h

def fix (h : H) : Matrix H I R :=
  if useRow h then ((L*Y)*(U h*Y).adjugate)*U h else 0

/-- A polynomial relation matrix with a single common multiplier on the
    prescribed entries. Only the chosen destination coordinates change. -/
def move : Matrix H I R := Matrix.of fun h i =>
  scale useRow Y U * L h i - (∏ t ∈ univ.erase h, minor useRow Y U t) * fix useRow L Y U h h i

theorem start (zero : L*Y=0) (orig : ∀ h, useRow h → U h * Y = 1) :
    scale useRow Y U = 1 ∧ move useRow L Y U = L := by
  have d (h : H) : minor useRow Y U h = 1 := by
    by_cases e : useRow h
    · simp [minor,e,orig h e]
    simp [minor,e]
  have z : scale useRow Y U = 1 := by simp [scale,d]
  refine ⟨z,?_⟩
  ext h i
  simp [move,z,fix,zero]

theorem cancel (inc : ∀ h, ¬useRow h → ∀ k, (L*Y) h k=0) :
    move useRow L Y U * Y=0 := by
  ext h k
  have step : (fix useRow L Y U h * Y) h k = minor useRow Y U h * (L*Y) h k := by
    by_cases e : useRow h
    · rw [fix,if_pos e,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,
        Matrix.mul_one,Matrix.smul_apply,smul_eq_mul,minor,if_pos e]
    simp [fix,e,inc h e]
  have prod : (∏ t ∈ univ.erase h, minor useRow Y U t)*minor useRow Y U h = scale useRow Y U :=
    Finset.prod_erase_mul _ _ (mem_univ h)
  rw [Matrix.mul_apply]
  simp only [move,Matrix.of_apply,sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum]
  change scale useRow Y U * (L*Y) h k -
    (∏ t ∈ univ.erase h,minor useRow Y U t) * (fix useRow L Y U h * Y) h k=0
  rw [step,←mul_assoc _ (minor useRow Y U h),prod,sub_self]

theorem unchanged (h : H) (i : I) (z : ∀ j, U h j i=0) :
    move useRow L Y U h i=scale useRow Y U * L h i := by
  by_cases e : useRow h <;> simp [move,fix,e,Matrix.mul_apply,z]

variable {σ : Type} (x : σ → ℂ)
    (P : Matrix H I (MvPolynomial σ ℂ)) (D : Matrix I K (MvPolynomial σ ℂ))
    (V : H → Matrix K I (MvPolynomial σ ℂ))

omit [Fintype H] [DecidableEq H] in
theorem eval_minor (h : H) :
    eval x (minor useRow D V h) = minor useRow (val x D) (fun h => val x (V h)) h := by
  by_cases e : useRow h
  · rw [minor,if_pos e,minor,if_pos e,←v_mul]
    exact RingHom.map_det _ _
  simp [minor,e]

omit [DecidableEq H] in
theorem eval_scale :
    eval x (scale useRow D V) = scale useRow (val x D) (fun h => val x (V h)) := by
  simp only [scale,map_prod,eval_minor]

theorem eval_move :
    val x (move useRow P D V) = move useRow (val x P) (val x D) (fun h => val x (V h)) := by
  have z (h : H) : val x (fix useRow P D V h) =
      fix useRow (val x P) (val x D) (fun h => val x (V h)) h := by
    by_cases e : useRow h
    · have adj : val x (V h*D).adjugate=(val x (V h*D)).adjugate := RingHom.map_adjugate _ _
      rw [fix,if_pos e,fix,if_pos e,v_mul,v_mul,adj,v_mul,v_mul]
    ext i j
    simp [fix,e,Interpolate.val]
  ext h i
  change eval x (scale useRow D V * P h i -
    (∏ t ∈ univ.erase h,minor useRow D V t) * fix useRow P D V h h i)=_
  rw [map_sub,map_mul,map_mul,map_prod,eval_scale]
  simp only [eval_minor]
  have e : eval x (fix useRow P D V h h i)=
      fix useRow (val x P) (val x D) (fun h => val x (V h)) h h i :=
    congrArg (fun M : Matrix H I ℂ => M h i) (z h)
  rw [e]
  rfl

#print axioms cancel
#print axioms eval_move
end
end RectangularH3.U2Jan.RowMove
