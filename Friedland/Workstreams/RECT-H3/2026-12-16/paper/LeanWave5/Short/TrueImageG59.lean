import TrueJacG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
open MvPolynomial
variable {a b c r : ℕ}
def specialise (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ) : FullPar a b c r → ℂ :=
  Sum.elim (fun (t,i) => xG e (.inl t) i) p
def idxFullF (f : Full a b c) : FullIdx a b c → ℂ := fun (i,j,l) => f i j l
def idxSmallF (f : Small a b c) : Fin a × CornerRow b c → ℂ := fun (i,q) => f i q

theorem qrow_linear (b c a : ℕ) :
    ∃ Q : (FullIdx a b c → ℂ) →ₗ[ℂ] (Fin a × CornerRow b c → ℂ),
      ∀ f, Q (idxFullF f) = idxSmallF (quotientRows f) := by
  let Q (f : FullIdx a b c → ℂ) := idxSmallF (quotientRows (fun i j l => f (i,j,l)))
  have ha (f g : FullIdx a b c → ℂ) : Q (f+g) = Q f + Q g := by
    have h (i : Fin a) (j : ExtendedB b) (l : ExtendedC c) :
        frame i (fun k => frame i (fun n => f (i,k,n)+g (i,k,n)) l) j =
          frame i (fun k => frame i (fun n => f (i,k,n)) l) j +
          frame i (fun k => frame i (fun n => g (i,k,n)) l) j := by
      rcases j with j | j <;> rcases l with l | l
      · rfl
      · cases l <;> simp [frame,transverse]; ring
      · cases j <;> simp [frame,transverse]; ring
      · cases j <;> cases l <;> simp [frame,transverse] <;> ring
    funext ⟨i,q⟩
    rcases q with ⟨j,l⟩ | ⟨j,l⟩ | ⟨j,l⟩
    · exact h i (.inr j) (.inr l)
    · exact h i (.inl j) (.inr l)
    · exact h i (.inr j) (.inl l)
  have hs (m : ℂ) (f : FullIdx a b c → ℂ) : Q (m • f) = m • Q f := by
    have h (i : Fin a) (j : ExtendedB b) (l : ExtendedC c) :
        frame i (fun k => frame i (fun n => m*f (i,k,n)) l) j =
          m * frame i (fun k => frame i (fun n => f (i,k,n)) l) j := by
      simp_rw [frame_scale]
    funext ⟨i,q⟩
    rcases q with ⟨j,l⟩ | ⟨j,l⟩ | ⟨j,l⟩
    · exact h i (.inr j) (.inr l)
    · exact h i (.inl j) (.inr l)
    · exact h i (.inr j) (.inl l)
  exact ⟨⟨⟨Q,ha⟩,hs⟩,fun _ => rfl⟩

theorem q_mulVec (p : FullPar a b c r → ℂ) (q : Deriv a b c r → ℂ) :
    idxSmallF (quotientRows (fun i j l => ((trueJac.map (eval p)).mulVec q) (i,j,l))) =
      (polyQ.map (eval p)).mulVec q := by
  classical
  obtain ⟨Q,hQ⟩ := qrow_linear b c a
  let X (t : Deriv a b c r) : FullIdx a b c → ℂ := fun idx => eval p (trueJac idx t)
  have h (t : Deriv a b c r) : Q (X t) = fun idx => eval p (polyQ idx t) := by
    funext ⟨i,l⟩
    exact (congrFun (hQ (fun j u v => X t (j,u,v))) (i,l)).trans (polyQ_ev p t i l).symm
  rw [← hQ]
  change Q ((trueJac.map (eval p)).mulVec q) = _
  have hm : (trueJac.map (eval p)).mulVec q = ∑ t, q t • X t := by
    funext idx
    simp [Matrix.mulVec,dotProduct,X,mul_comm]
  rw [hm,map_sum]
  simp_rw [map_smul,h]
  funext idx
  simp [Matrix.mulVec,dotProduct,mul_comm]

theorem trueJac_act (p : FullPar a b c r → ℂ) (q : Deriv a b c r → ℂ)
    (i : Fin a) (j : ExtendedB b) (l : ExtendedC c) :
    (trueJac.map (eval p)).mulVec q (i,j,l) = ∑ t : Lbl r a,
      (q (t,.inl i) * (eval p (fullY t j)*eval p (fullZ t l)) +
        eval p (fullX t i)*(q (t,.inr (.inl j))*eval p (fullZ t l)) +
        eval p (fullX t i)*(eval p (fullY t j)*q (t,.inr (.inr l)))) := by
  classical
  change (∑ t : Deriv a b c r, eval p (trueJac (i,j,l) t) * q t) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [trueJac, apply_ite,map_zero,map_mul,ite_mul,zero_mul,
    Fintype.sum_ite_eq']
  simp only [mul_comm,mul_left_comm,add_assoc]

theorem specialise_X (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ)
    (t : Lbl r a) (i : Fin a) : eval (specialise e p) (fullX t i) = xG e t i := by
  cases t with
  | inl => exact eval_X _
  | inr j => by_cases h : j=i <;> simp [fullX,xG,h]
theorem specialise_Y (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ)
    (t : Lbl r a) (j : ExtendedB b) : eval (specialise e p) (fullY t j) = yG p t j := by
  cases t <;> cases j <;> simp [fullY,yG,specialise,tilted]
theorem specialise_Z (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ)
    (t : Lbl r a) (j : ExtendedC c) : eval (specialise e p) (fullZ t j) = zG p t j := by
  cases t <;> cases j <;> simp [fullZ,zG,specialise,tilted]

theorem qSpace_image (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ)
    (f : Small a b c) (hf : f ∈ qSpace e p) :
    ∃ q, (polyQ.map (eval (specialise e p))).mulVec q = idxSmallF f := by
  classical
  let M := polyQ.map (eval (specialise e p))
  let T : Small a b c →ₗ[ℂ] (Fin a × CornerRow b c → ℂ) :=
    ⟨⟨idxSmallF,by intros; rfl⟩,by intros; rfl⟩
  have hle : qSpace e p ≤ (LinearMap.range M.mulVecLin).comap T := by
    apply Submodule.span_le.mpr
    intro f hf
    change ∃ q, M.mulVec q = idxSmallF f
    rcases hf with ⟨t,u,rfl⟩ | ⟨t,v,rfl⟩ | ⟨t,w,rfl⟩
    · let q (s : Deriv a b c r) := if s.1=t then s.2.elim u (fun _ => 0) else 0
      refine ⟨q,?_⟩
      rw [show M = polyQ.map (eval (specialise e p)) from rfl,← q_mulVec]
      apply congrArg (fun f : Full a b c => idxSmallF (quotientRows f))
      funext i j l
      rw [trueJac_act,Fintype.sum_eq_single t]
      · simp [q,addColumn,specialise_Y,specialise_Z]
      · intro s hs; simp [q,hs]
    · let q (s : Deriv a b c r) := if s.1=t then s.2.elim (fun _ => 0) (Sum.elim v (fun _ => 0)) else 0
      refine ⟨q,?_⟩
      rw [show M = polyQ.map (eval (specialise e p)) from rfl,← q_mulVec]
      apply congrArg (fun f : Full a b c => idxSmallF (quotientRows f))
      funext i j l
      rw [trueJac_act,Fintype.sum_eq_single t]
      · simp [q,leftColumn,specialise_X,specialise_Z]
      · intro s hs; simp [q,hs]
    · let q (s : Deriv a b c r) := if s.1=t then s.2.elim (fun _ => 0) (Sum.elim (fun _ => 0) w) else 0
      refine ⟨q,?_⟩
      rw [show M = polyQ.map (eval (specialise e p)) from rfl,← q_mulVec]
      apply congrArg (fun f : Full a b c => idxSmallF (quotientRows f))
      funext i j l
      rw [trueJac_act,Fintype.sum_eq_single t]
      · simp [q,rightColumn,specialise_X,specialise_Y]
      · intro s hs; simp [q,hs]
  exact hle hf
#print axioms qSpace_image
end
end RectangularH3.G59
