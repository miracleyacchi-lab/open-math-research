import TrueImageG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
open MvPolynomial
variable {a b c r : ℕ}
abbrev CoreIdx (a b c : ℕ) := Fin a × Fin b × Fin c
abbrev CoreDer (a b c r : ℕ) := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
def coreJac : Matrix (CoreIdx a b c) (CoreDer a b c r)
    (MvPolynomial (FullPar a b c r) ℂ) :=
  fun (i,j,l) (t,k) => trueJac (i,.inl j,.inl l)
    (.inl t,k.elim Sum.inl (fun h => .inr (h.elim (fun j => .inl (.inl j)) (fun l => .inr (.inl l)))))
theorem core_act (p : FullPar a b c r → ℂ) (q : CoreDer a b c r → ℂ)
    (i : Fin a) (j : Fin b) (l : Fin c) :
    (coreJac.map (eval p)).mulVec q (i,j,l) = ∑ t : Fin r,
      (q (t,.inl i) * (p (.inr (.inl t,.inl j))*p (.inr (.inl t,.inr l))) +
        p (.inl (t,i))*(q (t,.inr (.inl j))*p (.inr (.inl t,.inr l))) +
        p (.inl (t,i))*(p (.inr (.inl t,.inl j))*q (t,.inr (.inr l)))) := by
  classical
  change (∑ t : CoreDer a b c r, eval p (coreJac (i,j,l) t) * q t) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [coreJac,trueJac,Sum.elim_inl,Sum.elim_inr,fullX,fullY,fullZ,apply_ite,
    map_zero,map_mul,eval_X,ite_mul,zero_mul,Sum.inl.injEq,Fintype.sum_ite_eq']
  simp only [mul_comm,mul_left_comm,add_assoc]

theorem core_generic (h : ComplexSpan a b c r) :
    Contact.Generic (fun p : FullPar a b c r → ℂ => Function.Surjective
      (coreJac.map (eval p)).mulVec) := by
  obtain ⟨x,y,z,hh⟩ := h
  apply Contact.generic_surjective coreJac
  let p : FullPar a b c r → ℂ := Sum.elim (fun (t,i) => x t i)
    (fun (t,k) => t.elim (fun s => k.elim (y s) (z s)) (fun _ => 0))
  refine ⟨p,?_⟩
  intro T
  obtain ⟨u,v,w,hu⟩ := hh (fun i j l => T (i,j,l))
  refine ⟨fun (t,k) => k.elim (u t) (Sum.elim (v t) (w t)),?_⟩
  funext ⟨i,j,l⟩
  rw [core_act]
  exact (hu i j l).symm

def padDer (q : CoreDer a b c r → ℂ) : Deriv a b c r → ℂ
  | (.inl t,.inl i) => q (t,.inl i)
  | (.inl t,.inr (.inl (.inl j))) => q (t,.inr (.inl j))
  | (.inl t,.inr (.inr (.inl l))) => q (t,.inr (.inr l))
  | _ => 0
def padCore (T : CoreIdx a b c → ℂ) : FullIdx a b c → ℂ
  | (i,.inl j,.inl l) => T (i,j,l)
  | _ => 0

theorem pad_true (p : FullPar a b c r → ℂ) (q : CoreDer a b c r → ℂ) :
    (trueJac.map (eval p)).mulVec (padDer q) = padCore ((coreJac.map (eval p)).mulVec q) := by
  funext ⟨i,j,l⟩
  rw [trueJac_act,Fintype.sum_sum_type]
  rcases j with j | j <;> rcases l with l | l
  · simp [padDer,padCore,fullX,fullY,fullZ,core_act]
  · simp [padDer,padCore,fullX,fullY,fullZ]
  · simp [padDer,padCore,fullX,fullY,fullZ]
  · simp [padDer,padCore,fullX,fullY,fullZ]

theorem zeroQ_is_core (T : FullIdx a b c → ℂ)
    (h : quotientRows (fun i j l => T (i,j,l)) = 0) :
    padCore (fun (i,j,l) => T (i,.inl j,.inl l)) = T := by
  funext ⟨i,j,l⟩
  rcases j with j | j <;> rcases l with l | l
  · rfl
  · have h0 := congrFun (congrFun h i) (.inr (.inl (j,false)))
    have h1 := congrFun (congrFun h i) (.inr (.inl (j,true)))
    cases l <;> simp_all [padCore,quotientRows,rowFrame,withoutCore,frame,transverse]
  · have h0 := congrFun (congrFun h i) (.inr (.inr (false,l)))
    have h1 := congrFun (congrFun h i) (.inr (.inr (true,l)))
    cases j <;> simp_all [padCore,quotientRows,rowFrame,withoutCore,frame,transverse]
  · have h00 := congrFun (congrFun h i) (.inl (false,false))
    have h01 := congrFun (congrFun h i) (.inl (false,true))
    have h10 := congrFun (congrFun h i) (.inl (true,false))
    have h11 := congrFun (congrFun h i) (.inl (true,true))
    cases j <;> cases l <;> simp_all [padCore,quotientRows,rowFrame,withoutCore,frame,transverse]

theorem full_from_Q_core (p : FullPar a b c r → ℂ)
    (hq : Function.Surjective (polyQ.map (eval p)).mulVec)
    (hc : Function.Surjective (coreJac.map (eval p)).mulVec) :
    Function.Surjective (trueJac.map (eval p)).mulVec := by
  intro T
  let M := trueJac.map (eval p)
  obtain ⟨Q,hQ⟩ := qrow_linear b c a
  obtain ⟨u,hu⟩ := hq (Q T)
  have he : Q (M.mulVec u) = Q T := by
    rw [← hu,← q_mulVec]
    exact hQ (fun i j l => M.mulVec u (i,j,l))
  let W := T - M.mulVec u
  have hw : Q W = 0 := by simp [W,he]
  have hw' : quotientRows (fun i j l => W (i,j,l)) = 0 := by
    funext i q
    exact (congrFun (hQ (fun i j l => W (i,j,l))) (i,q)).symm.trans (congrFun hw (i,q))
  obtain ⟨v,hv⟩ := hc (fun (i,j,l) => W (i,.inl j,.inl l))
  refine ⟨u+padDer v,?_⟩
  change M.mulVec (u+padDer v) = T
  rw [Matrix.mulVec_add,show M = trueJac.map (eval p) from rfl,pad_true,hv,zeroQ_is_core W hw']
  simp [W,M]
#print axioms full_from_Q_core
end
end RectangularH3.G59
