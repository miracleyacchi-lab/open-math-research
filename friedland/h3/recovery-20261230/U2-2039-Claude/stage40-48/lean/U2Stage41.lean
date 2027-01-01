import U2Stage40
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Reduction980 RectangularH3.SharedSpine
open Matrix MvPolynomial
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
variable {I 𝕜 : Type} {t e n:ℕ}

theorem map41 {D:Type} [CommRing 𝕜] [CommRing D] (h:𝕜→+*D)
    (F G:Fin t→I) (l:Labels40 t e n) (A:Matrix I (Fin n) 𝕜) :
    (frame40 F G l A).map h=frame40 F G l (A.map h) ∧
    (proj40 l (frame40 F G l A)).map h=proj40 l (frame40 F G l (A.map h)) := by
  have eq:(frame40 F G l A).map h=frame40 F G l (A.map h):=by
    ext u v
    obtain ⟨s,rfl⟩:=l.surjective u
    cases s <;> simp [frame40,Matrix.one_apply,apply_ite h]
  refine ⟨eq,?_⟩
  rw [←eq]
  have adj:((frame40 F G l A).adjugate).map h=((frame40 F G l A).map h).adjugate:=
    h.map_adjugate _
  exact congrArg (fun M:Matrix (Fin n) (Fin n) D=>M.submatrix id (fun j=>l (.inr j))) adj

theorem seed41 (F G:Fin t→I) (l:Labels40 t e n) (fi:Function.Injective F)
    (diff:∀i j,F i≠G j) (Y:Matrix I (Fin e) ℂ) (same:∀s,Y (F s)=Y (G s)) :
    ∃A:Matrix I (Fin n) ℂ,frame40 F G l A=1 ∧ A * proj40 l (frame40 F G l A)=Y := by
  classical
  let A:Matrix I (Fin n) ℂ:= Matrix.of fun i u=>
    Sum.elim (fun s=>if F s=i then 1 else 0) (Y i) (l.symm u)
  have eq:frame40 F G l A=1:=by
    ext u v
    obtain ⟨i,rfl⟩:=l.surjective u
    cases i with
    | inr i=>simp [frame40]
    | inl i=>
      obtain ⟨j,rfl⟩:=l.surjective v
      cases j with
      | inl j=>simp [frame40,A,Matrix.one_apply,fi.eq_iff,diff,eq_comm]
      | inr j=>simp [frame40,A,same]
  refine ⟨A,eq,?_⟩
  rw [eq,proj40,Matrix.adjugate_one]
  ext i j
  simp [Matrix.mul_apply,Matrix.one_apply,A]

/-- Transfer a polynomial test witnessed on equal pairs of rows to
    a test in t extra columns, with a certified independent restriction. -/
theorem lift41 (F G:Fin t→I) (l:Labels40 t e n) (fi:Function.Injective F)
    (diff:∀i j,F i≠G j) (Y:Matrix I (Fin e) ℂ) (same:∀s,Y (F s)=Y (G s))
    (T:Matrix I (Fin e) ℂ→Prop)
    (q:MvPolynomial (I×Fin e) ℂ) (good:eval (fun z=>Y z.1 z.2) q≠0)
    (hq:∀Z:Matrix I (Fin e) ℂ,eval (fun z=>Z z.1 z.2) q≠0→T Z) :
    ∃Q:MvPolynomial (I×Fin n) ℂ,Q≠0 ∧ ∀A:Matrix I (Fin n) ℂ,
      eval (fun z=>A z.1 z.2) Q≠0 →
      (frame40 F G l A).det≠0 ∧ T (A * proj40 l (frame40 F G l A)):=by
  obtain ⟨A0,eq,hit⟩:=seed41 F G l fi diff Y same
  let W:=I×Fin n
  let X0:Matrix I (Fin n) (MvPolynomial W ℂ):=Matrix.of fun i j=>X (i,j)
  let M:=frame40 F G l X0
  let w:I×Fin e→MvPolynomial W ℂ:=fun z=>(X0*proj40 l M) z.1 z.2
  let p:=M.det * MvPolynomial.bind₁ w q
  have rule (A:Matrix I (Fin n) ℂ):
      eval (fun z=>A z.1 z.2) p = (frame40 F G l A).det *
        eval (fun z=>(A * proj40 l (frame40 F G l A)) z.1 z.2) q:=by
    let v:W→ℂ:=fun z=>A z.1 z.2
    have read:X0.map (eval v)=A:=by ext; simp [X0,v]
    have rwM:=map41 (eval v) F G l X0
    rw [read] at rwM
    have he:eval v M.det=(frame40 F G l A).det:=by
      rw [RingHom.map_det]
      exact congrArg Matrix.det rwM.1
    have hv:(eval v).comp (MvPolynomial.bind₁ w)=
        eval (fun z:I×Fin e=>(A * proj40 l (frame40 F G l A)) z.1 z.2):=by
      ext z
      · simp
      simp only [RingHom.comp_apply,eval_X]
      change eval v (MvPolynomial.bind₁ w (X z))=_
      rw [bind₁_X_right]
      change ((X0*proj40 l (frame40 F G l X0)).map (eval v)) z.1 z.2=_
      rw [Matrix.map_mul,read,rwM.2]
    exact (map_mul (eval v) M.det (MvPolynomial.bind₁ w q)).trans
      (congrArg₂ (· * ·) he (DFunLike.congr_fun hv q))
  refine ⟨p,?_,?_⟩
  · intro zp
    have h:=rule A0
    rw [zp,map_zero,hit,eq,Matrix.det_one,one_mul] at h
    exact good h.symm
  intro A h
  rw [rule] at h
  exact ⟨left_ne_zero_of_mul h,hq _ (right_ne_zero_of_mul h)⟩
#print axioms lift41
end
end RectangularH3.U2Jan
