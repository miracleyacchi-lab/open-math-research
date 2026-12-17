import ProjectiveTwoEndedConormal141

/-! Two polynomially open tests meet on the same actual maximal-Jacobian
conormal family. Distinct witness pivots and distinct marked arrays are
allowed; the two-ended construction first joins the arrays, then the
conormals inside their one common kernel. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section

structure MarkedState141 (K I A B C : Type*) where
  x : I → A → K
  y : I → B → K
  z : I → C → K
  f : Matrix ((A × B) × C) Unit K

variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def MarkedState141.at (s : MarkedState141 K[X] I A B C) (t : K) :
    MarkedState141 K I A B C :=
  ⟨(fun i a => (s.x i a).eval t),(fun i b => (s.y i b).eval t),
      (fun i c => (s.z i c).eval t),atParam s.f t⟩

def MarkedState141.jac (s : MarkedState141 K I A B C) :=
  actualJacobian139 s.x s.y s.z

def MarkedState141.good (s : MarkedState141 K I A B C) (d : ℕ) : Prop :=
  s.jac.rank=d ∧ s.jac*s.f=0

def PolyOpenTest141 (P : MarkedState141 K I A B C → Prop) : Prop :=
  ∀ s : MarkedState141 K[X] I A B C, ∀ t₀ : K, P (s.at t₀) →
    ∃ q : K[X], q.eval t₀≠0 ∧ ∀ t, q.eval t≠0 → P (s.at t)

private theorem exists_regular_parameter141 (p : K[X]) (h : p≠0) :
    ∃ t : K, p.eval t≠0 := by
  by_contra! hn
  have he : {t : K | p.IsRoot t}=Set.univ := Set.eq_univ_of_forall hn
  apply h
  exact Polynomial.eq_zero_of_infinite_isRoot p (by rw [he]; exact Set.infinite_univ)

def baseStateLine141 (a b : MarkedState141 K I A B C)
    (N : Matrix ((A × B) × C) Unit K[X]) : MarkedState141 K[X] I A B C :=
  ⟨(fun i j => affineCoordinate140 a.x (b.x-a.x) i j),
   (fun i j => affineCoordinate140 a.y (b.y-a.y) i j),
   (fun i j => affineCoordinate140 a.z (b.z-a.z) i j),N⟩

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem baseStateLine_zero141 (a b : MarkedState141 K I A B C)
    (N : Matrix ((A × B) × C) Unit K[X]) (h : atParam N 0=a.f) :
    (baseStateLine141 a b N).at 0=a := by
  cases a
  simp [baseStateLine141,MarkedState141.at,affineCoordinate140,h]

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem baseStateLine_one141 (a b : MarkedState141 K I A B C)
    (N : Matrix ((A × B) × C) Unit K[X]) (h : atParam N 1=b.f) :
    (baseStateLine141 a b N).at 1=b := by
  cases b
  simp [baseStateLine141,MarkedState141.at,affineCoordinate140,Pi.sub_apply,h]

def baseJacobianLine141 (a b : MarkedState141 K I A B C) :
    Matrix (I × Arms139 A B C) ((A × B) × C) K[X] :=
  actualPolynomialJacobian140 a.x (b.x-a.x) a.y (b.y-a.y) a.z (b.z-a.z)

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] in
private theorem baseJacobianLine_at141 (a b : MarkedState141 K I A B C) (t : K)
    (N : Matrix ((A × B) × C) Unit K[X]) :
    atParam (baseJacobianLine141 a b) t = (((baseStateLine141 a b N).at t).jac) := by
  rw [baseJacobianLine141,actualPolynomialJacobian_at140,MarkedState141.jac]
  simp [MarkedState141.at,baseStateLine141,affineCoordinate140]
  rfl

def conormalStateLine141 (a b : MarkedState141 K I A B C) : MarkedState141 K[X] I A B C :=
  ⟨(fun i j => Polynomial.C (a.x i j)),(fun i j => Polynomial.C (a.y i j)),
    (fun i j => Polynomial.C (a.z i j)),affineLine a.f (b.f-a.f)⟩

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem conormalState_eval_f141 (a b : MarkedState141 K I A B C) (t : K) :
    ((conormalStateLine141 a b).at t).f = a.f+t • (b.f-a.f) := by
  ext i j
  simp [MarkedState141.at,conormalStateLine141,affineLine,atParam,smul_eq_mul]

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem conormalState_zero141 (a b : MarkedState141 K I A B C) :
    (conormalStateLine141 a b).at 0=a := by
  have hF := conormalState_eval_f141 a b 0
  simp only [zero_smul,add_zero] at hF
  cases a
  simp only [MarkedState141.at,conormalStateLine141,Polynomial.eval_C,
    MarkedState141.mk.injEq,true_and]
  exact hF

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem conormalState_one141 (a b : MarkedState141 K I A B C)
    (hx : a.x=b.x) (hy : a.y=b.y) (hz : a.z=b.z) :
    (conormalStateLine141 a b).at 1=b := by
  have hF := conormalState_eval_f141 a b 1
  rw [one_smul,add_comm a.f,sub_add_cancel] at hF
  cases b
  simp only [MarkedState141.at,conormalStateLine141,Polynomial.eval_C,hx,hy,hz,
    MarkedState141.mk.injEq,true_and]
  exact hF

theorem actual_max_rank_open_join141
    (d : ℕ) (hUpper : ∀ s : MarkedState141 K I A B C, s.jac.rank≤d)
    (P Q : MarkedState141 K I A B C → Prop)
    (hP : PolyOpenTest141 P) (hQ : PolyOpenTest141 Q)
    (a b : MarkedState141 K I A B C)
    (ha : a.good d) (hb : b.good d) (pa : P a) (qb : Q b) :
    ∃ s : MarkedState141 K I A B C, s.good d ∧ P s ∧ Q s := by
  classical
  let F := baseJacobianLine141 a b
  have hF0 : atParam F 0=a.jac := by
    rw [show atParam F 0=((baseStateLine141 a b (a.f.map Polynomial.C)).at 0).jac from
      baseJacobianLine_at141 ..,
      baseStateLine_zero141 _ _ _ (by simp [atParam_const])]
  have hF1 : atParam F 1=b.jac := by
    rw [show atParam F 1=((baseStateLine141 a b (b.f.map Polynomial.C)).at 1).jac from
      baseJacobianLine_at141 ..,
      baseStateLine_one141 _ _ _ (by simp [atParam_const])]
  have hR (t : K) : (atParam F t).rank ≤ d := by
    rw [show atParam F t=((baseStateLine141 a b 0).at t).jac from baseJacobianLine_at141 ..]
    exact hUpper _
  obtain ⟨N₀,g₀,hg₀,hN₀,hC₀⟩ := genuine_conormal_through_zero141 F a.f
    (by rw [hF0,ha.1]; exact hR) (by rw [hF0]; exact ha.2)
  obtain ⟨N₁,g₁,hg₁,hN₁,hC₁⟩ := genuine_conormal_through_one141 F b.f
    (by rw [hF1,hb.1]; exact hR) (by rw [hF1]; exact hb.2)
  obtain ⟨q₀,hq₀,hP₀⟩ := hP (baseStateLine141 a b N₀) 0
    (by rwa [baseStateLine_zero141 a b N₀ hN₀])
  obtain ⟨q₁,hq₁,hQ₁⟩ := hQ (baseStateLine141 a b N₁) 1
    (by rwa [baseStateLine_one141 a b N₁ hN₁])
  obtain ⟨r,hr,hrank⟩ := polynomial_arc_rank_at_least F
  have nz {s : K} {p : K[X]} (h : p.eval s≠0) : p≠0 := by
    intro h₀
    simp [h₀] at h
  obtain ⟨t,ht⟩ := exists_regular_parameter141 (g₀*(g₁*(q₀*(q₁*r))))
    (by simpa only [mul_ne_zero_iff] using
      ⟨nz (by rw [hg₀]; exact one_ne_zero), nz (by rw [hg₁]; exact one_ne_zero),
        nz hq₀,nz hq₁,nz hr⟩)
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,
      mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at ht
  let u := (baseStateLine141 a b N₀).at t
  let v := (baseStateLine141 a b N₁).at t
  have hJu : u.jac=atParam F t := (baseJacobianLine_at141 ..).symm
  have hJv : v.jac=atParam F t := (baseJacobianLine_at141 ..).symm
  have uG : u.good d := by
    refine ⟨?_,?_⟩
    · rw [hJu]
      apply Nat.le_antisymm (hR t)
      have hh := hrank t ht.2.2.2.2
      rwa [hF0,ha.1] at hh
    · rw [hJu]
      exact hC₀ t ht.1
  have vG : v.good d := ⟨hJv.trans hJu.symm ▸ uG.1, by rw [hJv]; exact hC₁ t ht.2.1⟩
  obtain ⟨s₀,hs₀,hP'⟩ := hP (conormalStateLine141 u v) 0
    (by rw [conormalState_zero141]; exact hP₀ t ht.2.2.1)
  obtain ⟨s₁,hs₁,hQ'⟩ := hQ (conormalStateLine141 u v) 1
    (by rw [conormalState_one141 u v rfl rfl rfl]; exact hQ₁ t ht.2.2.2.1)
  obtain ⟨e,he⟩ := exists_regular_parameter141 (s₀*s₁) (mul_ne_zero (nz hs₀) (nz hs₁))
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at he
  let w := (conormalStateLine141 u v).at e
  have hW : w.jac=u.jac := by simp [w,MarkedState141.jac,MarkedState141.at,conormalStateLine141]
  refine ⟨w,⟨hW ▸ uG.1,?_⟩,hP' e he.1,hQ' e he.2⟩
  have hV : u.jac*v.f=0 := by rw [hJu,← hJv]; exact vG.2
  rw [hW,show w.f=u.f+e • (v.f-u.f) from conormalState_eval_f141 ..,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,uG.2,hV,sub_self,smul_zero,zero_add]

#print axioms actual_max_rank_open_join141
end
end RectangularH3.Projective
