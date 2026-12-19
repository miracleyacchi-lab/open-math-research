import ProjectiveSelectedRecordCoflag141
import ProjectiveContactSupportSplit
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]
private theorem exists_regular_anchor143 (p : K[X]) (h : p≠0) :
    ∃ t : K, p.eval t≠0 := by
  by_contra! hn
  have he : {t : K | p.IsRoot t}=Set.univ := Set.eq_univ_of_forall hn
  apply h
  exact Polynomial.eq_zero_of_infinite_isRoot p (by rw [he]; exact Set.infinite_univ)


omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem baseStateLine_zero143 (a b : MarkedState141 K I A B C)
    (N : Matrix ((A × B) × C) Unit K[X]) (h : atParam N 0=a.f) :
    (baseStateLine141 a b N).at 0=a := by
  cases a
  simp [baseStateLine141,MarkedState141.at,affineCoordinate140,h]

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem baseStateLine_one143 (a b : MarkedState141 K I A B C)
    (N : Matrix ((A × B) × C) Unit K[X]) (h : atParam N 1=b.f) :
    (baseStateLine141 a b N).at 1=b := by
  cases b
  simp [baseStateLine141,MarkedState141.at,affineCoordinate140,Pi.sub_apply,h]


omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] in
private theorem baseJacobianLine_at143 (a b : MarkedState141 K I A B C) (t : K)
    (N : Matrix ((A × B) × C) Unit K[X]) :
    atParam (baseJacobianLine141 a b) t = (((baseStateLine141 a b N).at t).jac) := by
  rw [baseJacobianLine141,actualPolynomialJacobian_at140,MarkedState141.jac]
  simp [MarkedState141.at,baseStateLine141,affineCoordinate140]
  rfl


omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem conormalState_eval_f143 (a b : MarkedState141 K I A B C) (t : K) :
    ((conormalStateLine141 a b).at t).f = a.f+t • (b.f-a.f) := by
  ext i j
  simp [MarkedState141.at,conormalStateLine141,affineLine,atParam,smul_eq_mul]

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem conormalState_zero143 (a b : MarkedState141 K I A B C) :
    (conormalStateLine141 a b).at 0=a := by
  have hF := conormalState_eval_f143 a b 0
  simp only [zero_smul,add_zero] at hF
  cases a
  simp only [MarkedState141.at,conormalStateLine141,Polynomial.eval_C,
    MarkedState141.mk.injEq,true_and]
  exact hF

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem conormalState_one143 (a b : MarkedState141 K I A B C)
    (hx : a.x=b.x) (hy : a.y=b.y) (hz : a.z=b.z) :
    (conormalStateLine141 a b).at 1=b := by
  have hF := conormalState_eval_f143 a b 1
  rw [one_smul,add_comm a.f,sub_add_cancel] at hF
  cases b
  simp only [MarkedState141.at,conormalStateLine141,Polynomial.eval_C,hx,hy,hz,
    MarkedState141.mk.injEq,true_and]
  exact hF


theorem actual_fixed_anchor_conormal_open_join143
    (d : ℕ) (hUpper : ∀ s : MarkedState141 K I A B C, s.jac.rank≤d)
    (P Q : MarkedState141 K I A B C → Prop)
    (hP : PolyOpenTest141 P) (hQ : PolyOpenTest141 Q)
    {H : Type*} (lab : H → I) (X : H → A → K) (Y : H → B → K)
    (a b : MarkedState141 K I A B C)
    (ax : ∀ h, a.x (lab h)=X h) (bx : ∀ h, b.x (lab h)=X h)
    (ay : ∀ h, a.y (lab h)=Y h) (by' : ∀ h, b.y (lab h)=Y h)
    (ha : a.good d) (hb : b.good d) (pa : P a) (qb : Q b) :
    ∃ s : MarkedState141 K I A B C, s.good d ∧ P s ∧ Q s ∧
      (∀ h, s.x (lab h)=X h) ∧ (∀ h, s.y (lab h)=Y h) := by
  classical
  let F := baseJacobianLine141 a b
  have hF0 : atParam F 0=a.jac := by
    rw [show atParam F 0=((baseStateLine141 a b (a.f.map Polynomial.C)).at 0).jac from
      baseJacobianLine_at143 ..,
      baseStateLine_zero143 _ _ _ (by simp [atParam_const])]
  have hF1 : atParam F 1=b.jac := by
    rw [show atParam F 1=((baseStateLine141 a b (b.f.map Polynomial.C)).at 1).jac from
      baseJacobianLine_at143 ..,
      baseStateLine_one143 _ _ _ (by simp [atParam_const])]
  have hR (t : K) : (atParam F t).rank ≤ d := by
    rw [show atParam F t=((baseStateLine141 a b 0).at t).jac from baseJacobianLine_at143 ..]
    exact hUpper _
  obtain ⟨N₀,g₀,hg₀,hN₀,hC₀⟩ := genuine_conormal_through_zero141 F a.f
    (by rw [hF0,ha.1]; exact hR) (by rw [hF0]; exact ha.2)
  obtain ⟨N₁,g₁,hg₁,hN₁,hC₁⟩ := genuine_conormal_through_one141 F b.f
    (by rw [hF1,hb.1]; exact hR) (by rw [hF1]; exact hb.2)
  obtain ⟨q₀,hq₀,hP₀⟩ := hP (baseStateLine141 a b N₀) 0
    (by rwa [baseStateLine_zero143 a b N₀ hN₀])
  obtain ⟨q₁,hq₁,hQ₁⟩ := hQ (baseStateLine141 a b N₁) 1
    (by rwa [baseStateLine_one143 a b N₁ hN₁])
  obtain ⟨r,hr,hrank⟩ := polynomial_arc_rank_at_least F
  have nz {s : K} {p : K[X]} (h : p.eval s≠0) : p≠0 := by
    intro h₀
    simp [h₀] at h
  obtain ⟨t,ht⟩ := exists_regular_anchor143 (g₀*(g₁*(q₀*(q₁*r))))
    (by simpa only [mul_ne_zero_iff] using
      ⟨nz (by rw [hg₀]; exact one_ne_zero), nz (by rw [hg₁]; exact one_ne_zero),
        nz hq₀,nz hq₁,nz hr⟩)
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,
      mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at ht
  let u := (baseStateLine141 a b N₀).at t
  let v := (baseStateLine141 a b N₁).at t
  have hJu : u.jac=atParam F t := (baseJacobianLine_at143 ..).symm
  have hJv : v.jac=atParam F t := (baseJacobianLine_at143 ..).symm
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
    (by rw [conormalState_zero143]; exact hP₀ t ht.2.2.1)
  obtain ⟨s₁,hs₁,hQ'⟩ := hQ (conormalStateLine141 u v) 1
    (by rw [conormalState_one143 u v rfl rfl rfl]; exact hQ₁ t ht.2.2.2.1)
  obtain ⟨e,he⟩ := exists_regular_anchor143 (s₀*s₁) (mul_ne_zero (nz hs₀) (nz hs₁))
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at he
  let w := (conormalStateLine141 u v).at e
  have hW : w.jac=u.jac := by simp [w,MarkedState141.jac,MarkedState141.at,conormalStateLine141]
  refine ⟨w,⟨hW ▸ uG.1,?_⟩,hP' e he.1,hQ' e he.2,?_,?_⟩
  · have hV : u.jac*v.f=0 := by rw [hJu,← hJv]; exact vG.2
    rw [hW,show w.f=u.f+e • (v.f-u.f) from conormalState_eval_f143 ..,
      Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,uG.2,hV,sub_self,smul_zero,zero_add]

  · intro h
    funext i
    simp [w,u,conormalStateLine141,baseStateLine141,MarkedState141.at,affineCoordinate140,
      Pi.sub_apply,ax,bx]
  · intro h
    funext i
    simp [w,u,conormalStateLine141,baseStateLine141,MarkedState141.at,affineCoordinate140,
      Pi.sub_apply,ay,by']


omit [Infinite K] [Fintype I] in
theorem nonzero_conormal_at_exact_marks143
    (s : MarkedState141 K I A B C) (d : ℕ) (hs : s.jac.rank=d)
    (hDef : d < Fintype.card ((A×B)×C)) :
    ∃ f : Matrix ((A×B)×C) Unit K, f ≠ 0 ∧ ({s with f:=f}).good d := by
  classical
  have hd := s.jac.mulVecLin.finrank_range_add_finrank_ker
  change s.jac.rank + Module.finrank K (LinearMap.ker s.jac.mulVecLin) =
    Module.finrank K (((A×B)×C)→K) at hd
  rw [hs,Module.finrank_fintype_fun_eq_card] at hd
  have hk : 0 < Module.finrank K (LinearMap.ker s.jac.mulVecLin) := by omega
  have hne : LinearMap.ker s.jac.mulVecLin ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at hk
    omega
  obtain ⟨g,hg,hg₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let f : Matrix ((A×B)×C) Unit K := Matrix.of fun i _ => g i
  have hnf : f≠0 := by
    intro hz
    apply hg₀
    funext i
    exact congrFun (congrFun hz i) ()
  refine ⟨f,hnf,hs,?_⟩
  ext i j
  cases j
  exact congrFun (LinearMap.mem_ker.mp hg) i

omit [Infinite K] [Fintype I] in
theorem record_open_exact_nonzero_conormal143
    (d : ℕ) (s : MarkedState141 K I A B C) (hs : s.good d)
    (hDef : d < Fintype.card ((A×B)×C))
    (P : MarkedState141 K I A B C → Prop)
    (hReplace : ∀ (s : MarkedState141 K I A B C) g, P s → P {s with f:=g}) (hp : P s) :
    ∃ a : MarkedState141 K I A B C, a.good d ∧ P a ∧ a.f≠0 ∧
      a.x=s.x ∧ a.y=s.y ∧ a.z=s.z := by
  obtain ⟨f,hf,hg⟩ := nonzero_conormal_at_exact_marks143 s d hs.1 hDef
  exact ⟨{s with f:=f}, hg,hReplace s f hp,hf,rfl,rfl,rfl⟩

#print axioms nonzero_conormal_at_exact_marks143
#print axioms record_open_exact_nonzero_conormal143

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem nonzero_conormal_open143 :
    PolyOpenTest141 (fun s : MarkedState141 K I A B C => s.f≠0) := by
  intro s t hs
  have hh : ∃ i, (s.f i ()).eval t ≠ 0 := by
    by_contra! h
    apply hs
    ext i j
    cases j
    exact h i
  obtain ⟨i,hi⟩ := hh
  refine ⟨s.f i (),hi,fun t' ht' hz => ?_⟩
  exact ht' (congrFun (congrFun hz i) ())

theorem actual_fixed_anchor_record_conormal_arc143
    (s : MarkedState141 K I A B C) (d : ℕ) (hs : s.good d) (hf : s.f≠0)
    (hUpper : ∀ q : MarkedState141 K I A B C, q.jac.rank≤d)
    (P : MarkedState141 K I A B C → Prop) (ho : PolyOpenTest141 P) (hp : P s)
    {H : Type*} (label : H → I)
    (dx : I → A → K) (dy : I → B → K) (dz : I → C → K)
    (hx : ∀ i, dx (label i)=0) (hy : ∀ i, dy (label i)=0) :
    ∃ (arc : MarkedState141 K[X] I A B C) (guard : K[X]), guard.eval 0≠0 ∧
      arc.at 0=s ∧
      (∀ t, (arc.at t).x=s.x+t • dx ∧ (arc.at t).y=s.y+t • dy ∧
        (arc.at t).z=s.z+t • dz) ∧
      ∀ t, guard.eval t≠0 → (arc.at t).good d ∧ P (arc.at t) ∧ (arc.at t).f≠0 ∧
        (∀ i, (arc.at t).x (label i)=s.x (label i)) ∧
        (∀ i, (arc.at t).y (label i)=s.y (label i)) := by
  let L (N : Matrix ((A×B)×C) Unit K[X]) : MarkedState141 K[X] I A B C :=
    ⟨fun i a => affineCoordinate140 s.x dx i a,
      fun i b => affineCoordinate140 s.y dy i b,
      fun i c => affineCoordinate140 s.z dz i c,N⟩
  let J := actualPolynomialJacobian140 s.x dx s.y dy s.z dz
  have hJ (t : K) (N : Matrix ((A×B)×C) Unit K[X]) :
      atParam J t=(L N |>.at t).jac := by
    rw [show J=actualPolynomialJacobian140 s.x dx s.y dy s.z dz from rfl,
      actualPolynomialJacobian_at140,MarkedState141.jac]
    simp [L,MarkedState141.at,affineCoordinate140]
    congr 1
    all_goals
      funext i j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [mul_comm t]
  have h0 : atParam J 0=s.jac := by
    simp [J,actualPolynomialJacobian_at140,MarkedState141.jac]
  have hm (t : K) : (atParam J t).rank ≤ (atParam J 0).rank := by
    rw [hJ t 0,h0,hs.1]
    exact hUpper _
  obtain ⟨N,p,hp0,hN,hp'⟩ := genuine_conormal_through_zero141 J s.f hm
    (by simpa only [h0] using hs.2)
  let arc := L N
  have hAt : arc.at 0=s := by
    cases s
    simp_all [arc,L,MarkedState141.at,affineCoordinate140]
  have hXYZ (t : K) : (arc.at t).x=s.x+t • dx ∧ (arc.at t).y=s.y+t • dy ∧
      (arc.at t).z=s.z+t • dz := by
    constructor
    · funext i a
      simp [arc,L,MarkedState141.at,affineCoordinate140,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact mul_comm _ _
    constructor
    · funext i b
      simp [arc,L,MarkedState141.at,affineCoordinate140,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact mul_comm _ _
    · funext i c
      simp [arc,L,MarkedState141.at,affineCoordinate140,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact mul_comm _ _
  obtain ⟨q,hq0,hq'⟩ := (polyOpen_and141 P (fun s => s.f≠0) ho nonzero_conormal_open143)
    arc 0 (by rw [hAt]; exact ⟨hp,hf⟩)
  obtain ⟨r,hr0,hr'⟩ := polynomial_arc_rank_at_least J
  refine ⟨arc, p*(q*r), by simp [hp0,hq0,hr0],hAt,hXYZ,fun t ht => ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_mul, mul_ne_zero_iff,mul_ne_zero_iff] at ht
  have hR := hr' t ht.2.2
  rw [h0,hs.1,hJ t N] at hR
  have hF : (arc.at t).jac*(arc.at t).f=0 := by
    change ((L N).at t).jac * atParam N t=0
    rw [← hJ t N]
    exact hp' t ht.1
  have hh := hXYZ t
  refine ⟨⟨(hUpper _).antisymm hR,hF⟩,(hq' t ht.2.1).1,(hq' t ht.2.1).2,?_,?_⟩
  · intro i
    rw [hh.1,Pi.add_apply,Pi.smul_apply,hx,smul_zero,add_zero]
  · intro i
    rw [hh.2.1,Pi.add_apply,Pi.smul_apply,hy,smul_zero,add_zero]

#print axioms actual_fixed_anchor_record_conormal_arc143
#print axioms actual_fixed_anchor_conormal_open_join143
end
end RectangularH3.Projective
