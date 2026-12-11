import ResearchVerification.Friedland.SquareH2.TripleGroupedDetector
import ResearchVerification.Friedland.SquareH2.TripleThreeRadialGate
import ResearchVerification.Friedland.SquareH2.SatelliteOrderedPrefixAssembly
import ResearchVerification.Friedland.TensorBorderDuality

/-! From the actual overmarked triple tangent matrix to its residual
kernel and then to the outgoing groups. The remaining overmark
rank-witness hypothesis is explicit; this is not a postulate of the
triple corank theorem. The normalized first m marks and the extra
marks belong to the very same partial matrix. -/

namespace ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly

open Matrix MvPolynomial GroupedCollisionGlue TripleOwnConormal
open TripleMinrankOpen
open scoped BigOperators Classical

abbrev Arm (m : ℕ) := Fin 3 ⊕ (Fin m ⊕ Fin m)
abbrev Marks (m d : ℕ) := Fin m ⊕ Fin d
abbrev Col (m d E : ℕ) := (Marks m d × Arm m) ⊕ (Fin E × Fin 3)
abbrev Param (m d E : ℕ) := (Fin d × Arm m) ⊕ Points m E

variable {m d E : ℕ}

/-- The normalized m own points plus d arbitrary additional own
points, and E external radial pairs. Only the latter two families
are variables here. -/
noncomputable def ownX (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    Marks m d → Fin 3 → ℂ
  | .inl i => head s t i
  | .inr j => fun l => u (.inl (j,.inl l))

noncomputable def ownY (u : Param m d E → ℂ) : Marks m d → Fin m → ℂ
  | .inl i => EvenBorderWitness.unit i
  | .inr j => fun l => u (.inl (j,.inr (.inl l)))

noncomputable def ownZ (u : Param m d E → ℂ) : Marks m d → Fin m → ℂ
  | .inl i => EvenBorderWitness.unit i
  | .inr j => fun l => u (.inl (j,.inr (.inr l)))

def ext (u : Param m d E → ℂ) : Points m E → ℂ := u ∘ Sum.inr

/-- The complete literal partial tangent, with no outgoing points
included in this matrix. -/
noncomputable def «partial» (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    Matrix ((Fin 3 × Fin m × Fin m)) (Col m d E) ℂ := by
  classical
  exact fun q c => match c with
    | .inl c => tangent (ownX s t u) (ownY u) (ownZ u) q c
    | .inr (r,l) => if l=q.1 then ext u (r,.inl q.2.1)*ext u (r,.inr q.2.2) else 0


/-- Exact polynomial family for the same partial tangent. -/
noncomputable def poly (s t : Fin m → ℂ) :
    Matrix (Fin 3 × Fin m × Fin m) (Col m d E)
      (MvPolynomial (Param m d E) ℂ) := by
  classical
  let x : Marks m d → Fin 3 → MvPolynomial (Param m d E) ℂ :=
    fun p => match p with
    | .inl i => fun l => C (head s t i l)
    | .inr j => fun l => X (.inl (j,.inl l))
  let y : Marks m d → Fin m → MvPolynomial (Param m d E) ℂ :=
    fun p => match p with
    | .inl i => fun l => C (EvenBorderWitness.unit i l : ℂ)
    | .inr j => fun l => X (.inl (j,.inr (.inl l)))
  let z : Marks m d → Fin m → MvPolynomial (Param m d E) ℂ :=
    fun p => match p with
    | .inl i => fun l => C (EvenBorderWitness.unit i l : ℂ)
    | .inr j => fun l => X (.inl (j,.inr (.inr l)))
  exact fun q c => match c with
  | .inl (p,.inl l) => if l=q.1 then y p q.2.1*z p q.2.2 else 0
  | .inl (p,.inr (.inl j)) => if j=q.2.1 then x p q.1*z p q.2.2 else 0
  | .inl (p,.inr (.inr k)) => if k=q.2.2 then x p q.1*y p q.2.1 else 0
  | .inr (r,l) => if l=q.1 then X (.inr (r,.inl q.2.1))*X (.inr (r,.inr q.2.2)) else 0

theorem eval_poly (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    (poly s t).map (eval u)=«partial» s t u := by
  classical
  ext q c
  rcases c with ⟨p,l|j|k⟩|⟨r,l⟩
  · cases p <;> by_cases h : l=q.1 <;>
      simp [poly,«partial»,tangent,ownY,ownZ,Matrix.map_apply,h]
  · cases p <;> by_cases h : j=q.2.1 <;>
      simp [poly,«partial»,tangent,ownX,ownZ,Matrix.map_apply,h]
  · cases p <;> by_cases h : k=q.2.2 <;>
      simp [poly,«partial»,tangent,ownX,ownY,Matrix.map_apply,h]
  · by_cases h : l=q.1 <;> simp [poly,«partial»,ext,Matrix.map_apply,h]

abbrev Ker (s t : Fin m → ℂ) (u : Param m d E → ℂ) :=
  LinearMap.ker («partial» s t u).transpose.mulVecLin

/-- Each column is literally one evaluation of the corresponding
original arm. This identity also fixes the transpose convention. -/
theorem column_eval (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (F : Tensor (Fin m)) (c : Col m d E) :
    (∑ q,F q*«partial» s t u q c)=
      match c with
      | .inl (p,.inl l) => eval3 F (EvenBorderWitness.unit l) (ownY u p) (ownZ u p)
      | .inl (p,.inr (.inl j)) => eval3 F (ownX s t u p) (EvenBorderWitness.unit j) (ownZ u p)
      | .inl (p,.inr (.inr k)) => eval3 F (ownX s t u p) (ownY u p) (EvenBorderWitness.unit k)
      | .inr (r,l) => eval3 F (EvenBorderWitness.unit l)
          (fun i => ext u (r,.inl i)) (fun i => ext u (r,.inr i)) := by
  classical
  rcases c with ⟨p,l|j|k⟩|⟨r,l⟩
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : l=q.1 <;> simp [«partial»,tangent,EvenBorderWitness.unit,h,eq_comm] <;> ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : j=q.2.1 <;> simp [«partial»,tangent,EvenBorderWitness.unit,h,eq_comm] <;> ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : k=q.2.2 <;> simp [«partial»,tangent,EvenBorderWitness.unit,h,eq_comm] <;> ring
  · unfold eval3
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : l=q.1 <;> simp [«partial»,EvenBorderWitness.unit,h,eq_comm] <;> ring

theorem mem_of_tests (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (F : Tensor (Fin m))
    (hown : Conormal (ownX s t u) (ownY u) (ownZ u) F)
    (hrad : Radial (ext u) F) : F ∈ Ker s t u := by
  rw [LinearMap.mem_ker]
  funext c
  change (∑ q,«partial» s t u q c*F q)=0
  rw [show (∑ q,«partial» s t u q c*F q)=(∑ q,F q*«partial» s t u q c) by
    apply Finset.sum_congr rfl
    intro q _
    exact mul_comm _ _,column_eval]
  rcases c with ⟨p,l|j|k⟩|⟨r,l⟩
  · exact hown.1 p _
  · exact hown.2.1 p _
  · exact hown.2.2 p _
  · rw [EvenBorderWitness.eval_first]
    exact hrad r l

theorem tests_of_mem (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (F : Tensor (Fin m)) (h : F ∈ Ker s t u) :
    Conormal (ownX s t u) (ownY u) (ownZ u) F ∧ Radial (ext u) F := by
  have hz := LinearMap.mem_ker.mp h
  have H (c : Col m d E) : (∑ q,F q*«partial» s t u q c)=0 := by
    have hc := congrFun hz c
    simpa only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      Pi.zero_apply,mul_comm] using hc
  constructor
  · apply TensorBorderDuality.conormal_of_columns
    intro c
    exact H (.inl c)
  · intro r l
    have hc := H (.inr (r,l))
    rw [column_eval,EvenBorderWitness.eval_first] at hc
    exact hc

theorem normalized_of_mem (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (F : Tensor (Fin m)) (h : F ∈ Ker s t u) :
    Conditions s t F ∧ Radial (ext u) F := by
  obtain ⟨ho,hr⟩ := tests_of_mem s t u F h
  refine ⟨(TripleOwnConormal.conditions_iff s t F).mpr ?_,hr⟩
  exact ⟨fun i a => ho.1 (.inl i) a,
    fun i a => ho.2.1 (.inl i) a,fun i a => ho.2.2 (.inl i) a⟩

/-- The exact rank-nullity identity on the actual overmarked matrix. -/
theorem corank (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    Module.finrank ℂ (Ker s t u)+(«partial» s t u).rank=3*m*m := by
  have h := ((«partial» s t u).transpose.mulVecLin).finrank_range_add_finrank_ker
  change («partial» s t u).transpose.rank+Module.finrank ℂ (Ker s t u)=
    Module.finrank ℂ (Fin 3 × Fin m × Fin m → ℂ) at h
  rw [Matrix.rank_transpose,Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  omega

theorem capacity_of_rank (s t : Fin m → ℂ) (u : Param m d E → ℂ) (B S : ℕ)
    (h : 3*m*m-(3*B+S)≤(«partial» s t u).rank) :
    Module.finrank ℂ (Ker s t u)≤3*B+S := by
  have H := corank s t u
  omega

noncomputable def basis (s t : Fin m → ℂ) (u : Param m d E → ℂ) :=
  Module.finBasis ℂ (Ker s t u)

noncomputable def coeff (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    ProjectiveLinearRadial.Coeff (Fin (Module.finrank ℂ (Ker s t u))) (Fin m) (Fin m) 3 :=
  fun k l i j => (basis s t u k).val (l,i,j)

theorem value_basis (s t : Fin m → ℂ) (u : Param m d E → ℂ) (F : Ker s t u) :
    ProjectiveLinearRadial.value (coeff s t u) ((basis s t u).equivFun F)=
      fun l i j => F.val (l,i,j) := by
  classical
  let b := basis s t u
  have H := b.sum_equivFun F
  funext l i j
  have h := congrArg (fun X : Ker s t u => X.val (l,i,j)) H
  simpa only [ProjectiveLinearRadial.value,coeff,b,Submodule.coe_sum,
    Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h

noncomputable def dirs : TripleGroupedDetector.Directions :=
  fun i j => if i=j then 1 else 0

theorem dirs_injective (a : Fin 3 → ℂ) (ha : a≠0) :
    (fun l => ∑ k,a k*dirs k l)≠0 := by
  have H : (fun l => ∑ k,a k*dirs k l)=a := by
    funext l
    simp [dirs,mul_ite]
  rwa [H]

variable {O : Type} [Fintype O]

/-- Choose the outgoing pairs for the actual fixed residual kernel.
The three-component minrank bound is on that kernel itself. -/
theorem outgoing (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (g : O → ℕ) (G B S : ℕ)
    (hg : ∀ o,g o≤G)
    (hB : GroupedScheduleCapacity.outgoingCount g=B)
    (hS : GroupedScheduleCapacity.carry g=S)
    (hdim : Module.finrank ℂ (Ker s t u)≤3*B+S)
    (hmin : ∀ F : Tensor (Fin m),F∈Ker s t u → F≠0 →
      ∀ a : Fin 3 → ℂ,a≠0 → 2*G+1≤(contraction F a).rank) :
    ∃ y z : ∀ o,Fin (g o) → Fin m → ℂ,
      ∀ F : Tensor (Fin m),F∈Ker s t u →
        (∀ o,TripleGroupZPivot.Incident
          (TripleGroupedDetector.transform (fun l i j => F (l,i,j)) dirs)
          (y o) (z o)) → F=0 := by
  classical
  let K := Fin (Module.finrank ℂ (Ker s t u))
  have hcard : Fintype.card K≤3*B+S := by
    simpa only [K,Fintype.card_fin] using hdim
  obtain ⟨Q,hQ,hgood⟩ := TripleGroupedDetector.grouped_open
    (coeff s t u) g (fun _ => dirs) (fun _ a ha => dirs_injective a ha)
    G B S hg hB hS hcard
  have hex : ∃ w : (Σ o,Fin (g o) × (Fin m ⊕ Fin m)) → ℂ,eval w Q≠0 := by
    by_contra! H
    apply hQ
    apply MvPolynomial.funext
    intro w
    rw [H w,map_zero]
  obtain ⟨w,hw⟩ := hex
  let y (o : O) (j : Fin (g o)) (l : Fin m) := w ⟨o,j,.inl l⟩
  let z (o : O) (j : Fin (g o)) (l : Fin m) := w ⟨o,j,.inr l⟩
  have he : (fun q : Σ o,Fin (g o) × (Fin m ⊕ Fin m) =>
      TripleGroupChartCover.actual (y q.1) (z q.1) q.2)=w := by
    funext q
    rcases q with ⟨o,j,l|l⟩ <;> rfl
  refine ⟨y,z,?_⟩
  intro F hF hi
  by_contra hn
  let F₀ : Ker s t u := ⟨F,hF⟩
  let f : K → ℂ := (basis s t u).equivFun F₀
  have hvalue : ProjectiveLinearRadial.value (coeff s t u) f=
      fun l i j => F (l,i,j) := value_basis s t u F₀
  have hrank (a : Fin 3 → ℂ) (ha : a≠0) :
      2*G+1≤(MultiRadialSelection.combination
        (ProjectiveLinearRadial.value (coeff s t u) f) a).rank := by
    rw [hvalue,show MultiRadialSelection.combination (fun l i j => F (l,i,j)) a=
      (contraction F a).transpose from rfl,Matrix.rank_transpose]
    exact hmin F hF hn a ha
  have hzero := hgood y z (by rw [he]; exact hw) f hrank (by simpa only [hvalue] using hi)
  have hz : F₀=0 := (basis s t u).equivFun.injective (by
    change f=(basis s t u).equivFun 0
    simpa only [map_zero] using hzero)
  exact hn (congrArg (fun X : Ker s t u => X.val) hz)

/-- The previously proved normalized minrank gate and a rank
witness of the actual overmarked partial matrix coexist on one
polynomial specialization. The still-needed witness is hRank,
not an unspecified compatibility between local matrices. -/
theorem detector (s t : Fin m → ℂ) (hgood : TripleUnmarkedCharts.Good s t)
    (hm : 3≤m) (g : O → ℕ) (G B S H : ℕ)
    (hg : ∀ o,g o≤G)
    (hB : GroupedScheduleCapacity.outgoingCount g=B)
    (hS : GroupedScheduleCapacity.carry g=S)
    (hRank : ∃ u : Param m d E → ℂ,
      3*m*m-(3*B+S)≤(«partial» s t u).rank)
    (hH : 0<H) (hHm : H≤m-1) (hneed : 2*G≤H)
    (htotal : 3*m+2≤m+d+E)
    (hgate : H*(2*m-H)≤m+d+E ∨ TripleLowRankCover.budget m H≤2*(d+E) ∨
      (4*m-4≤m+d+E ∧ TripleLowRankCover.budget m H≤3*(d+E))) :
    ∃ (u : Param m d E → ℂ) (y z : ∀ o,Fin (g o) → Fin m → ℂ),
      ∀ F : Tensor (Fin m),Conormal (ownX s t u) (ownY u) (ownZ u) F →
        Radial (ext u) F →
        (∀ o,TripleGroupZPivot.Incident
          (TripleGroupedDetector.transform (fun l i j => F (l,i,j)) dirs)
          (y o) (z o)) → F=0 := by
  classical
  -- Count the additional own marks as radial pairs for the minrank
  -- test. Their long arms remain in the partial matrix for rank.
  let e : Fin (d+E) ≃ Fin d ⊕ Fin E := finSumFinEquiv.symm
  let proj (q : Points m (d+E)) : Param m d E :=
    match e q.1,q.2 with
    | .inl j,.inl l => .inl (j,.inr (.inl l))
    | .inl j,.inr l => .inl (j,.inr (.inr l))
    | .inr j,l => .inr (j,l)
  let lift (w : Points m (d+E) → ℂ) : Param m d E → ℂ :=
    fun q => match q with
    | .inl (_, .inl _) => 0
    | .inl (j,.inr (.inl l)) => w (e.symm (.inl j),.inl l)
    | .inl (j,.inr (.inr l)) => w (e.symm (.inl j),.inr l)
    | .inr (j,l) => w (e.symm (.inr j),l)
  have hLift (w : Points m (d+E) → ℂ) : lift w ∘ proj=w := by
    funext q
    rcases q with ⟨j,l⟩
    have h (p : Fin d ⊕ Fin E) (hp : e j=p) : e.symm p=j := by
      rw [← hp,Equiv.symm_apply_apply]
    rcases l with l|l <;> cases he : e j <;>
      simp [lift,proj,Function.comp_apply,he,h _ he]
  obtain ⟨u₀,hu₀⟩ := hRank
  obtain ⟨A,hA,hA'⟩ := SatelliteOrderedPrefixAssembly.local_rank_open
    (poly s t) u₀ (3*m*m-(3*B+S)) (by rwa [eval_poly])
  obtain ⟨P,hP,hP'⟩ := TripleThreeRadialGate.rank_open_of_gate (E:=d+E)
    s t hgood hm hH hHm (by omega) (by simpa only [Nat.add_assoc] using hgate)
  let Q := rename proj P
  have hQ : Q≠0 := by
    intro hz
    apply hP
    apply MvPolynomial.funext
    intro w
    have h := congrArg (eval (lift w)) hz
    simpa only [Q,eval_rename,hLift,map_zero] using h
  have hex : ∃ u : Param m d E → ℂ,eval u (A*Q)≠0 := by
    by_contra! H'
    apply mul_ne_zero hA hQ
    apply MvPolynomial.funext
    intro u
    rw [H' u,map_zero]
  obtain ⟨u,hu⟩ := hex
  rw [map_mul] at hu
  have hdim := capacity_of_rank s t u B S (by
    have h := hA' u (left_ne_zero_of_mul hu)
    rwa [eval_poly] at h)
  have hPval : eval (u ∘ proj) P≠0 := by
    have h := right_ne_zero_of_mul hu
    simpa only [Q,eval_rename] using h
  have hmin (F : Tensor (Fin m)) (hF : F∈Ker s t u) (hn : F≠0)
      (a : Fin 3 → ℂ) (ha : a≠0) : 2*G+1≤(contraction F a).rank := by
    obtain ⟨hc,_⟩ := normalized_of_mem s t u F hF
    obtain ⟨ho,hr⟩ := tests_of_mem s t u F hF
    have hrad : Radial (u ∘ proj) F := by
      intro r l
      cases he : e r with
      | inl j =>
        have h := ho.1 (.inr j) (EvenBorderWitness.unit l)
        rw [EvenBorderWitness.eval_first] at h
        simpa [proj,he,ownY,ownZ,Function.comp_apply] using h
      | inr j => simpa [proj,he,ext,Function.comp_apply] using hr j l
    have hh := hP' (u ∘ proj) hPval F hc hrad hn a ha
    omega
  obtain ⟨y,z,hkill⟩ := outgoing s t u g G B S hg hB hS hdim hmin
  exact ⟨u,y,z,fun F ho hr hi => hkill F (mem_of_tests s t u F ho hr) hi⟩

/-- If there are no outgoing labels and the actual partial rank is
full, no minrank premise is needed. -/
theorem terminal (s t : Fin m → ℂ) (u : Param m d E → ℂ)
    (hRank : 3*m*m≤(«partial» s t u).rank)
    (F : Tensor (Fin m))
    (ho : Conormal (ownX s t u) (ownY u) (ownZ u) F)
    (hr : Radial (ext u) F) : F=0 := by
  have hc := corank s t u
  have hd : Module.finrank ℂ (Ker s t u)=0 := by omega
  let : Subsingleton (Ker s t u) := Module.finrank_zero_iff.mp hd
  let f : Ker s t u := ⟨F,mem_of_tests s t u F ho hr⟩
  exact congrArg (fun X : Ker s t u => X.val) (Subsingleton.elim f 0)

/-- Arithmetic consequence of the paper's overmark rank formula.
Its geometric proof is deliberately not assumed implicitly. -/
theorem rank_target (a m k B S : ℕ)
    (hk : k+B≤SquareWidthAnchors.expected a m)
    (hc : 3*(m*m-SquareWidthAnchors.expected a m)≤k*(2*m-2)+S)
    (hr : SquareWidthAnchors.expected a m≤m*m) :
    3*m*m-(3*B+S)≤
      min (3*m*m) (k*(2*m+1)+3*(SquareWidthAnchors.expected a m-B-k)) := by
  let r := SquareWidthAnchors.expected a m
  change k+B≤r at hk
  change 3*(m*m-r)≤k*(2*m-2)+S at hc
  change r≤m*m at hr
  have h₁ : r-B-k+B+k=r := by omega
  by_cases hm : m=0
  · subst m
    simp
  have h₂ : k*(2*m-2)+3*k=k*(2*m+1) := by
    calc
      _ = k*(2*m-2+3) := by ring
      _ = _ := by rw [show 2*m-2+3=2*m+1 by omega]
  have h₃ : m*m-r+r=m*m := Nat.sub_add_cancel hr
  have h₄ : 3*(m*m-r)+3*r=3*(m*m) := by rw [← Nat.mul_add,h₃]
  apply le_min (Nat.sub_le _ _)
  change 3*m*m-(3*B+S)≤k*(2*m+1)+3*(r-B-k)
  omega

#print axioms corank
#print axioms outgoing
#print axioms detector
#print axioms rank_target

end ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly
