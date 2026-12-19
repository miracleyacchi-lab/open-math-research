import SmallWideCoreNativeLiteral156
import SmallWideCoreIndexGraph156

namespace RectangularH3.FortyEight.SmallWide
open Matrix Polynomial Filter
open scoped Topology BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k : ℕ}

def markedMatrix156 {A : Type*} (M : Matrix (Out149 q) (PairIndex156 n p) A) (i : Fin p) :
    Matrix (Out149 q) (Col149 n) A := M.submatrix id (fun j => (i,j))

def markProjMatrix156 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ) (i : Fin p) :
    Matrix (Out149 q) (Out149 q) ℂ :=
  1 - markedMatrix156 (flatCore156 (seedCore156 D)) i * L i

def markedProject156 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ) (k : ℕ) (i : Fin p) :
    (Out149 q → ℂ) →ₗ[ℂ] (Out149 q → ℂ) :=
  if i.val < k then (markProjMatrix156 D L i).mulVecLin else 0

def actualGraph156 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ) (k : ℕ)
    (M : Matrix (Out149 q) (PairIndex156 n p) ℂ) :
    CoreArray154 n q p :=
  fun i j d => if i.val < k then
    ((markProjMatrix156 D L i * markedMatrix156 M i * (L i * markedMatrix156 M i).adjugate) d j) /
      (L i * markedMatrix156 M i).det else 0

def coreGraphImage156 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ) (k : ℕ) :
    Set (LinearMap.range (graphProject154 (n := n) (markedProject156 D L k))) :=
  {z | ∃ (M : Matrix (Out149 q) (PairIndex156 n p) ℂ)
      (x : Label149 R → Fin p → ℂ) (y : Label149 R → Col149 n → ℂ),
    let A : Matrix (PairIndex156 n p) (Label149 R) ℂ := Matrix.of fun ij l => x l ij.1 * y l ij.2
    M * A = 0 ∧ Function.Surjective M.mulVec ∧ Function.Surjective Aᵀ.mulVec ∧
    (∀ i : Fin p, i.val < k → (L i * markedMatrix156 M i).det ≠ 0) ∧
    z.val = actualGraph156 D L k M}

theorem core_graph_mem_range156 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ) (k : ℕ)
    (M : Matrix (Out149 q) (PairIndex156 n p) ℂ) :
    actualGraph156 D L k M ∈ LinearMap.range (graphProject154 (markedProject156 D L k)) := by
  classical
  refine ⟨fun i j d => (markedMatrix156 M i * (L i * markedMatrix156 M i).adjugate) d j /
    (L i * markedMatrix156 M i).det, ?_⟩
  funext i j d
  by_cases hi : i.val < k
  · simp only [graphProject154,LinearMap.coe_mk,AddHom.coe_mk,
      markedProject156,actualGraph156,if_pos hi,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
    rw [Matrix.mul_assoc,Matrix.mul_apply, div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [div_eq_mul_inv, mul_assoc]
  · simp [graphProject154,markedProject156,actualGraph156,hi]

theorem core_graph_arc156 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (hL : ∀ i : Fin p, i.val < k → L i * markedMatrix156 (flatCore156 (seedCore156 D)) i = 1)
    (hRad : LinearIndependent ℂ (literalRadial149 D))
    (hKer : LinearMap.ker (coreQuotient152 D) =
      Submodule.span ℂ (Set.range (literalRadial149 D)))
    (hSurj : Function.Surjective (coreQuotient152 D))
    (Q : coreVelocities154 D) :
    ∃ x : ℂ → CoreArray154 n q p,
      x 0 = 0 ∧
      (∀ i j d, HasDerivAt (fun t => x t i j d)
        ((graphDifferential154 D (markedProject156 D L k) Q).val i j d) 0) ∧
      (∀ᶠ t : ℂ in 𝓝[≠] 0, ∃ z ∈ coreGraphImage156 D L k, z.val = x t) := by
  classical
  obtain ⟨u,v,W,hW,hW',hB,hSr⟩ := core_native_literal156 D hRad hKer hSurj Q
  let x (t : ℂ) := actualGraph156 D L k (at153 t W)
  have hA (t : ℂ) (i : Fin p) :
      at153 t (markedMatrix156 W i) = markedMatrix156 (at153 t W) i := rfl
  have hB0 (i : Fin p) : atZero153 (markedMatrix156 W i) =
      markedMatrix156 (flatCore156 (seedCore156 D)) i := by
    rw [show atZero153 (markedMatrix156 W i) = markedMatrix156 (atZero153 W) i from rfl,hW]
  have hB1 (i : Fin p) : jet153 (markedMatrix156 W i) =
      markedMatrix156 (flatCore156 Q.val) i := by
    rw [show jet153 (markedMatrix156 W i) = markedMatrix156 (jet153 W) i from rfl,hW']
  have hSeed (i : Fin p) (hi : i.val < k) :
      L i * atZero153 (markedMatrix156 W i) = 1 := by rw [hB0,hL i hi]
  have hd (t : ℂ) (i : Fin p) : (coreGraphDenom156 (markedMatrix156 W i) (L i)).eval t =
      (L i * markedMatrix156 (at153 t W) i).det := by
    let f := Polynomial.evalRingHom t
    change f ((L i).map Polynomial.C * markedMatrix156 W i).det = _
    have hc : ((L i).map Polynomial.C).map f = L i := by ext a b; simp [f]
    rw [f.map_det]
    change (((L i).map Polynomial.C * markedMatrix156 W i).map f).det = _
    rw [Matrix.map_mul,hc]
    rfl
  have hn (t : ℂ) (i : Fin p) (j : Col149 n) (d : Out149 q) :
      (coreGraphNumer156 (markedMatrix156 W i) (L i) d j).eval t =
        (markProjMatrix156 D L i * markedMatrix156 (at153 t W) i *
          (L i * markedMatrix156 (at153 t W) i).adjugate) d j := by
    let f := Polynomial.evalRingHom t
    let P := markProjMatrix156 D L i
    let A := (L i).map Polynomial.C * markedMatrix156 W i
    have hc (j : Fin p) : ((L j).map Polynomial.C).map f = L j := by ext a b; simp [f]
    have hp : (P.map Polynomial.C).map f = P := by ext a b; simp [f]
    have ha : A.map f = L i * markedMatrix156 (at153 t W) i := by
      change (((L i).map Polynomial.C) * markedMatrix156 W i).map f = _
      rw [Matrix.map_mul,hc]; rfl
    have hadj : A.adjugate.map f = (L i * markedMatrix156 (at153 t W) i).adjugate := by
      change f.mapMatrix A.adjugate = _
      rw [f.map_adjugate]
      exact congrArg Matrix.adjugate ha
    have hm : (coreGraphNumer156 (markedMatrix156 W i) (L i)).map f =
        P * markedMatrix156 (at153 t W) i * (L i * markedMatrix156 (at153 t W) i).adjugate := by
      change (((1 - atZero153 (markedMatrix156 W i) * L i).map Polynomial.C) *
        markedMatrix156 W i * A.adjugate).map f = _
      rw [hB0,Matrix.map_mul,Matrix.map_mul,hadj]
      change (P.map Polynomial.C).map f * (markedMatrix156 W i).map f * _ = _
      rw [hp]; rfl
    exact congrFun (congrFun hm d) j
  refine ⟨x,?_,?_,?_⟩
  · funext i j d
    by_cases hi : i.val < k
    · have hP : markProjMatrix156 D L i * markedMatrix156 (atZero153 W) i = 0 := by
        unfold markProjMatrix156
        rw [hW,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hL i hi,Matrix.mul_one,sub_self]
      simp only [x,actualGraph156,if_pos hi,show at153 0 W = atZero153 W from rfl,
          hP,Matrix.zero_mul,Matrix.zero_apply,zero_div,Pi.zero_apply]
    · simp [x,actualGraph156,hi]
  · intro i j d
    change HasDerivAt (fun t => x t i j d) (markedProject156 D L k i (Q.val i j) d) 0
    by_cases hi : i.val < k
    · have hh := core_graph_chart_derivative156 (markedMatrix156 W i) (L i) (hSeed i hi) d j
      simp_rw [hd,hn,hB0,hB1] at hh
      simpa only [x,actualGraph156,if_pos hi,markedProject156,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.mul_apply,
        markProjMatrix156,markedMatrix156,flatCore156,Matrix.submatrix_apply,Matrix.of_apply,id_eq] using hh
    · simpa [x,actualGraph156,hi,markedProject156] using
        (hasDerivAt_const (x := (0 : ℂ)) (c := (0 : ℂ)))
  have hopen : ∀ᶠ t : ℂ in 𝓝 0, ∀ i : Fin p, i.val < k →
      (L i * markedMatrix156 (at153 t W) i).det ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : i.val < k
    · have hc : ContinuousAt (fun t : ℂ => (coreGraphDenom156 (markedMatrix156 W i) (L i)).eval t) 0 :=
        ((coreGraphDenom156 (markedMatrix156 W i) (L i)).hasDerivAt 0).continuousAt
      have h0 : (coreGraphDenom156 (markedMatrix156 W i) (L i)).eval 0 ≠ 0 := by
        rw [hd,show at153 0 W = atZero153 W from rfl,hW,hL i hi,Matrix.det_one]
        exact one_ne_zero
      filter_upwards [hc.eventually_ne h0] with t ht _
      rwa [hd] at ht
    · exact Filter.Eventually.of_forall fun _ hi' => (hi hi').elim
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hSr,hopen] with t ⟨hFs,hBs⟩ hLs
  let M := at153 t W
  let A : Matrix (PairIndex156 n p) (Label149 R) ℂ :=
    Matrix.of fun ij l => (D.x l ij.1 + t * u l ij.1) * (D.globalY l ij.2 + t * v l ij.2)
  have hAt : at153 t (radialCurve153 D.x u D.globalY v) = A := by
    ext ij l
    exact radialCurve_eval153 D.x u D.globalY v t ij l
  have hMA : M * A = 0 := by
    have he := congrArg (at153 t) hB
    change (W * radialCurve153 D.x u D.globalY v).map (Polynomial.evalRingHom t) =
      (0 : Matrix (Out149 q) (Label149 R) P153).map (Polynomial.evalRingHom t) at he
    rw [Matrix.map_mul,Matrix.map_zero _ (Polynomial.evalRingHom t).map_zero] at he
    rwa [← hAt]
  refine ⟨⟨x t,core_graph_mem_range156 D L k M⟩, ?_, rfl⟩
  exact ⟨M,fun l i => D.x l i+t*u l i,fun l j => D.globalY l j+t*v l j,
    hMA,hFs,by change Function.Surjective Aᵀ.mulVec; rwa [← hAt],hLs,rfl⟩

#print axioms core_graph_arc156
end
end RectangularH3.FortyEight.SmallWide
