import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Matrix.ColumnRowPartitioned
import SharedSpineSchubertCount
import SharedSpineSchubertEliminateLight1159
import Mathlib.Data.Fintype.Perm
import SharedSpineSchubertGraph
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import SharedSpineSchubertProjection
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.SharedSpine
open Matrix MvPolynomial

abbrev SchubertVars (I H P R U V W : Type) :=
  (P × H) ⊕ (I × ((U × R) ⊕ ((W × V) ⊕ ((R ⊕ V) × (R ⊕ V)))))

def nestedFrameChart
    {K E H P R U V W : Type} [Semiring K]
    [Fintype H] [Fintype P] [Fintype R] [Fintype U] [Fintype V]
    [DecidableEq H] [DecidableEq P] [DecidableEq R] [DecidableEq U] [DecidableEq V]
    (eH : H ⊕ P ≃ E) (eS : R ⊕ U ≃ H) (eV : V ⊕ W ≃ U ⊕ P)
    (a : Matrix P H K) (b : Matrix U R K) (c : Matrix W V K)
    (d : Matrix (R ⊕ V) (R ⊕ V) K) : Matrix E (R ⊕ V) K :=
  let A : Matrix (H ⊕ P) (H ⊕ P) K := fromBlocks 1 0 a 1
  let B : Matrix ((R ⊕ U) ⊕ P) ((R ⊕ U) ⊕ P) K := fromBlocks (fromBlocks 1 0 b 1) 0 0 1
  let C : Matrix (R ⊕ (U ⊕ P)) (R ⊕ V) K :=
    fromBlocks 1 0 0 ((fromRows 1 c).submatrix eV.symm id)
  (A.submatrix eH.symm id) *
    (B.submatrix (Equiv.sumCongr eS (Equiv.refl P)).symm id) *
    (C.submatrix (Equiv.sumAssoc R U P) id) * d

noncomputable def nestedFramePolynomial
    {K I E H P R U V W : Type} [CommSemiring K]
    [Fintype H] [Fintype P] [Fintype R] [Fintype U] [Fintype V]
    [DecidableEq H] [DecidableEq P] [DecidableEq R] [DecidableEq U] [DecidableEq V]
    (eH : H ⊕ P ≃ E) (eS : I → R ⊕ U ≃ H) (eV : I → V ⊕ W ≃ U ⊕ P)
    (i : I) : Matrix E (R ⊕ V) (MvPolynomial (SchubertVars I H P R U V W) K) :=
  nestedFrameChart eH (eS i) (eV i)
    (Matrix.of fun p h => X (Sum.inl (p,h)))
    (Matrix.of fun u r => X (Sum.inr (i,Sum.inl (u,r))))
    (Matrix.of fun w v => X (Sum.inr (i,Sum.inr (Sum.inl (w,v)))))
    (Matrix.of fun x y => X (Sum.inr (i,Sum.inr (Sum.inr (x,y)))))

theorem nestedFramePolynomial_eval
    {K I E H P R U V W : Type} [CommSemiring K]
    [Fintype H] [Fintype P] [Fintype R] [Fintype U] [Fintype V]
    [DecidableEq H] [DecidableEq P] [DecidableEq R] [DecidableEq U] [DecidableEq V]
    (eH : H ⊕ P ≃ E) (eS : I → R ⊕ U ≃ H) (eV : I → V ⊕ W ≃ U ⊕ P)
    (i : I) (x : SchubertVars I H P R U V W → K) :
    (nestedFramePolynomial eH eS eV i).map (eval x) =
    nestedFrameChart eH (eS i) (eV i)
      (Matrix.of fun p h => x (Sum.inl (p,h)))
      (Matrix.of fun u r => x (Sum.inr (i,Sum.inl (u,r))))
      (Matrix.of fun w v => x (Sum.inr (i,Sum.inr (Sum.inl (w,v)))))
      (Matrix.of fun x' y => x (Sum.inr (i,Sum.inr (Sum.inr (x',y))))) := by
  unfold nestedFramePolynomial nestedFrameChart
  rw [Matrix.map_mul (f:=eval x), Matrix.map_mul (f:=eval x), Matrix.map_mul (f:=eval x)]
  have hX {A B : Type} (f : A → B → SchubertVars I H P R U V W) :
      (Matrix.of (fun a b => (X (f a b) : MvPolynomial (SchubertVars I H P R U V W) K))).map (eval x) =
        Matrix.of (fun a b => x (f a b)) := by
    ext a b
    exact eval_X (f a b)
  simp [← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.fromRows_map, hX]
#print axioms nestedFramePolynomial_eval
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Matrix MvPolynomial

abbrev SchubertCharts (I E H P R U V W : Type) :=
  (H ⊕ P ≃ E) × (I → R ⊕ U ≃ H) × (I → V ⊕ W ≃ U ⊕ P)

theorem nested_frame_chart_obstruction
    {K I E H P R U V W : Type} [Field K]
    [Fintype I] [Fintype E] [Fintype H] [Fintype P] [Fintype R] [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq H] [DecidableEq P] [DecidableEq R] [DecidableEq U] [DecidableEq V]
    (hE : Fintype.card E = Fintype.card H + Fintype.card P)
    (hH : Fintype.card H = Fintype.card R + Fintype.card U)
    (hQ : Fintype.card U + Fintype.card P = Fintype.card V + Fintype.card W)
    (h : Fintype.card H * Fintype.card P < Fintype.card I * Fintype.card R * (Fintype.card P - Fintype.card V)) :
    ∃ Q : MvPolynomial (I × E × (R ⊕ V)) K, Q ≠ 0 ∧
      ∀ (z : SchubertCharts I E H P R U V W) (x : SchubertVars I H P R U V W → K),
        eval (fun t => nestedFrameChart z.1 (z.2.1 t.1) (z.2.2 t.1)
          (Matrix.of fun p h => x (Sum.inl (p,h)))
          (Matrix.of fun u r => x (Sum.inr (t.1,Sum.inl (u,r))))
          (Matrix.of fun w v => x (Sum.inr (t.1,Sum.inr (Sum.inl (w,v)))))
          (Matrix.of fun x' y => x (Sum.inr (t.1,Sum.inr (Sum.inr (x',y))))) t.2.1 t.2.2) Q = 0 := by
  classical
  let k := Fintype.card I
  let n := Fintype.card E
  let m := Fintype.card H
  let p := Fintype.card P
  let r := Fintype.card R
  let u := Fintype.card U
  let v := Fintype.card V
  let w := Fintype.card W
  change n=m+p at hE
  change m=r+u at hH
  change u+p=v+w at hQ
  let s := p-v
  change m*p<k*r*s at h
  have hl : v ≤ p := by
    by_contra hh
    have hz : s = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hh))
    rw [hz,Nat.mul_zero] at h
    exact Nat.not_lt_zero _ h
  have hsub : v+s=p := Nat.add_sub_of_le hl
  have hp : n-m=p := by omega
  have hw : n-(r+v)=w := by omega
  have hu : m-r=u := by omega
  have hv : r+v-r=v := by omega
  have hrm : r ≤ m := by rw [hH]; exact Nat.le_add_right r u
  have hrl : r ≤ r+v := by omega
  have hdim : n+r=m+(r+v)+s := by omega
  have ht := schubert_frame_chart_lt (E:=n) (H:=m) (L:=r+v) (r:=r) (s:=s) (k:=k)
    hrm hrl hdim (by rwa [hp])
  rw [hp,hw,hu,hv] at ht
  have hcard : Fintype.card (SchubertVars I H P R U V W) < Fintype.card (I × E × (R ⊕ V)) := by
    simp only [SchubertVars,Fintype.card_sum,Fintype.card_prod]
    change p*m+k*(u*r+(w*v+(r+v)*(r+v))) < k*(n*(r+v))
    simpa only [Nat.mul_comm,Nat.add_assoc,Nat.mul_assoc,Nat.mul_left_comm] using ht
  let G (z : SchubertCharts I E H P R U V W) (t : I × E × (R ⊕ V)) :
      MvPolynomial (SchubertVars I H P R U V W) K :=
    nestedFramePolynomial z.1 z.2.1 z.2.2 t.1 t.2.1 t.2.2
  obtain ⟨Q,hQ0,hvan⟩ := finite_polynomial_images_proper_monomial_count (fun _ => hcard) G
  refine ⟨Q,hQ0,?_⟩
  intro z x
  simpa only [G, ← Matrix.map_apply, nestedFramePolynomial_eval] using hvan z x
#print axioms nested_frame_chart_obstruction
end RectangularH3.SharedSpine


namespace RectangularH3.SharedSpine
open Matrix Module Function

theorem submodule_has_full_frame
    {K M N : Type} [Field K] [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (S : Submodule K (M → K)) (hS : finrank K S = Fintype.card N) :
    ∃ A : Matrix M N K, Injective A.mulVec ∧ LinearMap.range A.mulVecLin = S := by
  classical
  let b := (finBasisOfFinrankEq K S hS).reindex (Fintype.equivFin N).symm
  let A : Matrix M N K := of fun i j => (b j).val i
  have hcol : A.col = S.subtype ∘ b := rfl
  have hli : LinearIndependent K A.col := by
    rw [hcol]
    exact b.linearIndependent.map' _ (Submodule.ker_subtype S)
  refine ⟨A, Matrix.mulVec_injective_iff.mpr hli,?_⟩
  rw [Matrix.range_mulVecLin,hcol, Set.range_comp, ← Submodule.map_span, b.span_eq,
    Submodule.map_top,Submodule.range_subtype]

theorem submodule_has_graph_chart
    {K M N P : Type} [Field K] [Fintype M] [Fintype N] [Fintype P]
    [DecidableEq M] [DecidableEq N]
    (S : Submodule K (M → K)) (hS : finrank K S = Fintype.card N)
    (h : Fintype.card M = Fintype.card N + Fintype.card P) :
    ∃ (e : N ⊕ P ≃ M) (B : Matrix P N K),
      LinearMap.range (((fromRows 1 B).submatrix e.symm id).mulVecLin) = S := by
  obtain ⟨A, hA, hr⟩ := submodule_has_full_frame S hS
  obtain ⟨e,B,D,hD,he⟩ := exists_graph_frame A hA h
  refine ⟨e,B,?_⟩
  rw [← hr, he, Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr hD))]

#print axioms submodule_has_graph_chart
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Matrix Function Module LinearEquiv

theorem quotient_chart_zero_lift
    {K R C L W : Type} [Field K] [Fintype R] [Fintype C] [Fintype L] [Fintype W]
    [DecidableEq R] [DecidableEq C] [DecidableEq L]
    (Q : Submodule K ((R → K) × (C → K)))
    (hQ : ∀ r : R → K, (r,0) ∈ Q)
    (hr : finrank K Q = Fintype.card R + Fintype.card L)
    (hc : Fintype.card C = Fintype.card L + Fintype.card W) :
    ∃ (e : L ⊕ W ≃ C) (B : Matrix W L K),
      (LinearMap.range ((fromBlocks (1 : Matrix R R K) 0 0
        ((fromRows (1 : Matrix L L K) B).submatrix e.symm id)).mulVecLin)).map
        (sumArrowLequivProdArrow R C K K).toLinearMap = Q := by
  let P := Q.map (LinearMap.snd K (R → K) (C → K))
  have hp : finrank K P = Fintype.card L := by
    change finrank K (Q.map (LinearMap.snd K _ _)) = _
    rw [projected_plane_finrank Q hQ,hr,Module.finrank_pi,Nat.add_sub_cancel_left]
  obtain ⟨e,B,hB⟩ := submodule_has_graph_chart P hp hc
  let G := (fromRows (1 : Matrix L L K) B).submatrix e.symm id
  let A := fromBlocks (1 : Matrix R R K) (0 : Matrix R L K) (0 : Matrix C R K) G
  let E := sumArrowLequivProdArrow R C K K
  have ha (x : R ⊕ L → K) : E (A.mulVec x) = (x ∘ Sum.inl,G.mulVec (x ∘ Sum.inr)) := by
    change E ((fromBlocks (1 : Matrix R R K) 0 0 G).mulVec x) = _
    rw [fromBlocks_mulVec]
    simp [E]
    rfl
  refine ⟨e,B,?_⟩
  change (LinearMap.range A.mulVecLin).map E.toLinearMap = Q
  have hprod : Q = (⊤ : Submodule K (R → K)).prod P := product_of_contains_first Q hQ
  rw [hprod]
  rw [← hB]
  ext z
  rcases z with ⟨u,v⟩
  constructor
  · rintro ⟨y,⟨x,rfl⟩,hy⟩
    change E (A.mulVec x) = (u,v) at hy
    rw [ha] at hy
    exact ⟨Submodule.mem_top, ⟨x ∘ Sum.inr, congrArg Prod.snd hy⟩⟩
  · rintro ⟨_,⟨w,hw⟩⟩
    refine ⟨A.mulVec (Sum.elim u w), ⟨Sum.elim u w,rfl⟩,?_⟩
    change E (A.mulVec (Sum.elim u w)) = (u,v)
    rw [ha]
    exact Prod.ext rfl hw
#print axioms quotient_chart_zero_lift
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Matrix Function Module

def chartShear {K N P : Type} [Ring K] [DecidableEq N] [DecidableEq P]
    (B : Matrix P N K) : Matrix (N ⊕ P) (N ⊕ P) K :=
  fromBlocks 1 0 B 1

theorem chartShear_mul_neg {K N P : Type} [Ring K]
    [Fintype N] [Fintype P] [DecidableEq N] [DecidableEq P] (B : Matrix P N K) :
    chartShear B * chartShear (-B) = 1 := by
  simp [chartShear,fromBlocks_multiply, fromBlocks_one]

noncomputable def chartShearEquiv {K M N P : Type} [Field K] [Fintype M] [Fintype N] [Fintype P]
    [DecidableEq N] [DecidableEq P] (e : N ⊕ P ≃ M) (B : Matrix P N K) :
    ((N ⊕ P) → K) ≃ₗ[K] (M → K) :=
  (LinearEquiv.ofBijective (chartShear B).mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr
        (isUnit_iff_exists_inv.mpr ⟨chartShear (-B),chartShear_mul_neg B⟩),
     Matrix.mulVec_surjective_iff_isUnit.mpr
        (isUnit_iff_exists_inv.mpr ⟨chartShear (-B),chartShear_mul_neg B⟩)⟩).trans
    (LinearEquiv.funCongrLeft K K e.symm)

theorem chartShearEquiv_inl {K M N P : Type} [Field K]
    [Fintype M] [Fintype N] [Fintype P] [DecidableEq N] [DecidableEq P]
    (e : N ⊕ P ≃ M) (B : Matrix P N K) (x : N → K) :
    chartShearEquiv e B (Sum.elim x 0) = ((fromRows 1 B).submatrix e.symm id).mulVec x := by
  funext i
  change (chartShear B).mulVec (Sum.elim x 0) (e.symm i) =
    ((fromRows 1 B).submatrix e.symm id).mulVec x i
  rw [show Sum.elim x 0 = Sum.elim x (0 : P → K) from rfl, chartShear,fromBlocks_mulVec]
  simp only [Matrix.mulVec, Matrix.submatrix_apply, id_eq]
  cases e.symm i with
  | inl j =>
      simp only [Sum.elim_inl, Function.comp_def, Matrix.zero_mulVec, add_zero]
      change (1 : Matrix N N K).mulVec x j = (1 : Matrix N N K).mulVec x j
      rfl
  | inr j =>
      change (B.mulVec x + (1 : Matrix P P K).mulVec 0) j = B.mulVec x j
      simp

#print axioms chartShearEquiv_inl
end RectangularH3.SharedSpine


namespace RectangularH3.SharedSpine
open Matrix LinearEquiv

noncomputable def shearNestedEquiv
    {K E H P R U : Type} [Field K] 
    (EH : ((H ⊕ P) → K) ≃ₗ[K] (E → K))
    (ES : ((R ⊕ U) → K) ≃ₗ[K] (H → K)) :
    ((R → K) × ((U ⊕ P) → K)) ≃ₗ[K] (E → K) :=
  (sumArrowLequivProdArrow R (U ⊕ P) K K).symm.trans
    ((LinearEquiv.funCongrLeft K K (Equiv.sumAssoc R U P)).trans
      ((sumArrowLequivProdArrow (R ⊕ U) P K K).trans
        ((ES.prodCongr (LinearEquiv.refl K (P → K))).trans
          ((sumArrowLequivProdArrow H P K K).symm.trans EH))))

theorem shearNestedEquiv_first {K E H P R U : Type} [Field K]
    (EH : ((H ⊕ P) → K) ≃ₗ[K] (E → K))
    (ES : ((R ⊕ U) → K) ≃ₗ[K] (H → K)) (r : R → K) :
    shearNestedEquiv EH ES (r,0) = EH (Sum.elim (ES (Sum.elim r 0)) 0) := by
  apply congrArg EH
  funext x
  cases x with
  | inl h =>
      change ES (fun k => Sum.elim r (0 : U ⊕ P → K) ((Equiv.sumAssoc R U P) (Sum.inl k))) h =
        ES (Sum.elim r 0) h
      have hh : (fun k => Sum.elim r (0 : U ⊕ P → K) ((Equiv.sumAssoc R U P) (Sum.inl k))) =
          Sum.elim r (0 : U → K) := by
        funext k
        cases k <;> rfl
      rw [hh]
  | inr p => rfl

#print axioms shearNestedEquiv_first
end RectangularH3.SharedSpine


namespace RectangularH3.SharedSpine
open Matrix Module Function LinearEquiv

noncomputable def frontGraphMap
    {K E H P : Type} [Field K]
    (EH : ((H ⊕ P) → K) ≃ₗ[K] (E → K)) : (H → K) →ₗ[K] (E → K) :=
  (EH.toLinearMap.comp (sumArrowLequivProdArrow H P K K).symm.toLinearMap).comp
    (LinearMap.inl K (H → K) (P → K))

theorem frontGraphMap_apply
    {K E H P : Type} [Field K]
    (EH : ((H ⊕ P) → K) ≃ₗ[K] (E → K)) (x : H → K) :
    frontGraphMap EH x = EH (Sum.elim x 0) := rfl

theorem frontGraphMap_injective
    {K E H P : Type} [Field K] (EH : ((H ⊕ P) → K) ≃ₗ[K] (E → K)) :
    Injective (frontGraphMap EH) := by
  intro x y hxy
  rw [frontGraphMap_apply, frontGraphMap_apply] at hxy
  exact funext fun i => congrFun (EH.injective hxy) (Sum.inl i)

theorem chartShearEquiv_front_range
    {K M N P : Type} [Field K] [Fintype M] [Fintype N] [Fintype P]
    [DecidableEq N] [DecidableEq P] (e : N ⊕ P ≃ M) (B : Matrix P N K) :
    LinearMap.range (frontGraphMap (chartShearEquiv e B)) =
      LinearMap.range ((fromRows 1 B).submatrix e.symm id).mulVecLin := by
  congr 1
  apply LinearMap.ext
  intro u
  exact (frontGraphMap_apply _ u).trans (chartShearEquiv_inl e B u)

theorem common_chart_contains_first
    {K I E H P R U : Type} [Field K]
    [Fintype E] [Fintype H] [Fintype P] [Fintype R] [Fintype U]
    [DecidableEq E] [DecidableEq H] [DecidableEq P] [DecidableEq R] [DecidableEq U]
    (G : Submodule K (E → K)) (V S : I → Submodule K (E → K))
    (hG : finrank K G = Fintype.card H)
    (hS : ∀ i, finrank K (S i) = Fintype.card R)
    (hSG : ∀ i, S i ≤ G) (hSV : ∀ i, S i ≤ V i)
    (hE : Fintype.card E = Fintype.card H + Fintype.card P)
    (hH : Fintype.card H = Fintype.card R + Fintype.card U) :
    ∃ (eH : H ⊕ P ≃ E) (a : Matrix P H K) (eS : I → R ⊕ U ≃ H) (b : I → Matrix U R K),
      ∀ i (r : R → K),
        shearNestedEquiv (chartShearEquiv eH a) (chartShearEquiv (eS i) (b i)) (r,0) ∈ V i := by
  classical
  obtain ⟨eH,a,hA⟩ := submodule_has_graph_chart G hG hE
  let EH := chartShearEquiv eH a
  let F := frontGraphMap EH
  have hF : LinearMap.range F = G := (chartShearEquiv_front_range eH a).trans hA
  let W (i : I) := (S i).comap F
  have hW (i : I) : finrank K (W i) = Fintype.card R := by
    have he : (W i).map F = S i := Submodule.map_comap_eq_of_le (by rw [hF]; exact hSG i)
    rw [← hS i,← he]
    exact (Submodule.equivMapOfInjective _ (frontGraphMap_injective EH) _).finrank_eq
  choose eS b hBS using fun i => submodule_has_graph_chart (W i) (hW i) hH
  refine ⟨eH,a,eS,b,?_⟩
  intro i r
  let ES := chartShearEquiv (eS i) (b i)
  have hES : LinearMap.range (frontGraphMap ES) = W i :=
    (chartShearEquiv_front_range (eS i) (b i)).trans (hBS i)
  have hmem : frontGraphMap ES r ∈ W i := hES ▸ LinearMap.mem_range_self _ _
  apply hSV i
  rw [shearNestedEquiv_first, ← frontGraphMap_apply, ← frontGraphMap_apply]
  exact hmem

#print axioms common_chart_contains_first
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Matrix LinearEquiv

theorem chartShearEquiv_apply
    {K M N P : Type} [Field K] [Fintype M] [Fintype N] [Fintype P]
    [DecidableEq N] [DecidableEq P] (e : N ⊕ P ≃ M) (B : Matrix P N K) (x : N ⊕ P → K) :
    chartShearEquiv e B x = ((chartShear B).submatrix e.symm id).mulVec x := rfl

theorem nestedFrameChart_mulVec {K E H P R U V W : Type} [Field K]
    [Fintype E] [Fintype H] [Fintype P] [Fintype R] [Fintype U] [Fintype V]
    [DecidableEq H] [DecidableEq P] [DecidableEq R] [DecidableEq U] [DecidableEq V]
    (eH : H ⊕ P ≃ E) (eS : R ⊕ U ≃ H) (eV : V ⊕ W ≃ U ⊕ P)
    (a : Matrix P H K) (b : Matrix U R K) (c : Matrix W V K)
    (d : Matrix (R ⊕ V) (R ⊕ V) K) (x : R ⊕ V → K) :
    let C : Matrix (R ⊕ (U ⊕ P)) (R ⊕ V) K :=
      fromBlocks 1 0 0 ((fromRows 1 c).submatrix eV.symm id)
    (nestedFrameChart eH eS eV a b c d).mulVec x =
      shearNestedEquiv (chartShearEquiv eH a) (chartShearEquiv eS b)
        (sumArrowLequivProdArrow R (U ⊕ P) K K (C.mulVec (d.mulVec x))) := by
  let C : Matrix (R ⊕ (U ⊕ P)) (R ⊕ V) K :=
    fromBlocks 1 0 0 ((fromRows 1 c).submatrix eV.symm id)
  let A := (chartShear a).submatrix eH.symm id
  let B : Matrix ((R ⊕ U) ⊕ P) ((R ⊕ U) ⊕ P) K :=
    fromBlocks (chartShear b) 0 0 1
  let e := Equiv.sumCongr eS (Equiv.refl P)
  let σ := Equiv.sumAssoc R U P
  let y := C.mulVec (d.mulVec x)
  change ((A * B.submatrix e.symm id * C.submatrix σ id) * d).mulVec x = _
  simp only [← Matrix.mulVec_mulVec]
  have hc : (C.submatrix σ id).mulVec (d.mulVec x) = y ∘ σ := rfl
  rw [hc]
  have hb : (B.submatrix e.symm id).mulVec (y ∘ σ) =
      Sum.elim (chartShearEquiv eS b (fun i => y (σ (Sum.inl i))))
        (fun p => y (Sum.inr (Sum.inr p))) := by
    funext i
    change B.mulVec (y ∘ σ) (e.symm i) = _
    dsimp [B]
    rw [fromBlocks_mulVec]
    cases i with
    | inl j =>
        change ((chartShear b).mulVec (fun i => y (σ (Sum.inl i))) +
          (0 : Matrix (R ⊕ U) P K).mulVec (fun p => y (σ (Sum.inr p)))) (eS.symm j) =
          chartShearEquiv eS b (fun i => y (σ (Sum.inl i))) j
        rw [Matrix.zero_mulVec,add_zero,chartShearEquiv_apply]
        rfl
    | inr j =>
        change ((0 : Matrix P (R ⊕ U) K).mulVec (fun i => y (σ (Sum.inl i))) +
          (1 : Matrix P P K).mulVec (fun p => y (σ (Sum.inr p)))) j =
          y (Sum.inr (Sum.inr j))
        rw [Matrix.zero_mulVec,Matrix.one_mulVec,zero_add]
        rfl
  rw [hb, ← chartShearEquiv_apply]
  simp only [shearNestedEquiv,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

#print axioms nestedFrameChart_mulVec
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Module Function

theorem exists_exact_dim_subspace_below {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {U : Submodule K M} {r : ℕ} (h : r ≤ finrank K U) :
    ∃ S : Submodule K M, S ≤ U ∧ finrank K S = r := by
  obtain ⟨b,hb⟩ := exists_linearIndependent_of_le_finrank h
  let c := U.subtype ∘ b
  have hc : LinearIndependent K c := hb.map' _ (Submodule.ker_subtype U)
  refine ⟨Submodule.span K (Set.range c), Submodule.span_le.mpr ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (b i).property
  · have he := linearIndependent_iff_card_eq_finrank_span.mp hc
    simpa [Set.finrank] using he.symm
#print axioms exists_exact_dim_subspace_below
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Matrix

theorem matrix_factors_of_range_le
    {K M N J : Type} [Field K] [Fintype N] [Fintype J] [DecidableEq N] [DecidableEq J]
    (A : Matrix M J K) (B : Matrix M N K)
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    ∃ D : Matrix N J K, A = B * D := by
  classical
  have hj (j : J) : A.col j ∈ LinearMap.range B.mulVecLin := h
    ⟨Pi.single j 1, by exact Matrix.mulVec_single_one _ _⟩
  choose v hv using hj
  let D : Matrix N J K := of (fun n j => v j n)
  refine ⟨D,?_⟩
  ext i j
  exact (congrFun (hv j) i).symm
#print axioms matrix_factors_of_range_le
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Matrix Module Function LinearEquiv

theorem simultaneous_nested_frame_cover
    {K I E H P R U V W : Type} [Field K]
    [Fintype I] [Fintype E] [Fintype H] [Fintype P] [Fintype R] [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq E] [DecidableEq H] [DecidableEq P] [DecidableEq R] [DecidableEq U]
    [DecidableEq V] [DecidableEq W]
    (A : I → Matrix E (R ⊕ V) K) (hA : ∀ i, Injective (A i).mulVec)
    (G : Submodule K (E → K)) (hG : finrank K G = Fintype.card H)
    (hI : ∀ i, Fintype.card R ≤ finrank K ((G ⊓ LinearMap.range (A i).mulVecLin) : Submodule K (E → K)))
    (hE : Fintype.card E = Fintype.card H + Fintype.card P)
    (hH : Fintype.card H = Fintype.card R + Fintype.card U)
    (hQ : Fintype.card U + Fintype.card P = Fintype.card V + Fintype.card W) :
    ∃ (eH : H ⊕ P ≃ E) (a : Matrix P H K) (eS : I → R ⊕ U ≃ H)
      (b : I → Matrix U R K) (eV : I → V ⊕ W ≃ U ⊕ P) (c : I → Matrix W V K)
      (d : I → Matrix (R ⊕ V) (R ⊕ V) K), ∀ i,
      A i = nestedFrameChart eH (eS i) (eV i) a (b i) (c i) (d i) := by
  classical
  choose S hS hSr using fun i => exists_exact_dim_subspace_below (hI i)
  obtain ⟨eH,a,eS,b,hleft⟩ := common_chart_contains_first G (fun i => LinearMap.range (A i).mulVecLin)
    S hG hSr (fun i => (hS i).trans inf_le_left) (fun i => (hS i).trans inf_le_right) hE hH
  let T (i : I) := shearNestedEquiv (chartShearEquiv eH a) (chartShearEquiv (eS i) (b i))
  let Q (i : I) := (LinearMap.range (A i).mulVecLin).comap (T i).toLinearMap
  have hr (i) : finrank K (Q i) = Fintype.card R + Fintype.card V := by
    have he : (Q i).map (T i).toLinearMap = LinearMap.range (A i).mulVecLin := by
      apply Submodule.map_comap_eq_of_le
      rw [LinearEquiv.range]
      exact le_top
    rw [← LinearEquiv.finrank_map_eq (T i) (Q i), he, LinearMap.finrank_range_of_inj (hA i),
      Module.finrank_pi, Fintype.card_sum]
  have hc : Fintype.card (U ⊕ P) = Fintype.card V + Fintype.card W := by
    rwa [Fintype.card_sum]
  choose eV c hV using fun i => quotient_chart_zero_lift (Q i) (hleft i) (hr i) hc
  have hf (i : I) : ∃ D : Matrix (R ⊕ V) (R ⊕ V) K,
      A i = nestedFrameChart eH (eS i) (eV i) a (b i) (c i) D := by
    let B := nestedFrameChart eH (eS i) (eV i) a (b i) (c i) 1
    let C : Matrix (R ⊕ (U ⊕ P)) (R ⊕ V) K := fromBlocks 1 0 0
      ((fromRows 1 (c i)).submatrix (eV i).symm id)
    let E₀ := sumArrowLequivProdArrow R (U ⊕ P) K K
    have hm : B.mulVecLin = (T i).toLinearMap.comp (E₀.toLinearMap.comp C.mulVecLin) := by
      apply LinearMap.ext
      intro x
      have hh := nestedFrameChart_mulVec eH (eS i) (eV i) a (b i) (c i) 1 x
      rw [Matrix.one_mulVec] at hh
      exact hh
    have hR : LinearMap.range B.mulVecLin = LinearMap.range (A i).mulVecLin := by
      rw [hm,LinearMap.range_comp,LinearMap.range_comp]
      change ( (LinearMap.range C.mulVecLin).map E₀.toLinearMap).map (T i).toLinearMap = _
      rw [hV i, Submodule.map_comap_eq_of_le]
      rw [LinearEquiv.range]
      exact le_top
    obtain ⟨D,hD⟩ := matrix_factors_of_range_le (A i) B hR.ge
    refine ⟨D, hD.trans ?_⟩
    simp [B,nestedFrameChart]
  choose d hd using hf
  exact ⟨eH,a,eS,b,eV,c,d,hd⟩

#print axioms simultaneous_nested_frame_cover
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Matrix Module MvPolynomial

theorem schubert_common_incidence_polynomial
    {K I E H P R U V W : Type} [Field K]
    [Fintype I] [Fintype E] [Fintype H] [Fintype P] [Fintype R] [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq E] [DecidableEq H] [DecidableEq P] [DecidableEq R] [DecidableEq U]
    [DecidableEq V] [DecidableEq W]
    (hE : Fintype.card E = Fintype.card H + Fintype.card P)
    (hH : Fintype.card H = Fintype.card R + Fintype.card U)
    (hQ : Fintype.card U + Fintype.card P = Fintype.card V + Fintype.card W)
    (h : Fintype.card H * Fintype.card P < Fintype.card I * Fintype.card R * (Fintype.card P - Fintype.card V)) :
    ∃ Q : MvPolynomial (I × E × (R ⊕ V)) K, Q ≠ 0 ∧
      ∀ (A : I → Matrix E (R ⊕ V) K), (∀ i, Function.Injective (A i).mulVec) →
      (∃ G : Submodule K (E → K), finrank K G = Fintype.card H ∧
           ∀ i, Fintype.card R ≤ finrank K ((G ⊓ LinearMap.range (A i).mulVecLin) : Submodule K (E → K))) →
      eval (fun t => A t.1 t.2.1 t.2.2) Q = 0 := by
  obtain ⟨Q,hne,hvan⟩ := nested_frame_chart_obstruction (K:=K) (I:=I) (R:=R) hE hH hQ h
  refine ⟨Q,hne,?_⟩
  rintro A hA ⟨G,hG,hI⟩
  obtain ⟨eH,a,eS,b,eV,c,d,he⟩ := simultaneous_nested_frame_cover A hA G hG hI hE hH hQ
  let x : SchubertVars I H P R U V W → K :=
    fun t => t.elim (fun u => a u.1 u.2)
      (fun q => q.2.elim (fun u => b q.1 u.1 u.2)
        (fun t' => t'.elim (fun u => c q.1 u.1 u.2) (fun u => d q.1 u.1 u.2)))
  have hx := hvan ⟨eH,eS,eV⟩ x
  have hfun :
      (fun t : I × E × (R ⊕ V) => A t.1 t.2.1 t.2.2) =
      (fun t => nestedFrameChart eH (eS t.1) (eV t.1) a (b t.1) (c t.1) (d t.1) t.2.1 t.2.2) := by
    funext t
    exact congrFun (congrFun (he t.1) t.2.1) t.2.2
  rw [hfun]
  exact hx
#print axioms nested_frame_chart_obstruction
#print axioms schubert_common_incidence_polynomial
end RectangularH3.SharedSpine
