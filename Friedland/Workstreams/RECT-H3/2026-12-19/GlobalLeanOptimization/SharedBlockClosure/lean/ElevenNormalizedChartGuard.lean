import ElevenCoreFirstFour
import ElevenGraphScalarJoin
import ElevenCoreSixDominance

namespace RectangularH3.ElevenCore
open Matrix MvPolynomial RectangularH3.Contact
noncomputable section
variable {B H K : ℕ}
abbrev ChartIdx (B K : ℕ) := Fin 6 × Fin K × Fin B
def graphM (z : ChartIdx B K → ℂ) (i : Fin 6) :
    Matrix (Fin K) (Fin B) ℂ := fun p q => z (i,p,q)

def joinFour (N : Fin 6 → Matrix (Fin H) (Fin B) ℂ) :
    Matrix (Fin H) (Fin 4 × Fin B) ℂ := fun p q => N ⟨q.1.val,by omega⟩ p q.2

theorem joinFour_surj_iff (N : Fin 6 → Matrix (Fin H) (Fin B) ℂ) :
    Function.Surjective (joinFour N).mulVec ↔
    Function.Surjective (fun u : Fin 4 → (Fin B → ℂ) => ∑ i : Fin 4,
      (N ⟨i.val,by omega⟩).mulVec (u i)) := by
  constructor
  · intro hh y
    obtain ⟨v,hv⟩ := hh y
    refine ⟨fun i j => v (i,j),?_⟩
    funext p
    simpa [joinFour, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
      using congrFun hv p
  · intro hh y
    obtain ⟨v,hv⟩ := hh y
    refine ⟨fun i => v i.1 i.2,?_⟩
    funext p
    simpa [joinFour, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
      using congrFun hv p

theorem joinFour_transport (N M : Fin 6 → Matrix (Fin H) (Fin B) ℂ)
    (C : Fin 6 → Matrix (Fin B) (Fin B) ℂ)
    (hC : ∀ i, IsUnit (C i).det) (hM : ∀ i, M i=N i*C i) :
    Function.Surjective (joinFour M).mulVec ↔
    Function.Surjective (joinFour N).mulVec := by
  rw [joinFour_surj_iff,joinFour_surj_iff]
  constructor
  · intro h y
    obtain ⟨u,hu⟩ := h y
    refine ⟨fun i => (C ⟨i.val,by omega⟩).mulVec (u i),?_⟩
    simpa only [hM,Matrix.mulVec_mulVec] using hu
  · intro h y
    obtain ⟨u,hu⟩ := h y
    refine ⟨fun i => ((C ⟨i.val,by omega⟩)⁻¹).mulVec (u i),?_⟩
    have hcancel (i : Fin 4) :
        (C ⟨i.val,by omega⟩).mulVec (((C ⟨i.val,by omega⟩)⁻¹).mulVec (u i))=u i := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hC _), Matrix.one_mulVec]
    simpa only [hM,←Matrix.mulVec_mulVec,hcancel] using hu

/-- Genuine Laurent-free rank guard in the six graph coordinates. -/
theorem normalized_chart_first_four (hH : H≤4*B)
    (U : Fin 6 → Matrix (Fin B) (Fin H) ℂ)
    (V : Fin 6 → Matrix (Fin K) (Fin H) ℂ)
    (P : Fin 6 → Matrix (Fin H) (Fin B) ℂ)
    (T : Fin 6 → Matrix (Fin H) (Fin K) ℂ)
    (hUP : ∀ i, U i*P i=1)
    (hPT : ∀ i, P i*U i+T i*V i=1) :
    Generic (fun z : ChartIdx B K → ℂ =>
      Function.Surjective (joinFour (fun i => P i+T i*graphM z i)).mulVec) := by
  classical
  let L : Matrix (Fin H) (Fin 4 × Fin B) (MvPolynomial (ChartIdx B K) ℂ) :=
    fun p q => MvPolynomial.C (P ⟨q.1.val,by omega⟩ p q.2) +
      ∑ k : Fin K, MvPolynomial.C (T ⟨q.1.val,by omega⟩ p k) *
        X ((⟨q.1.val,by omega⟩ : Fin 6),k,q.2)
  have hEval (z : ChartIdx B K → ℂ) : L.map (eval z)=
      joinFour (fun i => P i+T i*graphM z i) := by
    ext p q
    change eval z (L p q) = _
    simp [L,joinFour,graphM,Matrix.mul_apply,Matrix.add_apply]
  obtain ⟨w,hw,hpivot,_⟩ := eleven_six_guard_first_four hH U
    (fun i => ⟨P i,hUP i⟩) (1 : MvPolynomial (CoreRecordVariable B H) ℂ) one_ne_zero
  let A := coreRecordRows w
  let C := fun i => U i*A i
  let z : ChartIdx B K → ℂ := fun j =>
     (V j.1*A j.1*(C j.1)⁻¹) j.2.1 j.2.2
  have hC (i : Fin 6) : IsUnit (C i).det := isUnit_iff_ne_zero.mpr (hpivot i)
  have hN (i : Fin 6) : A i=(P i+T i*graphM z i)*C i := by
    change A i=(P i+T i*(V i*A i*(C i)⁻¹))*C i
    rw [Matrix.add_mul, Matrix.mul_assoc (T i), Matrix.mul_assoc (V i*A i),
        Matrix.nonsing_inv_mul _ (hC i), Matrix.mul_one]
    change A i=P i*(U i*A i)+T i*(V i*A i)
    rw [←Matrix.mul_assoc (P i) (U i) (A i), ←Matrix.mul_assoc (T i) (V i) (A i), ←Matrix.add_mul, hPT, Matrix.one_mul]
  have hw' : Function.Surjective (joinFour A).mulVec := by
    convert hw using 2
    ext p q
    change w (⟨q.1.val,by omega⟩,p,q.2)=eval w (X (⟨q.1.val,by omega⟩,p,q.2))
    rw [eval_X]
  obtain ⟨g,hg,hgg⟩ := generic_surjective L
    ⟨z,by rw [hEval]; exact (joinFour_transport _ _ C hC hN).mp hw'⟩
  refine ⟨g,hg,fun z hz => ?_⟩
  exact (show Function.Surjective (L.map (eval z)).mulVec from hgg z hz) |> fun hs => by
    rw [hEval] at hs
    exact hs

#print axioms normalized_chart_first_four
end
end RectangularH3.ElevenCore

namespace RectangularH3.ElevenCore
open Matrix MvPolynomial RectangularH3.Contact
noncomputable section
variable {B H K R : ℕ}

def chartMark (i : Fin 6) : Matrix (Fin 8 × Fin B) (Fin B) ℂ :=
    fun r p => if r.1.val=i.val ∧ r.2=p then 1 else 0

def rowMapOfQ (Q : Matrix (Fin H) (Fin 8 × Fin B) ℂ) (i : Fin 8) :
    (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ) :=
    (Matrix.of fun p j => Q p (i,j)).mulVecLin

set_option maxHeartbeats 700000 in
theorem rowMap_first (Q : Matrix (Fin H) (Fin 8 × Fin B) ℂ) (i : Fin 6) :
    rowMapOfQ Q ⟨i.val,by omega⟩ = (Q*chartMark i).mulVecLin := by
  unfold rowMapOfQ
  congr 1
  ext p j
  symm
  rw [Matrix.mul_apply,Finset.sum_eq_single (⟨i.val,by omega⟩,j)]
  · simp [chartMark]
  · intro b _ hb
    have ne : ¬ (b.1.val=i.val ∧ b.2=j) := by
      intro he
      exact hb (Prod.ext (Fin.ext he.1) he.2)
    simp [chartMark,ne]
  · simp

theorem exact_graph_core_open (hH : H≤4*B)
    (U : Fin 6 → Matrix (Fin B) (Fin H) ℂ)
    (V : Fin 6 → Matrix (Fin K) (Fin H) ℂ)
    (P : Fin 6 → Matrix (Fin H) (Fin B) ℂ)
    (T : Fin 6 → Matrix (Fin H) (Fin K) ℂ)
    (hUP : ∀ i, U i*P i=1)
    (hPT : ∀ i, P i*U i+T i*V i=1)
    (hDense : ∀ q : MvPolynomial (ChartIdx B K) ℂ, q≠0 →
      ∃ z ∈ SixActualGraphs (R:=Fin R) chartMark U V, eval z q≠0)
    (q : MvPolynomial (ChartIdx B K) ℂ) (hq : q≠0) :
    ∃ (z : ChartIdx B K → ℂ) (F : Fin 8 → (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ)),
      (∃ (X : Fin 8 → Fin R → ℂ) (Y : Fin B → Fin R → ℂ)
          (Q : Matrix (Fin H) (Fin 8 × Fin B) ℂ)
          (L : Matrix (Fin R) (Fin 8 × Fin B) ℂ)
          (A : Matrix (Fin 8 × Fin B) (Fin H) ℂ),
        let M : Matrix (Fin 8 × Fin B) (Fin R) ℂ := fun i r => X i.1 r*Y i.2 r
        L*M=1 ∧ Q*M=0 ∧ Q*A=1 ∧
        (∀ i, (U i*Q*chartMark i).det≠0 ∧
          ((V i*Q*chartMark i)*(U i*Q*chartMark i)⁻¹)=graphM z i) ∧
        F=rowMapOfQ Q) ∧
       (⨆ i : Fin 4, (F (fourCoreRow i)).range)=⊤ ∧ eval z q≠0 := by
  classical
  obtain ⟨g,hg,hopen⟩ := normalized_chart_first_four hH U V P T hUP hPT
  obtain ⟨z,hz,hqg⟩ := hDense (q*g) (mul_ne_zero hq hg)
  rw [map_mul,mul_ne_zero_iff] at hqg
  obtain ⟨X,Y,Q,L,A,hL,hQ,hA,hz⟩ := hz
  let N (i : Fin 6) := Q*chartMark i
  let C (i : Fin 6) := U i*N i
  have hp (i : Fin 6) : IsUnit (C i).det := isUnit_iff_ne_zero.mpr (by simpa only [C,N,Matrix.mul_assoc] using (hz i).1)
  have he (i : Fin 6) : V i*N i*(C i)⁻¹=graphM z i := by
    ext p j
    simpa only [N,C,Matrix.mul_assoc,graphM] using (hz i).2 p j
  have hN (i : Fin 6) : N i=(P i+T i*graphM z i)*C i := by
    rw [←he i,Matrix.add_mul,Matrix.mul_assoc (T i),
      Matrix.mul_assoc (V i*N i),Matrix.nonsing_inv_mul _ (hp i),Matrix.mul_one]
    change N i=P i*(U i*N i)+T i*(V i*N i)
    rw [← Matrix.mul_assoc (P i) (U i) (N i), ← Matrix.mul_assoc (T i) (V i) (N i),
      ←Matrix.add_mul,hPT,Matrix.one_mul]
  have hs := (joinFour_surj_iff N).mp
    ((joinFour_transport _ _ C hp hN).mpr (hopen z hqg.2))
  refine ⟨z,rowMapOfQ Q,⟨X,Y,Q,L,A,hL,hQ,hA,?_,rfl⟩,?_,hqg.1⟩
  · intro i
    exact ⟨(hz i).1,by simpa only [N,C,Matrix.mul_assoc] using he i⟩
  · rw [← fourRowSum_range,LinearMap.range_eq_top]
    intro y
    obtain ⟨u,hu⟩ := hs y
    refine ⟨u,?_⟩
    have hrow (i : Fin 4) : rowMapOfQ Q (fourCoreRow i)=
        (N ⟨i.val,by omega⟩).mulVecLin :=
      rowMap_first Q ⟨i.val,by omega⟩
    simpa [fourRowSum, hrow, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Matrix.mulVecLin_apply] using hu

#print axioms exact_graph_core_open
end
end RectangularH3.ElevenCore
