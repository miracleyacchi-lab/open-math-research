import Target
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
namespace RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

variable {K : Type*} [CommRing K] {I : Type*} {b : ℕ}

/-- Literal pair columns, in the order H⊗B. -/
def pairMatrix1302 (t : I→K) (y : I→Fin b→K) :
    Matrix (Fin 2×Fin b) I K := fun h i=>(if h.1=0 then 1 else t i)*y i h.2

abbrev PencilRoster1302 (b k : ℕ) := Fin (k+2) ⊕ (Fin (b-k-1)×Fin 2)

def extraAxis1302 {b k : ℕ} (h : k<b) (i : Fin (b-k-1)) : Fin b :=
  ⟨k+1+i.val,by omega⟩

theorem extraAxis_inj1302 {b k : ℕ} (h : k<b) :
    Function.Injective (extraAxis1302 h) := by
  intro i j he
  have h' : k+1+i.val=k+1+j.val := congrArg Fin.val he
  exact Fin.ext (by omega)

def pencilSlopeNat1302 {b k : ℕ} : PencilRoster1302 b k→ℕ :=
  Sum.elim (fun i=>i.val) (fun q=>k+2+2*q.1.val+q.2.val)

def pencilSlope1302 {b k : ℕ} (i : PencilRoster1302 b k) : ℂ :=
  (pencilSlopeNat1302 i : ℕ)

theorem pencilSlope_inj1302 {b k : ℕ} :
    Function.Injective (pencilSlope1302 (b:=b) (k:=k)) := by
  intro i j hh
  have h' : pencilSlopeNat1302 i=pencilSlopeNat1302 j := Nat.cast_injective hh
  rcases i with i|⟨i,l⟩ <;> rcases j with j|⟨j,m⟩
  · exact congrArg Sum.inl (Fin.ext h')
  · change i.val=k+2+2*j.val+m.val at h'
    omega
  · change k+2+2*i.val+l.val=j.val at h'
    omega
  · change k+2+2*i.val+l.val=k+2+2*j.val+m.val at h'
    have hij : i=j := Fin.ext (by omega)
    subst j
    have hlm : l=m := Fin.ext (by omega)
    simp [hlm]

def pencilY1302 {b k : ℕ} (h : k<b) (i : PencilRoster1302 b k) (j : Fin b) : ℂ :=
  Sum.elim (fun i=>if j.val≤k then (pencilSlope1302 (Sum.inl i : PencilRoster1302 b k))^j.val else 0)
    (fun q=>if j=extraAxis1302 h q.1 then 1 else 0) i

-- On the original power columns, every ordinary component is a moment.
theorem base_core_moment1302 {b k : ℕ} (h : k<b)
    (z : PencilRoster1302 b k→ℂ) (a : Fin 2) (j : Fin b) (hj : j.val≤k) :
    (pairMatrix1302 pencilSlope1302 (pencilY1302 h) *ᵥ z) (a,j) =
      ∑ i : Fin (k+2), (pencilSlope1302 (Sum.inl i : PencilRoster1302 b k))^(j.val+a.val) * z (.inl i) := by
  classical
  change (∑ i : PencilRoster1302 b k,
    ((if a=0 then 1 else pencilSlope1302 i)*pencilY1302 h i j)*z i)=_
  rw [Fintype.sum_sum_type]
  have hz : (∑ i : Fin (b-k-1)×Fin 2,
      ((if a=0 then 1 else pencilSlope1302 (.inr i))*pencilY1302 h (.inr i) j)*z (.inr i))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hn : j≠extraAxis1302 h i.1 := by
      intro hz
      have hh : j.val=k+1+i.1.val := congrArg Fin.val hz
      omega
    simp [pencilY1302,hn]
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases a <;> (simp [pencilY1302,hj,pow_succ]; try ring_nf; simp)

-- At each extra coordinate there are exactly two original marks.
theorem base_extra_moment1302 {b k : ℕ} (h : k<b)
    (z : PencilRoster1302 b k→ℂ) (a : Fin 2) (j : Fin (b-k-1)) :
    (pairMatrix1302 pencilSlope1302 (pencilY1302 h) *ᵥ z) (a,extraAxis1302 h j) =
      ∑ l : Fin 2, (if a=0 then 1 else pencilSlope1302 (.inr (j,l)))*z (.inr (j,l)) := by
  classical
  change (∑ i : PencilRoster1302 b k,
    ((if a=0 then 1 else pencilSlope1302 i)*pencilY1302 h i (extraAxis1302 h j))*z i)=_
  rw [Fintype.sum_sum_type]
  have hz : (∑ i : Fin (k+2),
      ((if a=0 then 1 else pencilSlope1302 (Sum.inl i : PencilRoster1302 b k))*
        pencilY1302 h (.inl i) (extraAxis1302 h j))*z (.inl i))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hh : ¬ (extraAxis1302 h j).val≤k := by
      change ¬ k+1+j.val≤k
      omega
    simp [pencilY1302,hh]
  rw [hz,zero_add,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · apply Finset.sum_congr rfl
    intro l _
    simp [pencilY1302]
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro l _
    have hn : extraAxis1302 h j≠extraAxis1302 h i :=
      fun hh=>hi ((extraAxis_inj1302 h hh).symm)
    simp [pencilY1302,hn]
  · simp

theorem base_pencil_pair_injective1302 {b k : ℕ} (h : k<b) :
    Function.Injective (pairMatrix1302 pencilSlope1302 (pencilY1302 h)).mulVec := by
  classical
  intro z w he
  have hz : pairMatrix1302 pencilSlope1302 (pencilY1302 h) *ᵥ (z-w)=0 := by
    rw [Matrix.mulVec_sub,he,sub_self]
  let v := z-w
  have h0 : ∀ p, v p=0 := by
    let slopes : Fin (k+2)→ℂ := fun i=>pencilSlope1302 (Sum.inl i : PencilRoster1302 b k)
    have hinj : Function.Injective slopes := by
      intro i j hh
      exact Sum.inl.inj (pencilSlope_inj1302 hh)
    have hvdet : (Matrix.vandermonde slopes).transpose.det≠0 := by
      rw [Matrix.det_transpose,Matrix.det_vandermonde_ne_zero_iff]
      exact hinj
    have hmom : (Matrix.vandermonde slopes).transpose *ᵥ (fun i=>v (.inl i))=0 := by
      funext m
      change (∑ i : Fin (k+2), slopes i^m.val*v (.inl i))=0
      by_cases hm : m.val≤k
      · let j : Fin b := ⟨m.val,by omega⟩
        have he' := congrFun hz ((0:Fin 2),j)
        rw [base_core_moment1302 h v (0:Fin 2) j hm] at he'
        simpa [v,slopes,j] using he'
      · let j : Fin b := ⟨k,by omega⟩
        have hv : m.val=k+1 := by omega
        have he' := congrFun hz ((1:Fin 2),j)
        rw [base_core_moment1302 h v (1:Fin 2) j (by rfl : j.val≤k)] at he'
        simpa [v,slopes,j,hv] using he'
    have hc : (fun i=>v (Sum.inl i))=(0:Fin (k+2)→ℂ) :=
      Matrix.mulVec_injective_of_det_ne_zero hvdet (by simpa using hmom)
    intro p
    rcases p with p|⟨j,l⟩
    · exact congrFun hc p
    · have hA := congrFun hz ((0:Fin 2),extraAxis1302 h j)
      have hB := congrFun hz ((1:Fin 2),extraAxis1302 h j)
      rw [base_extra_moment1302 h v (0:Fin 2) j] at hA
      rw [base_extra_moment1302 h v (1:Fin 2) j] at hB
      simp [Fin.sum_univ_two] at hA hB
      have hne : pencilSlope1302 (Sum.inr (j,0) : PencilRoster1302 b k)≠
          pencilSlope1302 (Sum.inr (j,1) : PencilRoster1302 b k) :=
        fun hh=>by have := pencilSlope_inj1302 hh; injection this with hp; have := congrArg Prod.snd hp; norm_num at this
      have hV : v (.inr (j,0))=0 := by
        apply (mul_eq_zero.mp (show
          (pencilSlope1302 (.inr (j,0))-pencilSlope1302 (.inr (j,1)))*v (.inr (j,0))=0 by
            dsimp [v] at *
            linear_combination hB-pencilSlope1302 (.inr (j,1))*hA)).resolve_left (sub_ne_zero.mpr hne)
      have hW : v (.inr (j,1))=0 := by
        rw [hV,zero_add] at hA
        exact hA
      fin_cases l
      · exact hV
      · exact hW
  funext p
  exact sub_eq_zero.mp (h0 p)

#print axioms pencilSlope_inj1302
#print axioms base_pencil_pair_injective1302
end
end RectangularH3.Four.V24
