import ResearchVerification.Friedland.SquareH2.PackedHeadCoreGlue
import ResearchVerification.Friedland.SquareH2.TorusLocalTransport

/-! Retained torus local proof: one base border, three residual rows,
and the coordinate-mark core quotient. The concrete products and
transport identities remain explicit hypotheses. -/
namespace ResearchVerification.Friedland.SquareH2.TorusQuotientGlue
open Matrix
open HeadCoreFiniteKernel (F localVec split_row restricted_row_zero)
open PackedHeadCoreGlue (border zeroBorder)
open scoped BigOperators
variable {s h b c l t f : ℕ}

def borderScale (d : Fin h → Fin (b+c) → F) (i : Fin h) (j : Fin b) : F :=
  d i ((finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)) (.inl j))

def coreScale (d : Fin h → Fin (b+c) → F) (i : Fin h) (j : Fin c) : F :=
  d i ((finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)) (.inr j))

def quotientStack (R : Matrix (Fin t) (Fin c) F)
    (d : Fin h → Fin (b+c) → F) (free : Fin f → Fin c)
    (choose : Fin f → Fin h × Fin t) : Matrix (Fin f) (Fin f) F :=
  fun i j => R (choose i).2 (free j) * coreScale d (choose i).1 (free j)

private theorem left_zero {n k : ℕ} (L : Matrix (Fin n) (Fin k) F)
    (M : Matrix (Fin k) (Fin n) F) (H : L*M=1)
    (v : Fin n → F) (hv : M.mulVec v=0) : v=0 := by
  have hh := congrArg L.mulVec hv
  rw [Matrix.mulVec_mulVec,H,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  exact hh

theorem local_zero (C : Matrix (Fin s) (Fin c) F)
    (A0 : Matrix (Fin l) (Fin (b+c)) F)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) F)
    (u : Fin h → Fin l → F) (d : Fin h → Fin (b+c) → F)
    (hu : ∀ i j,u i j ≠ 0) (hd : ∀ i j,d i j ≠ 0)
    (htransport : ∀ i j k,A i j k=u i j*A0 j k*d i k)
    (o : Fin b → Fin l) (V : Matrix (Fin b) (Fin b) F)
    (Q : Matrix (Fin t) (Fin l) F) (R : Matrix (Fin t) (Fin c) F)
    (hV : V*border A0 o=1) (hQ : Q*A0=zeroBorder (b:=b) R)
    (free : Fin f → Fin c) (hfree : Function.Injective free)
    (hmarks : ∀ j : Fin c,j ∉ Set.range free →
      ∃ i : Fin s,∀ k : Fin c,C i k=if k=j then 1 else 0)
    (choose : Fin f → Fin h × Fin t) (W : Matrix (Fin f) (Fin f) F)
    (hW : W*quotientStack R d free choose=1)
    (v : Fin c → F) (z : Fin h → Fin b → F)
    (hc : C.mulVec v=0)
    (ha : ∀ i,(A i).mulVec (localVec v (z i))=0) :
    v=0 ∧ ∀ i,z i=0 := by
  classical
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  have hbase (i : Fin h) :
      A0.mulVec (localVec (fun j => coreScale d i j*v j)
        (fun j => borderScale d i j*z i j))=0 := by
    have hh := TorusLocalTransport.scaled_kernel A0 (A i) (u i) (d i)
      (hu i) (htransport i) (localVec v (z i)) (ha i)
    have he : (fun j => d i j*localVec v (z i) j)=
        localVec (fun j => coreScale d i j*v j)
          (fun j => borderScale d i j*z i j) := by
      funext j
      obtain ⟨k,rfl⟩ := (finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).surjective j
      rcases k with k|k <;> simp [localVec,coreScale,borderScale]
    rw [he] at hh
    exact hh
  have hvan (j : Fin c) (hj : j ∉ Set.range free) : v j=0 := by
    obtain ⟨i,hi⟩ := hmarks j hj
    have hh := congrFun hc i
    simpa [Matrix.mulVec,dotProduct,hi,ite_mul] using hh
  have hr (i : Fin h) : R.mulVec (fun j => coreScale d i j*v j)=0 := by
    have hh := congrArg Q.mulVec (hbase i)
    rw [Matrix.mulVec_mulVec,hQ,Matrix.mulVec_zero] at hh
    funext j
    have H := congrFun hh j
    rw [split_row] at H
    simpa [zeroBorder,Matrix.mulVec,dotProduct] using H
  have hs : (quotientStack R d free choose).mulVec (fun j => v (free j))=0 := by
    funext i
    have hh := restricted_row_zero R free hfree (choose i).2
      (fun j => coreScale d (choose i).1 j*v j)
      (congrFun (hr (choose i).1) (choose i).2)
      (fun j hj => by rw [hvan j hj,mul_zero,mul_zero])
    change (∑ j : Fin f,
      (R (choose i).2 (free j)*coreScale d (choose i).1 (free j))*v (free j))=0
    simpa only [mul_assoc] using hh
  have hf := left_zero W (quotientStack R d free choose) hW _ hs
  have hv : v=0 := by
    funext j
    by_cases hj : j ∈ Set.range free
    · obtain ⟨i,rfl⟩ := hj
      exact congrFun hf i
    · exact hvan j hj
  refine ⟨hv,?_⟩
  intro i
  have hB : (border A0 o).mulVec (fun j => borderScale d i j*z i j)=0 := by
    funext j
    have H := congrFun (hbase i) (o j)
    rw [split_row,hv] at H
    simpa [border,Matrix.mulVec,dotProduct] using H
  have hz := left_zero V (border A0 o) hV _ hB
  funext j
  exact (mul_eq_zero.mp (congrFun hz j)).resolve_left (hd i _)

#print axioms local_zero
end ResearchVerification.Friedland.SquareH2.TorusQuotientGlue
