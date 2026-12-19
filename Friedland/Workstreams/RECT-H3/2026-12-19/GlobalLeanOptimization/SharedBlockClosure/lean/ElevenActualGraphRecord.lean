import ElevenNormalizedChartGuard

namespace RectangularH3.ElevenCore
open Matrix MvPolynomial Module
noncomputable section
variable {B H K R : ℕ}

def literalChartCore (U : Fin 6 → Matrix (Fin B) (Fin H) ℂ)
    (V : Fin 6 → Matrix (Fin K) (Fin H) ℂ)
    (z : ChartIdx B K → ℂ)
    (F : Fin 8 → (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ)) : Prop :=
    ∃ (X : Fin 8 → Fin R → ℂ) (Y : Fin B → Fin R → ℂ)
      (Q : Matrix (Fin H) (Fin 8 × Fin B) ℂ)
      (L : Matrix (Fin R) (Fin 8 × Fin B) ℂ)
      (A : Matrix (Fin 8 × Fin B) (Fin H) ℂ),
        let M : Matrix (Fin 8 × Fin B) (Fin R) ℂ := fun i r => X i.1 r*Y i.2 r
        L*M=1 ∧ Q*M=0 ∧ Q*A=1 ∧
        (∀ i, (U i*Q*chartMark i).det≠0 ∧
          ((V i*Q*chartMark i)*(U i*Q*chartMark i)⁻¹)=graphM z i) ∧
        F=rowMapOfQ Q

theorem eleven_actual_graph_record {B H K R : ℕ} (hH : H≤4*B)
    (U : Fin 6 → Matrix (Fin B) (Fin H) ℂ)
    (V : Fin 6 → Matrix (Fin K) (Fin H) ℂ)
    (P : Fin 6 → Matrix (Fin H) (Fin B) ℂ)
    (T : Fin 6 → Matrix (Fin H) (Fin K) ℂ)
    (hUP : ∀ i, U i*P i=1)
    (hPT : ∀ i, P i*U i+T i*V i=1)
    (hDense : ∀ q : MvPolynomial (ChartIdx B K) ℂ, q≠0 →
      ∃ z ∈ SixActualGraphs (R:=Fin R) chartMark U V, eval z q≠0)
    (r : Fin 47 → Fin 3) (slot : Fin 47 → Fin 4 → Fin B)
    (hinj : ∀ k l i j, r k=r l → slot k i=slot l j → k=l ∧ i=j)
    (x : Fin 47 → Fin 11 → ℂ)
    (hx_self : ∀ k, x k ⟨8+(r k).val,by omega⟩=1)
    (hx_other : ∀ k s, s ≠ r k → x k ⟨8+s.val,by omega⟩=0)
    (p : MvPolynomial ((Fin 47 × Fin H) ⊕ ChartIdx B K) ℂ) (hp : p≠0) :
    ∃ z F, literalChartCore (R:=R) U V z F ∧
      ∃ (v : Fin 47 → Fin 4 → Fin B → ℂ)
        (G : Fin 3 → (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ))
        (S : Fin 3 → (Fin B → ℂ) →ₗ[ℂ] (Fin 8 → Fin B → ℂ)),
        (∀ s y, (∑ t : Fin 8, F t (S s y t))+G s y=0) ∧
        (∀ s, ∃ (J : Type) (A : Basis J ℂ (Fin B → ℂ)) (e : RowSlots r s ↪ J),
          (∀ v₀, A (e v₀)=v v₀.val.1 v₀.val.2) ∧
          (∀ j, ∃ coeff : Fin 8 → ℂ, S s (A j)=fun i => coeff i • A j) ∧
          LinearIndependent ℂ (fun j => (S s (A j),A j))) ∧
        eval (Sum.elim
          (fun j => elevenReserveMap F G (fun t => x j.1 t • ∑ i, v j.1 i) j.2) z) p≠0 := by
  exact eleven_graph_scalar_join r slot hinj x hx_self hx_other
    (literalChartCore (R:=R) U V) (exact_graph_core_open hH U V P T hUP hPT hDense) p hp

#print axioms eleven_actual_graph_record
end
end RectangularH3.ElevenCore
