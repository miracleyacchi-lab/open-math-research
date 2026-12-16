import PacketOverflowVectors

namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {n k l m f : ℕ}

/-- Selected non-anchor coefficients from a shared F section. The block
for each evaluation slot names actual incoming third-axis coefficients. -/
def filledCoeff
    (R : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (W : Fin m → ℂ)
    (anchor : Fin m → Fin m) (trace : Fin f ↪ Fin m × Fin m)
    (i : Fin f) (j : Fin k) (p : Fin m) : ℂ :=
  if (trace i).1=p then
    anchored R W (anchor p) (Pi.single j 1 : Fin k → ℂ) (trace i).2 else 0

theorem anchored_sum
    (R : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (W : Fin m → ℂ) (a j : Fin m)
    (x : Fin k → ℂ) :
    ∑ i, anchored R W a (Pi.single i 1 : Fin k → ℂ) j * x i =
      anchored R W a x j := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : Fin k → ℂ) := by
    funext j
    simp [Pi.single_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hx]
  have xh (i : Fin k) : (∑ j, x j • (Pi.single j 1 : Fin k → ℂ)) i=x i := by rw [← hx]
  simp only [xh,anchored,map_sum,map_smul,Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,
    smul_eq_mul,div_eq_mul_inv, Finset.sum_mul,sub_mul,Finset.sum_sub_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

theorem filled_chart
    (F : (Fin m → ℂ) →ₗ[ℂ] (Fin k → ℂ))
    (R : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (hR : ∀ v, F (R v)=v)
    (W : Fin m → ℂ) (hW : F W=0)
    (hker : ∀ u, F u=0 → ∃ t : ℂ, u=t • W)
    (anchor : Fin m → Fin m) (trace : Fin f ↪ Fin m × Fin m)
    (h : ∀ i, W (anchor (trace i).1) ≠ 0)
    (ho : ∀ i, (trace i).2≠anchor (trace i).1) (hn : k*l+f≤n) :
    Chart (fun p : Raw n k l m → ℂ => Function.Surjective
      ((tests (filledCoeff R W anchor trace)).map (eval p)).mulVec) := by
  classical
  let U (i : Fin f) := F (Pi.single (trace i).2 1 : Fin m → ℂ)
  let T (i : Fin f) := (trace i).1
  apply exterior_vectors _ U T _ hn
  have hm : Matrix.of (fun i j => ∑ z, filledCoeff R W anchor trace i z (T j) * U j z) = 1 := by
    ext i j
    by_cases hj : (trace i).1=(trace j).1
    · have hh : W (anchor (T j))≠0 := h j
      have hc : (Pi.single (trace j).2 1 : Fin m → ℂ) (anchor (T j))=0 := by
        simp [T,Ne.symm (ho j)]
      simp only [Matrix.of_apply,filledCoeff,T,if_pos hj,anchored_sum,U,
        anchored_recovers F R hR W hW hker _ hh _ hc,Matrix.one_apply,
        Pi.single_apply]
      congr 1
      apply propext
      constructor
      · intro he
        exact trace.injective (Prod.ext hj he)
      · intro he
        subst j
        rfl
    · have hij : i≠j := fun h => hj (congrArg (fun i => (trace i).1) h)
      simp [filledCoeff,T,hj,hij]
  rw [hm]
  exact fun v => ⟨v,Matrix.one_mulVec v⟩

#print axioms filled_chart
end
end RectangularH3.Packet.Overflow
