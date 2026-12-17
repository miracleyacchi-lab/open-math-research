import EarlyChargedAnchors97
import PacketOverflowVectors

/-! A charge per actually unomitted source coefficient, with one original
exterior position per charge and one per ordinary quotient basis element. -/
namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {n k l m f d : ℕ}

def manyAnchorMap97 (R : V97 k →ₗ[ℂ] V97 m) (W : V97 d →ₗ[ℂ] V97 m)
    (anchor : Fin d ↪ Fin m) : V97 k →ₗ[ℂ] V97 m :=
  R - W.comp ((LinearMap.pi fun i => LinearMap.proj (anchor i)).comp R)

theorem many_anchor_sum97 (R : V97 k →ₗ[ℂ] V97 m) (W : V97 d →ₗ[ℂ] V97 m)
    (anchor : Fin d ↪ Fin m) (v : V97 k) (j : Fin m) :
    ∑ i, manyAnchored97 R W anchor (Pi.single i 1 : V97 k) j * v i =
      manyAnchored97 R W anchor v j := by
  let A := manyAnchorMap97 R W anchor
  have hA (x : V97 k) : A x = manyAnchored97 R W anchor x := rfl
  have hv : (∑ i, v i • (Pi.single i 1 : V97 k)) = v := by
    funext i
    simp [Pi.single_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have h := congrFun (congrArg A hv) j
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  simpa only [hA,mul_comm] using h

def chargedCoeff97
    (R : V97 k →ₗ[ℂ] V97 m) (W : Fin m → V97 d →ₗ[ℂ] V97 m)
    (anchor : Fin m → Fin d ↪ Fin m) (trace : Fin f ↪ Fin m × Fin m)
    (i : Fin f) (j : Fin k) (p : Fin m) : ℂ :=
  if (trace i).1=p then
    manyAnchored97 R (W p) (anchor p) (Pi.single j 1 : V97 k) (trace i).2 else 0

theorem charged_exterior_chart97
    (F : V97 m →ₗ[ℂ] V97 k) (R : V97 k →ₗ[ℂ] V97 m) (hR : ∀ v, F (R v)=v)
    (W : Fin m → V97 d →ₗ[ℂ] V97 m) (anchor : Fin m → Fin d ↪ Fin m)
    (hK : ∀ p u, F (W p u)=0) (hker : ∀ p u, F u=0 → ∃ t, u=W p t)
    (hW : ∀ p u q, W p u (anchor p q)=u q)
    (trace : Fin f ↪ Fin m × Fin m)
    (ho : ∀ i q, (trace i).2 ≠ anchor (trace i).1 q) (hn : k*l+f≤n) :
    Chart (fun p : Raw n k l m → ℂ => Function.Surjective
      ((tests (chargedCoeff97 R W anchor trace)).map (eval p)).mulVec) := by
  classical
  let U (i : Fin f) := F (Pi.single (trace i).2 1 : V97 m)
  let T (i : Fin f) := (trace i).1
  apply exterior_vectors _ U T _ hn
  have hm : Matrix.of (fun i j => ∑ z, chargedCoeff97 R W anchor trace i z (T j) * U j z) = 1 := by
    ext i j
    by_cases hj : (trace i).1=(trace j).1
    · have hc (q : Fin d) : (Pi.single (trace j).2 1 : V97 m) (anchor (T j) q)=0 := by
        simp [T,Ne.symm (ho j q)]
      simp only [Matrix.of_apply,chargedCoeff97,T,if_pos hj,many_anchor_sum97,U,
        many_anchored_recovers97 F R hR _ (hK _) (hker _) _ (hW _) _ hc,Matrix.one_apply,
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
      simp [chargedCoeff97,T,hj,hij]
  rw [hm]
  exact fun v => ⟨v,Matrix.one_mulVec v⟩

#print axioms charged_exterior_chart97
end
end RectangularH3.Packet.Overflow
