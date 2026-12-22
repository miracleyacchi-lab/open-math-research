import BandOneSidedCarry1818
import Band91PhysicalDonorArms1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91V1858 {d p : ℕ} (old : Matrix (Fin 35) (Fin d) (ZMod 1009))
    (fresh : Fin p → Matrix (Fin 35) (Fin 11) (ZMod 1009))
    (w0 : ZMod 1009) (w : Fin p → ZMod 1009) :
    Matrix (Fin 35) (Fin d ⊕ (Fin p × Fin 11)) (ZMod 1009) :=
  fun i j => j.elim (fun q => w0 * old i q) (fun q => w q.1 * fresh q.1 i q.2)

theorem band91V_mulVec1858 {d p : ℕ} (old : Matrix (Fin 35) (Fin d) (ZMod 1009))
    (fresh : Fin p → Matrix (Fin 35) (Fin 11) (ZMod 1009))
    (w0 : ZMod 1009) (w : Fin p → ZMod 1009)
    (u : Fin d → ZMod 1009) (v : Fin p → Fin 11 → ZMod 1009) (i : Fin 35) :
    (band91V1858 old fresh w0 w).mulVec (bandJoin1818 u v) i =
      w0 * old.mulVec u i + ∑ j : Fin p, w j * (fresh j).mulVec (v j) i := by
  change (∑ j : Fin d ⊕ (Fin p × Fin 11),
    band91V1858 old fresh w0 w i j * bandJoin1818 u v j) = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [band91V1858,bandJoin1818,Sum.elim_inl,Sum.elim_inr,mul_assoc,
    ← Finset.mul_sum, Matrix.mulVec, dotProduct]

/-- A single old active label plus all fresh labels, with one-sided kernel
reconstruction. Neither kernel equality nor independent rechecking of
already retired labels is needed. -/
theorem band91_single_old_carry1858 {d p m f : ℕ}
    (s : Fin 91 → Fin 35 → ZMod 1009)
    (oldHi endHi nextLo : ℕ)
    (u : Fin d → ZMod 1009) (v : Fin p → Fin 11 → ZMod 1009)
    (fresh : Fin p → Matrix (Fin 35) (Fin 11) (ZMod 1009))
    (read : Fin 91 → Matrix (Fin 35) (Fin d ⊕ (Fin p × Fin 11)) (ZMod 1009))
    (A : Matrix (Fin 24) (Fin m) (ZMod 1009))
    (N : Matrix (Fin m) (Fin f) (ZMod 1009))
    (j : Fin d ⊕ (Fin p × Fin 11) ≃ Fin m)
    (k : Fin f → Fin m)
    (hreconstruct : ∀ x : Fin m → ZMod 1009, A.mulVec x = 0 →
      N.mulVec (x ∘ k) = x)
    (hOldZero : u = 0 → ∀ i : Fin 91, i.val < oldHi → s i = 0)
    (hFresh : ∀ i : Fin 91, oldHi ≤ i.val → i.val < endHi →
      ∃ a : Fin p, (fresh a).mulVec (v a) = s i)
    (hRead : ∀ i : Fin 91, nextLo ≤ i.val → i.val < endHi →
      (read i).mulVec (bandJoin1818 u v) = s i)
    (hZero : A.mulVec (bandJoin1818 u v ∘ j.symm) = 0) :
    bandCarry1818 s nextLo endHi (fun i => (read i).submatrix id j.symm * N) := by
  let x := bandJoin1818 u v ∘ j.symm
  let z := x ∘ k
  have hN : N.mulVec z = x := hreconstruct x hZero
  refine ⟨z, ?_, ?_⟩
  · intro i hlo hhi
    rw [← Matrix.mulVec_mulVec,hN]
    have e : ((read i).submatrix id j.symm).mulVec x = (read i).mulVec (bandJoin1818 u v) := by
      funext a
      change (∑ b : Fin m, read i a (j.symm b) * bandJoin1818 u v (j.symm b)) = _
      exact j.symm.sum_comp (fun b => read i a b * bandJoin1818 u v b)
    exact e.trans (hRead i hlo hhi)
  · intro hz
    have hx : x = 0 := hN.symm.trans (by rw [hz, Matrix.mulVec_zero])
    have hflat (a : Fin d ⊕ (Fin p × Fin 11)) : bandJoin1818 u v a = 0 := by
      have e := congrFun hx (j a)
      simpa only [x,Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply] using e
    have hu : u = 0 := funext fun a => hflat (.inl a)
    intro i hi
    by_cases ho : i.val < oldHi
    · exact hOldZero hu i ho
    · obtain ⟨a,ha⟩ := hFresh i (Nat.le_of_not_gt ho) hi
      have hv : v a = 0 := funext fun b => hflat (.inr (a,b))
      rw [hv,Matrix.mulVec_zero] at ha
      exact ha.symm

#print axioms band91V_mulVec1858
#print axioms band91_single_old_carry1858
end RectangularH3.LowDeficit.BAND
