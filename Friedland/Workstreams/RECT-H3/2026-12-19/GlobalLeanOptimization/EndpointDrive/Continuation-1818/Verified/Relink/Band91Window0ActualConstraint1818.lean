import Band91InitialThreeState1818
import Band91PhysicalDonorArms1818
import Band91Window0AllCPhysical1818

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix

def band91FlattenActive1818 (u : TensorIndex 13 13 91 → ZMod 1009)
    (s : Band91InitialThreeState1818 u) (j : Fin 33) : ZMod 1009 :=
  s.active (window0Owner1818 j) (window0Column1818 j)

theorem window0_owner_of_product1818 (g : Fin 3) (f : Fin 11) :
    window0Owner1818 (finProdFinEquiv (g,f)) = g := by
  apply Fin.ext
  change (f.val + 11*g.val)/11 = g.val
  have hf := f.isLt
  omega

theorem window0_column_of_product1818 (g : Fin 3) (f : Fin 11) :
    window0Column1818 (finProdFinEquiv (g,f)) = f := by
  apply Fin.ext
  change (f.val + 11*g.val)%11 = f.val
  have hf := f.isLt
  omega

private theorem raw91_w0_support_sum1818 (z : Fin 91 → Fin 35 → ZMod 1009) (v : Fin 35) :
    (∑ k : Fin 91, raw91seed1.coordZ donor91win0 k * z k v) =
    ∑ g : Fin 3, (raw91seed1.bandWeight 0 g.val : ZMod 1009) *
      z (band91FirstThree1818 g) v := by
  have tail (k : Fin 88) : raw91seed1.coordZ donor91win0 (Fin.natAdd 3 k) = 0 := by
    have hk : ¬ (Fin.natAdd 3 k).val < 3 := by
      change ¬ 3+k.val<3
      omega
    rw [literal_donor91win0_coord1741,if_neg hk]
  have head (g : Fin 3) :
      raw91seed1.coordZ donor91win0 (Fin.castAdd 88 g) =
        (raw91seed1.bandWeight 0 g.val : ZMod 1009) := by
    have hg : (Fin.castAdd 88 g).val < 3 := g.isLt
    rw [literal_donor91win0_coord1741,if_pos hg]
    rfl
  rw [Fin.sum_univ_add (a:=3) (b:=88)]
  simp only [tail,zero_mul,Finset.sum_const_zero,add_zero,head]
  rfl

private theorem window0_V_acts_1818
    (u : TensorIndex 13 13 91 → ZMod 1009) (s : Band91InitialThreeState1818 u) :
    window0VPhysical1818.mulVec (band91FlattenActive1818 u s) =
      fun v => ∑ k : Fin 91, raw91seed1.coordZ donor91win0 k * s.z k v := by
  funext v
  let e : (Fin 3 × Fin 11) ≃ Fin 33 := finProdFinEquiv
  change (∑ j : Fin 33, window0VPhysical1818 v j * band91FlattenActive1818 u s j) = _
  have he : (∑ j : Fin 33, window0VPhysical1818 v j * band91FlattenActive1818 u s j) =
      ∑ p : Fin 3 × Fin 11, window0VPhysical1818 v (e p) * band91FlattenActive1818 u s (e p) :=
    (e.sum_comp (fun j => window0VPhysical1818 v j * band91FlattenActive1818 u s j)).symm
  rw [he,Fintype.sum_prod_type,raw91_w0_support_sum1818]
  apply Finset.sum_congr rfl
  intro g _
  have ho (f : Fin 11) : window0Owner1818 (e (g,f)) = g :=
    window0_owner_of_product1818 g f
  have hc (f : Fin 11) : window0Column1818 (e (g,f)) = f :=
    window0_column_of_product1818 g f
  have hv (f : Fin 11) : window0VPhysical1818 v (e (g,f)) =
      (raw91seed1.bandWeight 0 g.val : ZMod 1009) * band91InitialReader1818 g v f := by
    simp only [window0VPhysical1818]
    rw [ho f,hc f]
    unfold band91InitialReader1818
    by_cases h0 : g.val=0
    · rw [if_pos h0,if_pos h0]
    · rw [if_neg h0,if_neg h0]
      by_cases h1 : g.val=1
      · rw [if_pos h1,if_pos h1]
      · rw [if_neg h1,if_neg h1]
  have hs (f : Fin 11) : band91FlattenActive1818 u s (e (g,f)) = s.active g f :=
    congrArg₂ s.active (ho f) (hc f)
  simp_rw [hv,hs,mul_assoc,←Finset.mul_sum]
  exact congrArg (fun a => (raw91seed1.bandWeight 0 g.val : ZMod 1009)*a) (congrFun (s.read g) v)

/-- Exact first window matrix constraint consumed by the normalized kernel
certificate. Its vector consists of the first three physical arm fibers. -/
theorem band91_window0_C_zero1818
    (u : TensorIndex 13 13 91 → ZMod 1009)
    (h : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ)ᵀ).mulVec u = 0)
    (s : Band91InitialThreeState1818 u) :
    win0CLiteral1818.mulVec (band91FlattenActive1818 u s) = 0 := by
  rw [← window0_allCPhysical1818,← Matrix.mulVec_mulVec,window0_V_acts_1818]
  exact band91_actual_donor_arms1818 u h s.z s.raw donor91win0

#print axioms band91_window0_C_zero1818
end RectangularH3.LowDeficit.BAND
