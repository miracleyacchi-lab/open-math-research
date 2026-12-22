import Band91BlockSystemR41858
import Band91Window0ActualCarry1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

private theorem band91_w0_support_sum1858 (z : Fin 91 → Fin 35 → ZMod 1009) (v : Fin 35) :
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

private theorem band91_w0_V_acts1858
    (u : TensorIndex 13 13 91 → ZMod 1009) (s : Band91InitialThreeState1818 u) :
    window0VPhysical1818.mulVec (band91FlattenActive1818 u s) =
      fun v => ∑ k : Fin 91, raw91seed1.coordZ donor91win0 k * s.z k v := by
  funext v
  let e : (Fin 3 × Fin 11) ≃ Fin 33 := finProdFinEquiv
  change (∑ j : Fin 33, window0VPhysical1818 v j * band91FlattenActive1818 u s j) = _
  have he : (∑ j : Fin 33, window0VPhysical1818 v j * band91FlattenActive1818 u s j) =
      ∑ p : Fin 3 × Fin 11, window0VPhysical1818 v (e p) * band91FlattenActive1818 u s (e p) :=
    (e.sum_comp (fun j => window0VPhysical1818 v j * band91FlattenActive1818 u s j)).symm
  rw [he,Fintype.sum_prod_type,band91_w0_support_sum1858]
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


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Replay the accepted physical Window 0 kernel on any actual coefficient
solution, with the same PM tape, reader, and donor. No reverse pair-kernel
property is used, and no numerical matrix product is repeated. -/
theorem band91_window0_coeff_carry1858 (z : Band91Coeff1858)
    (hz : Band91CoeffSystem1858 z) :
    bandCarry1818 z 2 3 window0PostReader1818 := by
  let u : TensorIndex 13 13 91 → ZMod 1009 := fun p =>
    ∑ v : Fin 35, (pairNat1818 p.1 p.2.1 v : ZMod 1009) * z p.2.2 v
  let active (g : Fin 3) (f : Fin 11) : ZMod 1009 :=
    if g.val = 0 then z 0 (arm0Index1818 (.inr f))
    else if g.val = 1 then z 1 (arm1Index1818 (.inr f))
    else z 2 (arm2Index1818 (.inr f))
  have hread (g : Fin 3) :
      (band91InitialReader1818 g).mulVec (active g) = z (band91FirstThree1818 g) := by
    have hg : g = 0 ∨ g = 1 ∨ g = 2 := by
      have hlt := g.isLt
      have h : g.val = 0 ∨ g.val = 1 ∨ g.val = 2 := by omega
      rcases h with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hg with he|he|he <;> subst g
    · exact arm0_kernel_reconstruct1818 (z 0) (hz.1 0)
    · exact arm1_kernel_reconstruct1818 (z 1) (hz.1 1)
    · exact arm2_kernel_reconstruct1818 (z 2) (hz.1 2)
  let s : Band91InitialThreeState1818 u := ⟨z,active,fun _ _ _ => rfl,hread⟩
  have hC : win0CLiteral1818.mulVec (band91FlattenActive1818 u s) = 0 := by
    rw [← window0_allCPhysical1818,← Matrix.mulVec_mulVec,band91_w0_V_acts1858]
    exact hz.2 0
  let flat := band91FlattenActive1818 u s
  let q (f : Fin 9) : ZMod 1009 := flat (window0NormIndex1818 (.inr f))
  have hN : bWindow01818.mulVec q = flat :=
    window0_kernel_reconstruct1818 flat hC
  have hp (g : Fin 3) : (window0PostSelect1818 g).mulVec q = s.active g := by
    funext f
    change (bWindow01818.mulVec q) (finProdFinEquiv (g,f)) = s.active g f
    exact (congrFun hN (finProdFinEquiv (g,f))).trans
      (congrArg₂ s.active (window0_owner_of_product1818 g f) (window0_column_of_product1818 g f))
  refine ⟨q,?_,?_⟩
  · intro k hlo hhi
    let g : Fin 3 := ⟨k.val,hhi⟩
    have he : band91FirstThree1818 g = k := Fin.ext rfl
    have hh := s.read g
    rw [he] at hh
    simp only [window0PostReader1818,hhi,dite_true]
    rw [← Matrix.mulVec_mulVec, hp g]
    exact hh
  · intro hq k hhi
    let g : Fin 3 := ⟨k.val,hhi⟩
    have he : band91FirstThree1818 g = k := Fin.ext rfl
    have hg := hp g
    rw [hq,Matrix.mulVec_zero] at hg
    have hh := s.read g
    rw [he,← hg,Matrix.mulVec_zero] at hh
    exact hh.symm

#print axioms band91_window0_coeff_carry1858
end RectangularH3.LowDeficit.BAND
