import SwapModel
import DoubleReadout

/-! The two arbitrary pivot coordinate probes are actual extra-row
readouts, with both support coefficients nonzero and no cross terms. -/
namespace RectangularH3.Four.SwapChart
open Nodal Model TwoReadout
noncomputable section

variable {x y b n : ℕ} (D : GroupSizes x y b)
variable (hx : 0 < x) (hy : 0 < y) (hd : 3 ≤ D.dim 1)
variable (hn : n = 2*(x+y+2)-(b+4))

def probeVector (L : Two →ₗ[ℂ] ℂ) (t : Fin 2) (j : D.Cols) : ℂ :=
  L (twoUnit 0)*unit (D.rep hx hy 2) j + L (twoUnit 1)*unit (D.rep hx hy 3) j +
  (1 - L (twoUnit 0) - L (twoUnit 1))*unit (D.alt hd 2) j -
  unit (D.alt hd (Fin.castLE (by decide : 2 ≤ 3) t)) j

theorem probeVector_sum (L : Two →ₗ[ℂ] ℂ) (t : Fin 2) :
    ∑ j, probeVector D hx hy hd L t j = 0 := by
  simp only [probeVector,Finset.sum_sub_distrib,Finset.sum_add_distrib,unit,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_one]
  ring

theorem probeVector_apply (L : Two →ₗ[ℂ] ℂ) (t j : Fin 2) :
    probeVector D hx hy hd L t (D.alt hd (Fin.castLE (by decide : 2 ≤ 3) j)) =
      if j = t then -1 else 0 := by
  have h2 : D.alt hd (Fin.castLE (by decide : 2 ≤ 3) j) ≠ D.rep hx hy 2 :=
    fun e => (by decide : (1:Fin 4) ≠ 2) (congrArg Sigma.fst e)
  have h3 : D.alt hd (Fin.castLE (by decide : 2 ≤ 3) j) ≠ D.rep hx hy 3 :=
    fun e => (by decide : (1:Fin 4) ≠ 3) (congrArg Sigma.fst e)
  have hP : D.alt hd (Fin.castLE (by decide : 2 ≤ 3) j) ≠ D.alt hd 2 := by
    intro e
    have hh := congrArg Fin.val (D.alt_inj hd e)
    have h := j.isLt
    change j.val = 2 at hh
    omega
  have he : D.alt hd (Fin.castLE (by decide : 2 ≤ 3) j) =
      D.alt hd (Fin.castLE (by decide : 2 ≤ 3) t) ↔ j=t :=
    (D.alt_inj hd).eq_iff.trans (Fin.castLEEmb (by decide : 2 ≤ 3)).injective.eq_iff
  simp [probeVector,unit,h2,h3,hP,he]
  split_ifs <;> simp

variable {g : D.Vars → ℂ}

def double (L : Fin 2 → Two →ₗ[ℂ] ℂ) : TwoReadout (oldModel D hx hy hn g) where
  p := ⟨D.alt hd 0,fun eq => (by decide : (1:Fin 4) ≠ 0) (congrArg Sigma.fst eq)⟩
  q := ⟨D.alt hd 1,fun eq => (by decide : (1:Fin 4) ≠ 0) (congrArg Sigma.fst eq)⟩
  hpq := fun eq => (by decide : (0:Fin 3) ≠ 1) (D.alt_inj hd (congrArg Subtype.val eq))
  u := probeVector D hx hy hd (L 0) 0
  v := probeVector D hx hy hd (L 1) 1
  hu := probeVector_sum D hx hy hd (L 0) 0
  hv := probeVector_sum D hx hy hd (L 1) 1
  hup := by
    change probeVector D hx hy hd (L 0) 0 (D.alt hd 0) ≠ 0
    have hh : probeVector D hx hy hd (L 0) 0 (D.alt hd 0) = -1 := by
      simpa using probeVector_apply D hx hy hd (L 0) 0 0
    rw [hh]
    exact neg_ne_zero.mpr one_ne_zero
  hvq := by
    change probeVector D hx hy hd (L 1) 1 (D.alt hd 1) ≠ 0
    have hh : probeVector D hx hy hd (L 1) 1 (D.alt hd 1) = -1 := by
      simpa using probeVector_apply D hx hy hd (L 1) 1 1
    rw [hh]
    exact neg_ne_zero.mpr one_ne_zero
  huq := by
    have hh := probeVector_apply D hx hy hd (L 0) 0 1
    simpa using hh
  hvp := by
    have hh := probeVector_apply D hx hy hd (L 1) 1 0
    simpa using hh

abbrev extPair (L : Fin 2 → Two →ₗ[ℂ] ℂ) := double D hx hy hd hn (g := g) L

theorem actual_half_probe (L : Two →ₗ[ℂ] ℂ) (t j : Fin 2) (F : AppForm D.Cols n)
    (hF : (oldModel D hx hy hn g).MarkAnn (D.alt hd (Fin.castLE (by decide : 2 ≤ 3) j)) (base F)) :
    TwoReadout.read (probeVector D hx hy hd L t) F =
      L (fun l => stampReads D hx hy (base F) (GroupSizes.switch x y,l)) := by
  have hz : R (base F) (D.alt hd (Fin.castLE (by decide : 2 ≤ 3) j)) = 0 :=
    marked_vanish hF (Γ 0)
  have hr (i : Fin 3) : R (base F) (D.alt hd i) = 0 := by
    exact (radial_R hF (D.alt hd i)).trans
      ((radial_R hF (D.alt hd (Fin.castLE (by decide : 2 ≤ 3) j))).symm.trans hz)
  have hunit (j : D.Cols) : (∑ q, unit j q * R (base F) q) = R (base F) j := by
    simp [unit,ite_mul]
  rw [probe_coords]
  simp only [TwoReadout.read,probeVector,add_mul,sub_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,hunit,hr,mul_zero,add_zero,sub_zero]
  rfl

theorem double_val_zero (L : Fin 2 → Two →ₗ[ℂ] ℂ) (j : D.Cols)
    (h0 : j ≠ D.alt hd 0) (h1 : j ≠ D.alt hd 1) (F : AppForm D.Cols n)
    (hF : Ann (extPair D hx hy hd hn (g := g) L).pairX
      (extPair D hx hy hd hn (g := g) L).pairY (.inl (.inl j)) F) :
    top F (oldModel D hx hy hn g).g = 0 := by
  have hh := top_graph hF
  simp only [extPair,double] at hh
  simpa [h0,h1] using hh

theorem double_val_probe (L : Fin 2 → Two →ₗ[ℂ] ℂ) (i : Fin 2) (F : AppForm D.Cols n)
    (hF : Ann (extPair D hx hy hd hn (g := g) L).pairX
      (extPair D hx hy hd hn (g := g) L).pairY
        (.inl (.inl (D.alt hd (Fin.castLE (by decide : 2 ≤ 3) i)))) F) :
    top F (oldModel D hx hy hn g).g =
      L i (fun l => stampReads D hx hy (base F) (GroupSizes.switch x y,l)) := by
  have hp := top_graph hF
  have hb := actual_half_probe D hx hy hd hn (L i) i i F (base_ann hF)
  have h01 : D.alt hd 0 ≠ D.alt hd 1 :=
    fun h => (by decide : (0:Fin 3) ≠ 1) (D.alt_inj hd h)
  have h10 : D.alt hd 1 ≠ D.alt hd 0 := Ne.symm h01
  rw [← hb]
  simp only [extPair,double] at hp
  fin_cases i
  · have hp' : top F (oldModel D hx hy hn g).g =
        (if D.alt hd 0 = D.alt hd 0 then TwoReadout.read (probeVector D hx hy hd (L 0) 0) F else 0) +
        (if D.alt hd 0 = D.alt hd 1 then TwoReadout.read (probeVector D hx hy hd (L 1) 1) F else 0) := hp
    simpa [h01] using hp'
  · have hp' : top F (oldModel D hx hy hn g).g =
        (if D.alt hd 1 = D.alt hd 0 then TwoReadout.read (probeVector D hx hy hd (L 0) 0) F else 0) +
        (if D.alt hd 1 = D.alt hd 1 then TwoReadout.read (probeVector D hx hy hd (L 1) 1) F else 0) := hp
    simpa [h10] using hp' 


end
end RectangularH3.Four.SwapChart
