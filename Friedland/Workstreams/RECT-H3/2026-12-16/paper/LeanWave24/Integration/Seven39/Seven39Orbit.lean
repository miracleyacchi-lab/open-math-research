import Seven39OrbitLocal
import Seven39OrbitNum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime
import SymmetricBlocks
namespace RectangularH3.Seven39Orbit
abbrev F := ZMod 131
local instance : Fact (Nat.Prime 131) := ⟨by decide⟩

theorem incidence_span (Q : Fin 7→Fin 3→Fin 4→F) :
    ∃ A : Fin 7→F, ∃ B : Fin 3→Fin 13→F, ∃ C : Fin 4→Fin 10→F,
      ∀ a β γ, A a + B β ⟨(Num.u a.val+Num.cExp γ.val)%13,by omega⟩ +
        C γ ⟨(Num.v a.val+Num.bExp β.val)%10,by omega⟩ = Q a β γ := by
  let Qf (r : Fin 84) : F :=
    Q ⟨r.val/12,by omega⟩ ⟨r.val/4%3,by omega⟩ ⟨r.val%4,by omega⟩
  let W (s : ℕ) : F := ∑ j : Fin 84, (Num.octet s j.val : F) * Qf j
  have hcoeff (r j : Fin 84) :
      (Num.octet (Num.acol r.val) j.val : F) +
      (Num.octet (Num.bcol r.val) j.val : F) +
      (Num.octet (Num.ccol r.val) j.val : F) = if r=j then 1 else 0 := by
    have hn : (Num.octet (Num.acol r.val) j.val+
       Num.octet (Num.bcol r.val) j.val+
       Num.octet (Num.ccol r.val) j.val)%131 = if r.val=j.val then 1 else 0 :=
      eq_of_beq (Num.all_good r.isLt j.isLt)
    have hf := congrArg (fun z : Nat => (z : F)) hn
    have hI : r.val=j.val ↔ r=j := ⟨Fin.ext,congrArg Fin.val⟩
    simpa only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,hI] using hf
  have hW (r : Fin 84) :
      W (Num.acol r.val)+W (Num.bcol r.val)+W (Num.ccol r.val)=Qf r := by
    simp only [W,← Finset.sum_add_distrib,← add_mul,hcoeff]
    simp [ite_mul]
  refine ⟨fun a => W a.val, fun β f => W (7+13*β.val+f.val),
    fun γ g => W (46+10*γ.val+g.val), ?_⟩
  intro a β γ
  let r : Fin 84 := ⟨12*a.val+4*β.val+γ.val,by omega⟩
  have ha : r.val/12=a.val := by dsimp [r]; omega
  have hb : r.val/4%3=β.val := by dsimp [r]; omega
  have hc : r.val%4=γ.val := by dsimp [r]; omega
  have hQa : Qf r = Q a β γ := by
    unfold Qf
    congr 1 <;> apply Fin.ext <;> first | exact ha | exact hb | exact hc
  rw [← hQa]
  simpa only [Num.acol,Num.bcol,Num.ccol,ha,hb,hc] using hW r

theorem local_literal :
    ∀ i j (Q : Fin 7→Fin 3→Fin 4→F),
     ∃ (va : Fin 7→F) (vb : Fin 13→Fin 3→F) (vc : Fin 10→Fin 4→F),
      ∀ a β γ,
       va a * localY (70:F) (fun i => Num.bExp i.val) (i,j) β *
         localZ (107:F) (fun i => Num.cExp i.val) (i,j) γ +
       (∑ s : Fin 13, localX (107:F) (70:F) (fun i => Num.u i.val)
          (fun i => Num.v i.val) (s,j) a * vb s β *
          localZ (107:F) (fun i => Num.cExp i.val) (s,j) γ) +
       (∑ t : Fin 10, localX (107:F) (70:F) (fun i => Num.u i.val)
          (fun i => Num.v i.val) (i,t) a * localY (70:F) (fun i => Num.bExp i.val) (i,t) β *
          vc t γ) = Q a β γ := by
  have hr : (107:F)^13=1 := by decide +kernel
  have hs : (70:F)^10=1 := by decide +kernel
  have hiR : ∀ i j : Fin 13, (107:F)^i.val=(107:F)^j.val → i=j := by decide +kernel
  have hiS : ∀ i j : Fin 10, (70:F)^i.val=(70:F)^j.val → i=j := by decide +kernel
  exact local_from_incidence 107 70 hr hs (by decide) (by decide) hiR hiS _ _ _ _ incidence_span

theorem seven_39_40_orbit : GridSpan 7 39 40 130 :=
  SymmetricBlocks.existsGridMod_of_local
    (localX (107:F) 70 (fun i => Num.u i.val) (fun i => Num.v i.val))
    (localY (70:F) (fun i => Num.bExp i.val))
    (localZ (107:F) (fun i => Num.cExp i.val))
    local_literal

#print axioms incidence_span
#print axioms local_literal
#print axioms seven_39_40_orbit
end RectangularH3.Seven39Orbit
