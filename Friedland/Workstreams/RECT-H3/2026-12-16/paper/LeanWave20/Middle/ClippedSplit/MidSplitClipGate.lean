import MidSplitClipTest
import MidSplitClipGlue
import MidFreeGate

namespace RectangularH3.Packet.SplitClip
open Shift
variable {a b c w f v q u s t x y z aux : ℕ}

theorem grid (hc : 0<c) (ht : test a b c w f v q u s t x y z aux = true) :
    GridSpan a b c (expected a b c) := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,and_assoc] at ht
  obtain ⟨hr,hf,hq,hs,hx,he,hw⟩ := ht
  let σ := Flow.perm hf
  let μ := Flow.perm hq
  let τ := Flow.perm hs
  let ν := Flow.perm hx
  let M := fun i : Fin a => Flow.val w i.val
  let R := Atlas.rank a b c
  have hmass : ∑ i : Fin a, M i=R := (Mono.sum_total (Flow.val w) a).trans hr
  have hne (i : Fin a) : σ i≠i := by
    have hi := Atlas.every_ok he i.val i.isLt
    simp only [SplitPerm.apart,Free.edge,Bool.and_eq_true,bne_iff_ne,and_assoc] at hi
    intro h
    exact hi.1 (congrArg Fin.val h)
  have ha (i : Fin a) : Split.five (τ i) (σ.symm (τ i)) (μ i) i (ν i) := by
    have hi := Atlas.every_ok he i.val i.isLt
    simp only [SplitPerm.apart,Free.edge,Free.separate,Bool.and_eq_true,bne_iff_ne,and_assoc] at hi
    obtain ⟨_,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := hi
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> intro hij <;> have hp := congrArg Fin.val hij
    · exact h₁ hp
    · exact h₂ hp
    · exact h₃ hp
    · exact h₄ hp
    · exact h₅ hp
    · exact h₆ hp
    · exact h₇ hp
    · exact h₈ hp
    · exact h₉ hp
    exact h₁₀ hp
  have hrank : expected a b c=R := by rw [expected,Nat.ceilDiv_eq_add_pred_div]; rfl
  rw [hrank]
  have facts (i : Fin a) := Bool.and_eq_true_iff.mp (Atlas.every_ok hw i.val i.isLt)
  exact permuted M (fun i => SplitPerm.act w z i.val) (fun i => Split.extra z i.val)
    (fun i => Split.off z i.val) (fun i => Split.size z i.val)
    (fun i => Free.D b w f i.val)
    (fun i => aux/(256^c)^(2*i.val)%(256^c)) (fun i => aux/(256^c)^(2*i.val+1)%(256^c)) σ μ τ ν hmass hc hne ha
    (fun i => (facts i).1) (fun i => (facts i).2)

theorem grid_probe (hc : 0<c) (h : probe a b c z = true) :
    GridSpan a b c (expected a b c) := by
  unfold probe at h
  split at h
  · exact grid hc h
  have he : expected a b c = expected b a c := by
    rw [expected,expected,Nat.mul_comm a b,Nat.add_comm a b]
  rw [he]
  exact Boundary.Matching.swap_first (grid hc h)

theorem grid_list {xs : List Nat} (hc : 0<c)
    (h : xs.all packedOK = true) (hm : Flow.InList xs a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨z,hz,rfl,rfl,rfl⟩ := hm
  exact grid_probe hc (List.all_eq_true.mp h z hz)
#print axioms grid
#print axioms grid_probe
#print axioms grid_list
end RectangularH3.Packet.SplitClip
