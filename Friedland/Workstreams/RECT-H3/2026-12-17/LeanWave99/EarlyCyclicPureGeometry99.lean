import EarlyCanonicalPureLadder99
import EarlyCyclicPivotPlan97

/-! The literal cyclic head and donor data discharge the geometry assumptions
of a pure physical packet. The kernel weight is the actual full-pivot
defect; no chosen quotient dimension or artificial source list remains. -/
namespace RectangularH3.EarlyTransport46
open Packet Matrix Centered.AmbientCharge

noncomputable section

theorem cyclic_kernel_weight99 {a b : ℕ} {J : Type*}
    (M : Fin a → ℕ) (d : Fin a → J) (w : J → ℕ)
    (next : Equiv.Perm (Fin a)) (bm : ∀ g, M g ≤ b)
    (cap : ∀ g, b ≤ M g + M (next.symm g))
    (weight : ∀ i, w (d i) = M i - (b - M (next i)))
    (j : J) (i : {i : Fin a // d i = j}) :
    (b - M (next i.val)) + w j = M i.val := by
  have hc := cap (next i.val)
  rw [next.symm_apply_apply] at hc
  have hb := bm (next i.val)
  have hw := weight i.val
  rw [i.property] at hw
  omega

theorem canonical_cyclic_moment_pure_ladder99
    {a b c r p : ℕ} {J : Type}
    {M : Fin a → ℕ} {d : Fin a → J} {Q : J → Fin a → ℕ} {w : J → ℕ}
    {ok : Fin a → Fin a → Prop} (plan : PurePlans98 d M Q w ok)
    (roster : (Σ i, Fin (M i)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (noFix : ∀ g, next g ≠ g)
    (bm : ∀ g, M g ≤ b) (cap : ∀ g, b ≤ M g + M (next.symm g))
    (weight : ∀ i, w (d i) = M i - (b - M (next i)))
    (j : J) (t : (plan j).Packet) (sz : p+1 = (plan j).sz t)
    (z : ListOf r c) (μ : Fin r → ℂ) (hμ : Function.Injective μ) :
    let y := momentFactors97 (d:=b) μ
    let inc := rawSourceEmbedding99 plan roster j t
    let cat := planLadderCat97 (plan j) t sz
    let E := rawPacketDirection98 plan roster
    let h := rawPacketOrder98 plan roster
    ∃ hp : w j ≤ p, ∀ i k, output y z h E (inc (cat i))
      (inc (cat (packetPick97 hp i k))) ∈
        coreSpace (cyclicPivotFirst97 roster) y z (cyclicPivotFull97 roster next)
          (rawPacketCenter98 plan roster) h E := by
  let i := (plan j).src t
  let s := next i.val
  let u := cyclicPivotLabel97 roster s
  let inc := rawSourceEmbedding99 plan roster j t
  have hsum : b-M s+w j = M i.val := cyclic_kernel_weight99 M d w next bm cap weight j i
  have hp : w j ≤ p := by
    have hsize := (plan j).sizes t
    rw [←sz] at hsize
    rcases hsize with hz|hn <;> omega
  obtain ⟨F,hF⟩ := moment_quotient_split97 μ hμ u (bm s)
  have hq : QuotientSplit (labels (momentFactors97 (d:=b) μ) u) F := hF
  have hd : ∀ l k, u l ≠ inc k := by
    intro l k he
    have hidx : s = i.val := congrArg Sigma.fst (roster.injective he)
    exact noFix i.val hidx
  have hx (g : Fin a) (k : Fin (M g)) :
      cyclicPivotFirst97 roster (roster ⟨g,k⟩) = Pi.single g 1 := by
    simp [cyclicPivotFirst97]
  have hf (g : Fin a) (k : Fin (M g)) :
      cyclicPivotFull97 roster next (roster ⟨g,k⟩) = Pi.single (next g) 1 := by
    simp [cyclicPivotFull97]
  have he (k : Fin (M i.val)) : inc k = roster ⟨i.val,k⟩ := rfl
  have hu (k : Fin (M s)) : u k = roster ⟨s,k⟩ := rfl
  refine ⟨hp,canonical_moment_pure_ladder99 plan roster j t sz (cyclicPivotFirst97 roster)
    z (cyclicPivotFull97 roster next) u μ hμ (bm s) F hq hsum hp hd ?_ ?_ ?_⟩
  · intro l k
    exact (hx i.val l).trans (hx i.val _).symm
  · intro l k
    exact (hf i.val l).trans (hf i.val _).symm
  · intro l k
    exact (hx s l).trans (hf i.val _).symm

#print axioms cyclic_kernel_weight99
#print axioms canonical_cyclic_moment_pure_ladder99
end
end RectangularH3.EarlyTransport46
