import EarlyPlanCenterPremises99
import EarlyMomentPlanLadder98

/-! A physical pure ladder with no assumed center/order/target choices
or full-spark premise. -/
namespace RectangularH3.EarlyTransport46
open Matrix Packet
noncomputable section

variable {a b c r s D p : Nat} {J I : Type}
  {d : I → J} {M : I → Nat} {Q : J → Fin a → Nat}
  {w : J → Nat} {ok : I → Fin a → Prop}

def rawSourceEmbedding99 (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ≃ Fin r) (j : J) (t : (plan j).Packet) :
    Fin (M ((plan j).src t).val) ↪ Fin r :=
  (Function.Embedding.sigmaMk ((plan j).src t).val).trans raw.toEmbedding

theorem canonical_moment_pure_ladder99
    (plan : PurePlans98 d M Q w ok) (raw : (Σ i, Fin (M i)) ≃ Fin r) (j : J)
    (t : (plan j).Packet) (sz : p+1 = (plan j).sz t)
    (x : ListOf r a) (z : ListOf r c) (f : ListOf r a)
    (u : Fin s ↪ Fin r) (μ : Fin r → ℂ) (hμ : Function.Injective μ) (hs : s ≤ b)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ)
    (hq : QuotientSplit (labels (momentFactors97 (d:=b) μ) u) F)
    (hsum : b-s+D=M ((plan j).src t).val) (hp : D ≤ p)
    (disj : ∀ i l, u i ≠ rawSourceEmbedding99 plan raw j t l)
    (howner : ∀ l i, x (rawSourceEmbedding99 plan raw j t l) =
      x (rawSourceEmbedding99 plan raw j t (planLadderCat97 (plan j) t sz i)))
    (hfull : ∀ l i, f (rawSourceEmbedding99 plan raw j t l) =
      f (rawSourceEmbedding99 plan raw j t (planLadderCat97 (plan j) t sz i)))
    (hu : ∀ l i, x (u l) = f (rawSourceEmbedding99 plan raw j t (planLadderCat97 (plan j) t sz i))) :
    let inc := rawSourceEmbedding99 plan raw j t
    let cat := planLadderCat97 (plan j) t sz
    let d₀ := rawPacketCenter98 plan raw
    let h := rawPacketOrder98 plan raw
    let E := rawPacketDirection98 plan raw
    ∀ i k, output (momentFactors97 (d:=b) μ) z h E (inc (cat i))
      (inc (cat (packetPick97 hp i k))) ∈ coreSpace x (momentFactors97 (d:=b) μ) z f d₀ h E := by
  obtain ⟨hc,hsame,ho,_⟩ := plan_center_geometry99 plan raw j t sz
  exact moment_plan_ladder98 (plan j) t sz x z f
    (rawPacketCenter98 plan raw) (rawPacketOrder98 plan raw) (rawPacketDirection98 plan raw)
    (raw_packet_order_injective98 plan raw) (rawSourceEmbedding99 plan raw j t) u
    disj hs μ hμ F hq hsum hp howner hfull hu hc hsame ho

#print axioms canonical_moment_pure_ladder99
end
end RectangularH3.EarlyTransport46
