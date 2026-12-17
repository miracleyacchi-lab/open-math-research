import EarlyMixedPlanLadder98
import EarlyComplementPivots97

/-! One common physical moment choice proves every complementary minor
required by the exact physical ladder, not a distinct choice per packet. -/
namespace RectangularH3.Packet
open Matrix EarlyTransport46
noncomputable section
variable {a b c r s D p : Nat} {I G : Type} {S : I → Nat} {Q : G → Nat}
  {P : Nat} {ok : I → G → Prop}

theorem moment_mixed_plan_ladder98 (plan : PhysicalPacketPlan96 S Q P ok)
    (t : plan.Packet) (sz : p+1 = plan.sz t)
    (x : ListOf r a) (z : ListOf r c) (f : ListOf r a)
    (d : Fin r → ℂ) (h : Fin r → Nat) (E Vfill : ListOf r a) (hh : Function.Injective h)
    (j : Fin (S (plan.src t)) ↪ Fin r) (u : Fin s ↪ Fin r)
    (disj : ∀ i k, u i ≠ j k) (hs : s ≤ b)
    (μ : Fin r → ℂ) (hμ : Function.Injective μ)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ)
    (hq : QuotientSplit (labels (momentFactors97 (d:=b) μ) u) F)
    (hsum : b-s+D=S (plan.src t)) (hp : D ≤ p)
    (howner : ∀ l i, x (j l) = x (j (planLadderCat97 plan t sz i)))
    (hfull : ∀ l i, f (j l) = f (j (planLadderCat97 plan t sz i)))
    (hu : ∀ l i, x (u l) = f (j (planLadderCat97 plan t sz i)))
    (hcluster : ∀ i k, d (j (planLadderCat97 plan t sz i)) = d (j (planLadderCat97 plan t sz k)))
    (hsame : ∀ l i, d (j l) = d (j (planLadderCat97 plan t sz i)) →
      l ∈ Set.range (planLadderCat97 plan t sz))
    (horder : StrictMono (fun i => h (j (planLadderCat97 plan t sz i))))
    (hV : ∀ l i, d (j l) = d (j (planLadderCat97 plan t sz i)) →
      Vfill (j l) = Vfill (j (planLadderCat97 plan t sz i))) :
    ∀ i k, output (momentFactors97 (d:=b) μ) z h E (j (planLadderCat97 plan t sz i))
      (j (planLadderCat97 plan t sz (packetPick97 hp i k))) ∈
        mixedCore x (momentFactors97 (d:=b) μ) z f d h E Vfill :=
  actual_mixed_plan_ladder98 plan t sz x (momentFactors97 (d:=b) μ) z f d h E Vfill hh j u F hq
    (moment_projected_spark97 μ hμ u j disj hs F hq) hsum hp howner hfull hu hcluster hsame horder hV

#print axioms moment_mixed_plan_ladder98
end
end RectangularH3.Packet
