import EarlyLadderRoster97
import EarlyPacketLadder97

/-! The SECOND_GAP plain ladder uses the packet/donor positions returned
by the physical Hall route, rather than a separately chosen packet roster. -/
namespace RectangularH3.Packet
open Matrix EarlyTransport46
noncomputable section
variable {a b c r s D p : Nat} {I G : Type} {S : I → Nat} {Q : G → Nat}
  {P : Nat} {ok : I → G → Prop}

def planLadderCat97 (plan : PhysicalPacketPlan96 S Q P ok)
    (t : plan.Packet) (sz : p+1 = plan.sz t) : Fin (p+1) ↪ Fin (S (plan.src t)) :=
  (finCongr sz).toEmbedding.trans (donorPacketCat97 plan t)

theorem actual_plan_ladder97 (plan : PhysicalPacketPlan96 S Q P ok)
    (t : plan.Packet) (sz : p+1 = plan.sz t)
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (d : Fin r → ℂ) (h : Fin r → Nat) (E : ListOf r a) (hh : Function.Injective h)
    (j : Fin (S (plan.src t)) ↪ Fin r) (u : Fin s → Fin r)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (hq : QuotientSplit (labels y u) F)
    (hm : Spark (labels y j * F)) (hsum : b-s+D=S (plan.src t)) (hp : D ≤ p)
    (howner : ∀ l i, x (j l) = x (j (planLadderCat97 plan t sz i)))
    (hfull : ∀ l i, f (j l) = f (j (planLadderCat97 plan t sz i)))
    (hu : ∀ l i, x (u l) = f (j (planLadderCat97 plan t sz i)))
    (hcluster : ∀ i k, d (j (planLadderCat97 plan t sz i)) = d (j (planLadderCat97 plan t sz k)))
    (hsame : ∀ l i, d (j l) = d (j (planLadderCat97 plan t sz i)) →
      l ∈ Set.range (planLadderCat97 plan t sz))
    (horder : StrictMono (fun i => h (j (planLadderCat97 plan t sz i)))) :
    ∀ i k, output y z h E (j (planLadderCat97 plan t sz i))
      (j (planLadderCat97 plan t sz (packetPick97 hp i k))) ∈ coreSpace x y z f d h E :=
  packet_plain_all97 x y z f d h E hh j u F hq hm hsum (planLadderCat97 plan t sz) hp
    howner hfull hu hcluster hsame horder

#print axioms actual_plan_ladder97
end
end RectangularH3.Packet
