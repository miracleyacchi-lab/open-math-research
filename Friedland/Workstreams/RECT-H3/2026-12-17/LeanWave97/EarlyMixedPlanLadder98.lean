import EarlyLadderRoster97
import EarlyActualPlanLadder97
import PacketMixedCore

/-! The SECOND_GAP plain ladder uses the packet/donor positions returned
by the physical Hall route, rather than a separately chosen packet roster. -/
namespace RectangularH3.Packet
open Matrix EarlyTransport46
noncomputable section
variable {a b c r s D p : Nat} {I G : Type} {S : I → Nat} {Q : G → Nat}
  {P : Nat} {ok : I → G → Prop}

/-- Pure packets coexist with charged packets on precisely the same mixed
stage. Filled velocities must be constant inside each pure cluster. -/
theorem actual_mixed_plan_ladder98 (plan : PhysicalPacketPlan96 S Q P ok)
    (t : plan.Packet) (sz : p+1 = plan.sz t)
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (d : Fin r → ℂ) (h : Fin r → Nat) (E Vfill : ListOf r a) (hh : Function.Injective h)
    (j : Fin (S (plan.src t)) ↪ Fin r) (u : Fin s → Fin r)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (hq : QuotientSplit (labels y u) F)
    (hm : Spark (labels y j * F)) (hsum : b-s+D=S (plan.src t)) (hp : D ≤ p)
    (howner : ∀ l i, x (j l) = x (j (planLadderCat97 plan t sz i)))
    (hfull : ∀ l i, f (j l) = f (j (planLadderCat97 plan t sz i)))
    (hu : ∀ l i, x (u l) = f (j (planLadderCat97 plan t sz i)))
    (hcluster : ∀ i k, d (j (planLadderCat97 plan t sz i)) = d (j (planLadderCat97 plan t sz k)))
    (hsame : ∀ l i, d (j l) = d (j (planLadderCat97 plan t sz i)) →
      l ∈ Set.range (planLadderCat97 plan t sz))
    (horder : StrictMono (fun i => h (j (planLadderCat97 plan t sz i))))
    (hV : ∀ l i, d (j l) = d (j (planLadderCat97 plan t sz i)) →
      Vfill (j l) = Vfill (j (planLadderCat97 plan t sz i))) :
    ∀ i k, output y z h E (j (planLadderCat97 plan t sz i))
      (j (planLadderCat97 plan t sz (packetPick97 hp i k))) ∈ mixedCore x y z f d h E Vfill := by
  intro i k
  let cat := planLadderCat97 plan t sz
  let pick := (packetPick97 hp i).trans cat
  obtain ⟨e,he⟩ := packet_pivot_equiv97 hsum pick
  let m₀ := j (cat i)
  let q := outPart e k
  have hqne : j q ≠ m₀ := by
    change j (outPart e k) ≠ j (cat i)
    rw [he]
    exact (j.injective.comp cat.injective).ne (Fin.succAbove_ne i _)
  have hd : d (j q) = d m₀ := by
    change d (j (outPart e k)) = d (j (cat i))
    rw [he]
    exact hcluster _ _
  have hsel (l) (hn : j l ≠ m₀) (hd' : d (j l) = d m₀)
      (hl : h (j l) ≤ h (j q)) : ∃ k', outPart e k' = l := by
    obtain ⟨j',rfl⟩ := hsame l i hd'
    have hj' : j' ≠ i := fun hh => hn (congrArg (fun l => j (cat l)) hh)
    change h (j (cat j')) ≤ h (j (outPart e k)) at hl
    rw [he] at hl
    have hj'' : j' ≤ packetPick97 hp i k := horder.le_iff_le.mp hl
    obtain ⟨v,hv⟩ := packetPick_earlier97 hp i k j' hj' hj''
    exact ⟨v,(he v).trans (congrArg cat hv)⟩
  classical
  obtain ⟨w,⟨hw,heq⟩,_⟩ := kernel_assignment _ hm e (fun v => if v = k then 1 else 0)
  have hwt : w q = 1 := (congrFun heq k).trans (if_pos rfl)
  have hout := extract_mixed_plain x y z f d h E Vfill hh m₀ j
    (fun l => howner l i) (fun l => hfull l i) w
    (from_kernel x y z f m₀ j u (fun l => hu l i) F hq w hw)
    (fun l => hV l i) q hqne hd hwt (by
      intro l hlt hli hw' hd'
      by_contra! hle
      obtain ⟨v,rfl⟩ := hsel l hli hd' hle
      exact hw' ((congrFun heq v).trans (if_neg (fun eq => hlt (congrArg (outPart e) eq)))))
  change output y z h E m₀ (j (outPart e k)) ∈ mixedCore x y z f d h E Vfill at hout
  rwa [he] at hout

#print axioms actual_mixed_plan_ladder98
end
end RectangularH3.Packet
