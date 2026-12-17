import EarlyCanonicalPureLadder99
import EarlyPureSlotLadderMatch98

/-! Literal origin of each positive-weight pure ticket in its original
receiver. No second donor list, packet order, or local relabeling. -/
namespace RectangularH3.EarlyTransport46
open Matrix Packet
noncomputable section

variable {a b c r : Nat} {J I : Type}
  {d : I → J} {M : I → Nat} {Q : J → Fin a → Nat}
  {w : J → Nat} {ok : I → Fin a → Prop}

theorem positive_ticket_origin99
    (plan : PurePlans98 d M Q w ok) (raw : (Σ i, Fin (M i)) ≃ Fin r)
    (x : ListOf r a) (z : ListOf r c) (f : ListOf r a)
    (s : I → Nat) (u : ∀ i, Fin (s i) ↪ Fin r)
    (μ : Fin r → ℂ) (hμ : Function.Injective μ) (hs : ∀ i, s i ≤ b)
    (F : ∀ i, Matrix (Fin b) (Fin (b-s i)) ℂ)
    (hq : ∀ i, QuotientSplit (labels (momentFactors97 (d:=b) μ) (u i)) (F i))
    (hsum : ∀ i, b-s i+w (d i)=M i)
    (disj : ∀ i k l, u i k ≠ raw ⟨i,l⟩)
    (howner : ∀ i l l', x (raw ⟨i,l⟩) = x (raw ⟨i,l'⟩))
    (hfull : ∀ i l l', f (raw ⟨i,l⟩) = f (raw ⟨i,l'⟩))
    (hu : ∀ i l k, x (u i l) = f (raw ⟨i,k⟩))
    (g : Fin a) (j : J) (i : Fin (Q j g)) (k : Fin (w j)) :
    box (Pi.single g 1)
      (momentFactors97 (d:=b) μ (rawSlotMiddle98 plan raw.toEmbedding g ⟨j,i,k.succ⟩))
      (z (rawSlotEvaluation98 plan raw.toEmbedding g ⟨j,i,k.succ⟩)) ∈
      coreSpace x (momentFactors97 (d:=b) μ) z f (rawPacketCenter98 plan raw)
        (rawPacketOrder98 plan raw) (rawPacketDirection98 plan raw) := by
  let P := plan j
  let v : Σ g, Fin (Q j g) := ⟨g,i⟩
  let U := P.addr.symm v
  let t := U.1
  let i₀ := (P.src t).val
  let p := P.sz t-1
  have hp₀ : 0 < P.sz t := Nat.zero_lt_of_lt U.2.isLt
  have sz : p+1=P.sz t := by dsimp [p]; omega
  have hp : w j ≤ p := by
    rcases P.sizes t with hh|hh
    · omega
    · have h := hh.1
      dsimp [p]
      omega
  let ie := (finCongr sz).symm U.2
  let im := packetPick97 hp ie k
  have hcast : (finCongr sz) ie = U.2 := (finCongr sz).apply_symm_apply U.2
  have hmid : pureMiddleOffset98 P U k.succ = (finCongr sz) im :=
    physical_ticket_matches_ladder98 P U sz hp k
  have ht : P.dst t = g := by
    exact ((P.address t U.2).1).symm.trans
      (congrArg (fun q : Σ g, Fin (Q j g) => q.1) (P.addr.apply_symm_apply v))
  have hsum' : b-s i₀+w j=M i₀ := by
    rw [← (P.src t).property]
    exact hsum i₀
  let R := packetPhysicalRoster98 plan raw
  have rawAt (l : Fin (P.sz t)) : R ⟨j,t,l⟩ =
      rawSourceEmbedding99 plan raw j t (donorPacketCat97 P t l) :=
    physical_packet_roster_marks98 plan raw j t l
  have evEq : R ⟨j,t,U.2⟩ = rawSlotEvaluation98 plan raw.toEmbedding g ⟨j,i,k.succ⟩ := by
    change raw ((classAllocation96 d M Q (fun j => (plan j).route))
      ((receiverClassRoster96 Q).symm ⟨j,P.addr U⟩)) = _
    rw [P.addr.apply_symm_apply v]
    rfl
  have midEq : R ⟨j,t,pureMiddleOffset98 P U k.succ⟩ =
      rawSlotMiddle98 plan raw.toEmbedding g ⟨j,i,k.succ⟩ := rfl
  have hOut := canonical_moment_pure_ladder99 plan raw j t sz x z f (u i₀) μ hμ
    (hs i₀) (F i₀) (hq i₀) hsum' hp (disj i₀) (fun l q => howner i₀ l (planLadderCat97 (plan j) t sz q))
    (fun l q => hfull i₀ l (planLadderCat97 (plan j) t sz q))
    (fun l q => hu i₀ l (planLadderCat97 (plan j) t sz q)) ie k
  let H := rawPacketOrder98 plan raw
  let E := rawPacketDirection98 plan raw
  change output (momentFactors97 (d:=b) μ) z H E
    (rawSourceEmbedding99 plan raw j t (donorPacketCat97 P t ((finCongr sz) ie)))
    (rawSourceEmbedding99 plan raw j t (donorPacketCat97 P t ((finCongr sz) im))) ∈ _ at hOut
  rw [hcast,← hmid,← rawAt,← rawAt] at hOut
  have hEd : E (R ⟨j,t,U.2⟩) = Pi.single g 1 :=
    (raw_packet_direction_exact98 plan raw _).trans (congrArg (fun g => Pi.single g 1) ht)
  have hMd : E (R ⟨j,t,pureMiddleOffset98 P U k.succ⟩) = Pi.single g 1 :=
    (raw_packet_direction_exact98 plan raw _).trans (congrArg (fun g => Pi.single g 1) ht)
  unfold output at hOut
  rw [hEd,hMd,evEq,midEq] at hOut
  simp only [ite_self] at hOut
  exact hOut

#print axioms positive_ticket_origin99
end
end RectangularH3.EarlyTransport46
