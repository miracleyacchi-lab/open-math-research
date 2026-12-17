import NearLiteralMask133
import Mathlib.Logic.Equiv.Prod

/-! A donor's scalar budget produces a partition of its real labels
into packets, along with literal selected rows for both receivers.
Zero tails, exact ordinary reservations, and no individual masks. -/
namespace RectangularH3.SmallWide.Near133
open RectangularH3.Packet RectangularH3.SmallWide.Near131
open Finset
open scoped BigOperators
noncomputable section

abbrev PacketIndex (n : ℕ) := Bool ⊕ Fin n

def packetPred {n : ℕ} (d : ℕ) (k : Fin n → ℕ) : PacketIndex n → ℕ
  | .inl false => d
  | .inl true => d+1
  | .inr t => k t-1

def packetTokenEquiv (d n : ℕ) : PacketIndex n × Fin d ≃ Menu d n :=
  Equiv.sumProdDistrib _ _ _

def packetSlice {n d : ℕ} (S : Finset (Menu d n)) (p : PacketIndex n) :
    Finset (Fin d) := Finset.univ.filter (fun t => packetTokenEquiv d n (p,t) ∈ S)

theorem packet_lengths {n d : ℕ} (k : Fin n → ℕ) (hk : ∀ p, d+1 ≤ k p) :
    (∑ p, (packetPred d k p+1)) = d+1+d+2 + ∑ p, k p := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  have ht : (∑ p : Fin n, ((k p-1)+1)) = ∑ p, k p := by
    apply Finset.sum_congr rfl
    intro p _
    have hi := hk p
    omega
  change (d+1+1+(d+1)) + (∑ p : Fin n, ((k p-1)+1)) = _
  rw [ht]
  omega

theorem packet_subsets {n d : ℕ} (S : Finset (Menu d n)) (k : Fin n → ℕ)
    (hk : ∀ p, d+1 ≤ k p) :
    (∑ p, ∑ i ∈ packetSlice S p, tokenWeight d (packetPred d k p+1) i.val) =
      ∑ i ∈ S, menuWeight k i := by
  classical
  let f := packetTokenEquiv d n
  have h (u : PacketIndex n × Fin d) :
      tokenWeight d (packetPred d k u.1+1) u.2.val = menuWeight k (f u) := by
    rcases u with ⟨p,t⟩
    cases p with
    | inl b => cases b <;> rfl
    | inr p =>
      change tokenWeight d (k p-1+1) t.val = tokenWeight d (k p) t.val
      rw [Nat.sub_add_cancel (by have hm := hk p; omega)]
  let F (u : PacketIndex n × Fin d) :=
    if f u ∈ S then tokenWeight d (packetPred d k u.1+1) u.2.val else 0
  have he : F = (fun i : Menu d n => if i ∈ S then menuWeight k i else 0) ∘ f := by
    funext u
    change (if f u ∈ S then tokenWeight d (packetPred d k u.1+1) u.2.val else 0) = _
    rw [h]
    rfl
  simp only [packetSlice,Finset.sum_filter]
  change (∑ p, ∑ i, F (p,i)) = _
  calc
    _ = ∑ u, F u := (Fintype.sum_prod_type F).symm
    _ = _ := by
      rw [he]
      calc
        _ = ∑ i : Menu d n, if i ∈ S then menuWeight k i else 0 :=
          f.sum_comp (fun i => if i ∈ S then menuWeight k i else 0)
        _ = _ := by rw [← Finset.sum_filter]; simp

structure DonorPacketPlan (d w M y : ℕ) where
  n : ℕ
  lengthPred : PacketIndex n → ℕ
  depth_le : ∀ p, d ≤ lengthPred p
  fits : ∀ p, lengthPred p+1 ≤ w
  label : (Σ p, Fin (lengthPred p+1)) ≃ Fin M
  secondary : PacketIndex n → Finset (Fin d)
  secondaryExact : (∑ p, ∑ v, (selected (depth_le p) (secondary p) v).card) = y
  primaryExact : (∑ p, ∑ v, (selected (depth_le p) (secondary p)ᶜ v).card) = M*d-y

theorem donor_packets_of_scalar {d w M y : ℕ}
    (hd : 2 ≤ d) (hw : d+2 ≤ w)
    (hM : 2*d+3 ≤ M)
    (hfit : (M-(2*d+3)) ⌈/⌉ w ≤ (M-(2*d+3))/(d+1))
    (hlo : 2 ≤ y) (hhi : y+2 ≤ M*d) :
    Nonempty (DonorPacketPlan d w M y) := by
  classical
  let z := M-(2*d+3)
  have hz : d+1+d+2+z = M := by dsimp [z]; omega
  obtain ⟨k,S,hk,hbounds,hs,hp⟩ :=
    donor_split hd hw hfit hlo (by rw [hz]; exact hhi)
  have hd' (p : PacketIndex (z/(d+1))) : d ≤ packetPred d k p := by
    cases p with
    | inl b => cases b <;> simp [packetPred]
    | inr p =>
      have hb := (hbounds p).1
      simp only [packetPred]
      omega
  have hroom (p : PacketIndex (z/(d+1))) : packetPred d k p+1 ≤ w := by
    cases p with
    | inl b => cases b <;> simp only [packetPred] <;> omega
    | inr t =>
      have hb := (hbounds t).1
      have hh := (hbounds t).2.1
      simp only [packetPred]
      omega
  have htot := packet_lengths k (fun a => (hbounds a).1)
  rw [hk,hz] at htot
  have hcard : Fintype.card (Σ p, Fin (packetPred d k p+1)) = Fintype.card (Fin M) := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using htot
  refine ⟨⟨z/(d+1),packetPred d k,hd',hroom,Fintype.equivOfCardEq hcard,
    packetSlice S, ?_,?_⟩⟩
  · simp only [sum_selected_exact]
    rw [packet_subsets S k (fun a => (hbounds a).1)]
    exact hs
  · simp only [sum_selected_exact]
    have hm (p : PacketIndex (z/(d+1))) : (packetSlice S p)ᶜ = packetSlice Sᶜ p := by
      ext j
      simp [packetSlice]
    simp_rw [hm]
    rw [packet_subsets Sᶜ k (fun a => (hbounds a).1)]
    exact hp.trans (congrArg (fun v => v*d-y) hz)

#print axioms packet_subsets
#print axioms donor_packets_of_scalar
end
end RectangularH3.SmallWide.Near133
