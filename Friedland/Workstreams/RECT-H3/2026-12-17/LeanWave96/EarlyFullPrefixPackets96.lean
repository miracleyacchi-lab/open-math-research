import EarlyPaidTargetInjective95
import EarlySpecifiedPrefixJoin96
import EarlyResidualPacketInt94

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
open EarlyResidue47

set_option linter.style.haveILetI false in
/-- THIRD_GAP §2: one legal full original-label bijection simultaneously
realizes consecutive physical paid target packets and the unchanged residual
Hall packet allocation. Numeric hypotheses are those of the paper. -/
theorem physical_paid_prefix_packets96 {n a P : Nat}
    (hn : 4≤n) (ha : 8≤a) (hna : n≤a) (hP : 0<P)
    (own : Fin n ↪ Fin a) (S : Fin n → Nat) (Q : Fin a → Nat) (s q : Nat)
    (hS : ∀ i, S i≤s) (hQ : ∀ g, Q g≤q)
    (balance : (∑ i, S i)=∑ g, Q g)
    (hminS : ∀ i, ((a-1)/n+2)*(2*P-1)≤S i)
    (hminQ : ∀ g, 2*(2*P-1)≤Q g)
    (h₁ : (a+n-1)*(2*P-1)+(s+2*q)≤∑ g, Q g)
    (h₂ : (a+n-1)*(2*P-1)+(2*s+q)≤∑ g, Q g) :
    ∃ (paired : Fin n ↪ Fin a)
      (leaves : {g : Fin a // g∉Set.range paired} ↪ Fin n × Fin (leafCap n a))
      (e : Nat → ℤ),
      (∀ k, 0 ≤ e k) ∧ e 0 = 0 ∧ e (2*n) = 0 ∧
      ∃ (paidSrc : (Σ t : PhysicalPaidEdge93 paired, Fin (paidEdgeCost93 Q e P t)) ↪
          (Σ i, Fin (S i)))
        (paidDst : (Σ t : PhysicalPaidEdge93 paired, Fin (paidEdgeCost93 Q e P t)) ↪
          (Σ g, Fin (Q g)))
        (route : (Σ g, Fin (Q g)) ≃ (Σ i, Fin (S i))),
        (∀ u, (paidSrc u).1 = paidEdgeSrc93 leaves u.1 ∧
          (paidSrc u).2.val <
            (senderPaid92 paired leaves Q e P (paidEdgeSrc93 leaves u.1)).toNat ∧
          (paidDst u).1 = paidEdgeDst93 paired u.1 ∧
          (paidDst u).2.val = paidTargetStart95 e u.1 + u.2.val ∧
          (paidDst u).2.val < (targetPaid92 paired Q e P (paidDst u).1).toNat ∧
          route (paidDst u) = paidSrc u ∧ route.symm (paidSrc u) = paidDst u) ∧
        (∀ x, cyclicAllowed own (fullSuccessor own) (route x).1 x.1) ∧
        (∀ x : Σ g, Fin (Q g), x.2.val < (targetPaid92 paired Q e P x.1).toNat →
          x ∈ Set.range paidDst) ∧
        (∀ t : PhysicalPaidEdge93 paired, paidEdgeCost93 Q e P t = 0 ∨
          (P ≤ paidEdgeCost93 Q e P t ∧ paidEdgeCost93 Q e P t ≤ 2*P-1)) ∧
        let U := senderPaid92 paired leaves Q e P
        let V := targetPaid92 paired Q e P
        let Sp := fun i => ((S i : ℤ)-U i).toNat
        let Qp := fun g => ((Q g : ℤ)-V g).toNat
        ∃ (hspl : ∀ i, (U i).toNat + Sp i≤S i)
          (ds : ∀ i, P ∣ Sp i) (dq : ∀ g, P ∣ Qp g)
          (hq : ∀ g, (V g).toNat + Qp g = Q g)
          (matchP : (Σ i, Fin (Sp i/P)) ≃ (Σ g, Fin (Qp g/P))),
          (∀ s, cyclicAllowed own (fullSuccessor own) s.1 (matchP s).1) ∧
          (∀ g, (V g).toNat + (Qp g/P)*P = Q g) ∧
          ∀ (g : Fin a) (k : Fin (Qp g/P)) (t : Fin P),
            let u := batchNumber (dq g) (k,t)
            let qlabel : Fin (Q g) := ⟨(V g).toNat+u.val, by
              have hh := hq g
              have hl := u.isLt
              omega⟩
            route ⟨g,qlabel⟩ = labelsFromReceivers matchP hspl ds dq ⟨g,u⟩ ∧
              (route ⟨g,qlabel⟩).1 = (matchP.symm ⟨g,k⟩).1 := by
  classical
  have hPh : 0 < (P : ℤ) := by omega
  have hcast : ((2*P-1 : Nat) : ℤ)=2*(P : ℤ)-1 := by omega
  have hb : (∑ i, (S i : ℤ))=∑ g, (Q g : ℤ) := by exact_mod_cast balance
  have hmS (i) : ((((a-1)/n : Nat) : ℤ)+2)*(2*(P : ℤ)-1)≤S i := by
    rw [← hcast]
    exact_mod_cast hminS i
  have hmQ (g) : 2*(2*(P : ℤ)-1)≤Q g := by
    rw [← hcast]
    exact_mod_cast hminQ g
  obtain ⟨paired,leaves,e,hown,hnext,hL,h0,hend,hc,hrS,hrV,hrL,hpaid⟩ :=
    physical_paid_path_exact91 hn ha hna own (fun i => (S i : ℤ)) (fun g => (Q g : ℤ))
      hPh hb hmS hmQ
  letI : DecidablePred (fun j : Fin a => j∈Set.range paired) := Classical.decPred _
  let leaf := fun g : {j : Fin a // j ∉ Set.range paired} => charge P (Q g.val)
  let v := fun i : Fin n => e (2*i.val+1)+e (2*i.val+2)
  let U := senderPaid92 paired leaves Q e P
  let V := targetPaid92 paired Q e P
  have hVpaired (i : Fin n) : V (paired i) = v i := receiver_paid_paired92 paired v leaf i
  have hVleaf (g : {j : Fin a // j ∉ Set.range paired}) : V g.val = leaf g :=
    receiver_paid_leaf92 paired v leaf g
  have hVtotal : (∑ i, v i) + (∑ g, leaf g) = ∑ g, V g :=
    receiver_paid_total92 paired v leaf
  have hpaid' : (∑ i, U i) = ∑ g, V g := hpaid.trans hVtotal
  have hel (k) : 0≤e k := by
    rcases hc k with h|h <;> omega
  have hleaf (g : {j : Fin a // j ∉ Set.range paired}) : 0≤leaf g := by
    have h := charge_range hPh (Q g.val)
    change 0≤charge P (Q g.val)
    rcases h with h|h <;> omega
  have hUp (i) : 0≤U i := by
    change 0 ≤ leafDebit (fun g => (leaves g).1) leaf i + (e (2*i.val)+e (2*i.val+1))
    have hd : 0 ≤ leafDebit (fun g => (leaves g).1) leaf i := by
      unfold leafDebit
      apply Finset.sum_nonneg
      intro g hg
      split
      · exact hleaf g
      · omega
    exact add_nonneg hd (add_nonneg (hel _) (hel _))
  have hVp (g) : 0≤V g := by
    by_cases h : g∈Set.range paired
    · obtain ⟨i,rfl⟩ := h
      rw [hVpaired]
      exact add_nonneg (hel _) (hel _)
    · let w : {j : Fin a // j∉Set.range paired} := ⟨g,h⟩
      have hw := hVleaf w
      change V g = leaf w at hw
      rw [hw]
      exact hleaf w
  have hrQ (g) : 0≤(Q g : ℤ)-V g ∧ (P : ℤ)∣(Q g : ℤ)-V g := by
    by_cases h : g∈Set.range paired
    · obtain ⟨i,rfl⟩ := h
      rw [hVpaired]
      exact hrV i
    · let w : {j : Fin a // j∉Set.range paired} := ⟨g,h⟩
      have hw := hVleaf w
      change V g = leaf w at hw
      rw [hw]
      exact hrL w
  have hcost : (∑ g, V g)≤(((a+n-1)*(2*P-1) : Nat) : ℤ) := by
    rw [← hpaid', Nat.cast_mul, hcast]
    exact physical_paid_cap91 (by omega) hna paired leaves (fun g => Q g) e hPh h0 hc
  obtain ⟨hspl,ds,dq,mp,hmp,hf⟩ := physical_equal_caps_int_packet94 (by omega)
    hP own S Q U V s q ((a+n-1)*(2*P-1)) hS hQ balance hUp hVp hrS hrQ hpaid' hcost h₁ h₂
  let f := labelsFromReceivers mp hspl ds dq
  have hsN (i) : (U i).toNat ≤ S i := by
    have h : 0 ≤ (S i : ℤ)-U i := (hrS i).1
    omega
  have htN (g) : (V g).toNat + ((Q g : ℤ)-V g).toNat = Q g := by
    have h := (hrQ g).1
    have hv := hVp g
    omega
  letI : DecidablePred (fun j : Fin a => j∈Set.range paired) :=
    Fintype.decidableMemRangeFintype paired
  let pre : (Σ t : PhysicalPaidEdge93 paired, Fin (paidEdgeCost93 Q e P t)) ↪
      (Σ g, Fin (V g).toNat) :=
    ⟨paidTargetInterval95 paired Q e P hel h0,paidTargetInterval_injective95 paired Q e P hel h0⟩
  let lift : (Σ g, Fin (V g).toNat) ↪ (Σ g, Fin (Q g)) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl (Fin a))
      (fun g => Fin.castLEEmb (by change (V g).toNat ≤ Q g; have h := htN g; omega))
  let paidDst := pre.trans lift
  obtain ⟨paidSrc,route,hlabels,hroute,hprefix,hres⟩ := specified_paid_prefix_join96
    (fun (u : Σ t : PhysicalPaidEdge93 paired, Fin (paidEdgeCost93 Q e P t)) =>
      paidEdgeSrc93 leaves u.1)
    (fun u => paidEdgeDst93 paired u.1) S Q
    (fun i => (U i).toNat) (fun g => (V g).toNat) (fun g => ((Q g : ℤ)-V g).toNat)
    (cyclicAllowed own (fullSuccessor own)) hsN htN
    (actual_paid_source_fibre93 paired leaves Q e P hel hleaf)
    (actual_paid_target_fibre93 paired Q e P hel h0 hend)
    (actual_paid_unit_legal93 own paired leaves Q e P h0 hown hnext hL) pre (fun _ => rfl) f hf
  have hcard : Fintype.card (Σ g, Fin (Q g)) = Fintype.card (Σ i, Fin (S i)) := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using balance.symm
  have hsurj : Function.Surjective route :=
    ((Fintype.bijective_iff_injective_and_card route).mpr ⟨route.injective,hcard⟩).2
  let bij := Equiv.ofBijective route ⟨route.injective,hsurj⟩
  have hMultiples (g : Fin a) : (V g).toNat + (((Q g : ℤ)-V g).toNat/P)*P = Q g := by
    rw [Nat.div_mul_cancel (dq g)]
    exact htN g
  refine ⟨paired,leaves,e,hel,h0,hend,paidSrc,paidDst,bij,?_,hroute,hprefix,
    actual_paid_packet_size95 Q e hP hc,hspl,ds,dq,htN,mp,hmp,hMultiples,?_⟩
  · intro u
    have h : bij (paidDst u) = paidSrc u := (hlabels u).2.2
    exact ⟨(hlabels u).1,(hlabels u).2.1,rfl,rfl,(pre u).2.isLt,h,
      bij.symm_apply_eq.mpr h.symm⟩
  · intro g k t
    let u := batchNumber (dq g) (k,t)
    have h := hres ⟨g,u⟩
    exact ⟨h,(congrArg Sigma.fst h).trans (residual_packet_atomic94 mp hspl ds dq g k t)⟩

#print axioms physical_paid_prefix_packets96
end RectangularH3.EarlyTransport46
