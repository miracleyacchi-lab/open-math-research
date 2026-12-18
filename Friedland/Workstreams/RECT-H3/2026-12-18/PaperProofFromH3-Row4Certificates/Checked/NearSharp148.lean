import NearScan134
namespace RectangularH3.SmallWide.Near131
open scoped BigOperators

theorem spread_le_capacity_sharp {e K H : ℕ} {load : Fin e → ℕ}
    (hs : Spread load H)
    (hb : (∑ i,load i)+(e-1)*H < e*(K+1)) : ∀ i,load i≤K := by
  classical
  intro i
  let I : Finset (Fin e) := Finset.univ.erase i
  have hsum : (∑ j ∈ I, load j)+load i=∑ j,load j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hc : I.card+1=e := by
    have h := Finset.card_erase_add_one (Finset.mem_univ i)
    simpa [I] using h
  have hv : (∑ _ ∈ I,load i) ≤ ∑ j ∈ I,(load j+H) :=
    Finset.sum_le_sum (fun j _ => hs i j)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.sum_add_distrib] at hv
  have he : I.card=e-1 := by omega
  have hl : I.card*load i+load i=e*load i := by
    rw [← Nat.succ_mul]
    change (I.card+1)*load i=e*load i
    rw [hc]
  have hh : e*load i≤(∑ j,load j)+(e-1)*H := by
    rw [← hl,← hsum,← he]
    omega
  by_contra! hnot
  have hmul := Nat.mul_le_mul_left e (show K+1≤load i by omega)
  omega

theorem aggregate_capacity_sharp {e H K : ℕ} (packets : List (Fin e→ℕ))
    (hw : ∀ p ∈ packets,∀ i,p i≤H)
    (hb : (packets.map (fun w => ∑ i,w i)).sum+(e-1)*H < e*(K+1)) :
    ∃ plan : List ((Fin e→ℕ) × Equiv.Perm (Fin e)),
      plan.map Prod.fst=packets ∧
        ∀ i,(plan.map (fun p => p.1 (p.2.symm i))).sum≤K := by
  have hz : Spread (fun _ : Fin e => 0) H := by intro i j; simp
  obtain ⟨hs,hm⟩ := applyPackets_spread_sum packets _ hz hw
  have ht := spread_le_capacity_sharp hs (by
    simpa only [hm,Finset.sum_const_zero,zero_add] using hb)
  refine ⟨placementTrace (fun _ => 0) packets,placementTrace_weights _ _,fun i => ?_⟩
  have hi := ht i
  rw [placementTrace_load,zero_add] at hi
  exact hi

#print axioms spread_le_capacity_sharp
#print axioms aggregate_capacity_sharp
end RectangularH3.SmallWide.Near131

namespace RectangularH3.SmallWide.Near132
open RectangularH3.SmallWide.Near131 Finset
open scoped BigOperators
noncomputable section

theorem build_sharp_receiver_seats {P : Type*} [Fintype P] {r e K H : ℕ} (len : P → ℕ)
    (label : (Σ p, Fin (len p)) ↪ Fin r)
    (middle : ∀ p, Fin (len p) → Finset (Fin (len p)))
    (room : ∀ p, len p ≤ e)
    (wmax : ∀ p v, (middle p v).card ≤ H)
    (budget : (∑ p, ∑ v, (middle p v).card) + (e-1)*H < e*(K+1)) :
    ∃ L : Layout P len r e,
      L.label = label ∧ L.middle = middle ∧ (∀ h, L.load h ≤ K) := by
  classical
  let base (p : P) := Fin.castLEEmb (room p)
  let padded (p : P) := padPacket (base p) (fun v => (middle p v).card)
  let f := Fintype.equivFin P
  let n := Fintype.card P
  let packets := List.ofFn (padded ∘ f.symm)
  have hh : ∀ p ∈ packets, ∀ i, p i ≤ H := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact pad_bound (base (f.symm i)) _ (wmax (f.symm i))
  have hbudget : (packets.map (fun w => ∑ i, w i)).sum + (e-1)*H < e*(K+1) := by
    simp only [packets,List.map_ofFn,List.sum_ofFn,Function.comp_apply,padded,pad_mass]
    rw [f.symm.sum_comp (fun p => ∑ v, (middle p v).card)]
    exact budget
  obtain ⟨plan,hmap,hplan⟩ := aggregate_capacity_sharp packets hh hbudget
  have hlen : plan.length = n := by
    simpa only [List.length_map,packets,List.length_ofFn] using congrArg List.length hmap
  let entry (i : Fin n) := plan[i.val]'(by rw [hlen]; exact i.isLt)
  have hentry : List.ofFn entry = plan := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi hn
    simp [entry]
  have hweight : (fun i : Fin n => (entry i).1) = padded ∘ f.symm := by
    apply List.ofFn_injective
    rw [← Function.comp_def,← List.map_ofFn,hentry,hmap]
  let dir (p : P) := (entry (f p)).2
  let L : Layout P len r e := ⟨label,fun p => (base p).trans (dir p).toEmbedding,middle⟩
  refine ⟨L,rfl,rfl,?_⟩
  intro h
  have hform := load_of_permuted_packets L base dir (fun _ _ => rfl) h
  have hc := hplan h
  rw [← hentry,List.map_ofFn,List.sum_ofFn] at hc
  simp only [Function.comp_apply] at hc
  rw [hform]
  change (∑ p, padded p ((dir p).symm h)) ≤ K
  have he (p : P) : padded p = (entry (f p)).1 := by
    simpa using congrFun hweight (f p) |>.symm
  simp_rw [he]
  exact (f.sum_comp (fun p => (entry p).1 ((entry p).2.symm h))).trans_le hc

#print axioms build_sharp_receiver_seats
end
end RectangularH3.SmallWide.Near132


namespace RectangularH3.SmallWide.Near133
theorem receiver_budget_sharp {M₁ M₂ d₁ y yprev N e K σ H : ℕ}
    (hY : y ≤ M₁*d₁)
    (cycle : (y : ℤ)-yprev = (M₁*d₁ : ℕ)-((e*K : ℕ)-(N : ℤ))-σ)
    (margin : M₁+M₂+σ+(e-1)*H < N+e) :
    let D := M₁*d₁-y+yprev
    e*K ≤ N+D ∧ M₁+M₂+D+(e-1)*H < e*(K+1) := by
  have hnat : M₁*d₁-y+yprev+N=e*K+σ := by omega
  dsimp only
  rw [Nat.mul_succ]
  omega
end RectangularH3.SmallWide.Near133

namespace RectangularH3.SmallWide.Near134
open RectangularH3.SmallWide.Near131 RectangularH3.SmallWide.Near132
open RectangularH3.SmallWide.Near133 RectangularH3.EarlyTransport46 RectangularH3.Packet
open scoped BigOperators
noncomputable section
variable {a b c r : ℕ} {M d w y : Fin a → ℕ}
variable (D : ∀ i, DonorPacketPlan (d i) (w i) (M i) (y i))
variable (next dest : Equiv.Perm (Fin a)) (roster : (Σ i, Fin (M i)) ≃ Fin r)

include D roster in
/-- The pure-split numerical gate now implies genuine simultaneous
integer-grid span. No geometry promises, individual sampling, random
mask or additional intersection assumption is in the statement. -/
theorem grid_of_paired_donors_sharp
    (noFix : ∀ i, next i ≠ i)
    (outside : ∀ i, i ≠ dest i ∧ next i ≠ dest i ∧ i ≠ dest (next i) ∧ next i ≠ dest (next i))
    (bm : ∀ g, M g ≤ b) (ct : ∀ g, M g+M (next.symm g) ≤ c)
    (full : ∀ g, b ≤ M g+M (next.symm g))
    (bal : ∀ i, b-M (next i)+d i=M i)
    (room : ∀ i, w i ≤ e (c:=c) (M:=M) next (dest i) ∧
      w i ≤ e (c:=c) (M:=M) next (dest (next i)))
    (s : Fin a → ℕ)
    (upper : ∀ i, y i ≤ M i*d i)
    (cycle : ∀ i, (y i:ℤ)-y (next.symm i) =
      (M i*d i : ℕ) -
        (((e (c:=c) (M:=M) next (dest i)*k (b:=b) (M:=M) (dest i) : ℕ):ℤ) -
          N (r:=r) (M:=M) next (dest i)) - s (dest i))
    (margin : ∀ g, M (firstSource dest g)+M (secondSource next dest g)+s g+
      (e (c:=c) (M:=M) next g-1)*height (d:=d) next dest g < N (r:=r) (M:=M) next g+e (c:=c) (M:=M) next g) :
    GridSpan a b c r := by
  classical
  let Q := Receiving D next dest
  let len := rPred D next dest
  have budgets (g : Fin a) :
      let deriv := M (firstSource dest g)*d (firstSource dest g)-y (firstSource dest g) +
        y (secondSource next dest g)
      e (c:=c) (M:=M) next g * k (b:=b) (M:=M) g ≤ N (r:=r) (M:=M) next g+deriv ∧
      M (firstSource dest g)+M (secondSource next dest g)+deriv+
        (e (c:=c) (M:=M) next g-1)*height (d:=d) next dest g <
          e (c:=c) (M:=M) next g * (k (b:=b) (M:=M) g+1) := by
    apply receiver_budget_sharp (upper (firstSource dest g)) _ (margin g)
    have hh := cycle (firstSource dest g)
    rw [dest.apply_symm_apply] at hh
    exact hh
  have layouts (g : Fin a) : ∃ L : Layout (Q g) (fun p => len g p+1) r (e (c:=c) (M:=M) next g),
      L.label = labels D next dest roster noFix g ∧ L.middle = (fun p v => middle D next dest p v) ∧
        ∀ h, L.load h ≤ k (b:=b) (M:=M) g := by
    apply build_sharp_receiver_seats (fun p => len g p+1) _ _ (H:=height (d:=d) next dest g)
    · intro p
      cases p with
      | inl p =>
        have h := (room (firstSource dest g)).1
        rw [dest.apply_symm_apply] at h
        exact ((D _).fits p).trans h
      | inr p =>
        have h := (room (secondSource next dest g)).2
        rw [next.apply_symm_apply,dest.apply_symm_apply] at h
        exact ((D _).fits p).trans h
    · intro p v
      refine (physical_middle_bound _ _ v).trans ?_
      cases p
      · exact Nat.succ_le_succ (le_max_left _ _)
      · exact Nat.succ_le_succ (le_max_right _ _)
    · rw [middle_sum]
      exact (budgets g).2
  choose L hl hm hc using layouts
  refine grid_of_receiver_design roster next noFix bm ct full Q len L hc ?_
    (commonCenter (raw D roster)) (commonOrder (raw D roster)) (commonOrder_injective _) (commonInk (raw D roster) (paint D next dest)) ?_
  · intro g
    refine layout_mass_of_derivative_counts (L g) (N (r:=r) (M:=M) next g) (k (b:=b) (M:=M) g)
      (fun p v => degrees D next dest p v) ?_ ?_
    · intro p v
      rw [hm]
      exact physical_middle_count _ _ _
    · rw [derivative_sum]
      exact (budgets g).1
  · intro g
    exact paired_design D next dest roster g noFix outside bal (L g) (hl g) (hm g)

#print axioms grid_of_paired_donors_sharp
end
end RectangularH3.SmallWide.Near134

namespace RectangularH3.SmallWide.Near134
open RectangularH3.SmallWide.Near133 RectangularH3.EarlyTransport46
open scoped BigOperators Nat
noncomputable section

structure SharpFlexiblePure (a b c : ℕ) (off : Fin a) (y s : Fin a→ℕ) : Prop where
  shiftLo : 2≤off.val
  shiftHi : off.val+2≤a
  depth : ∀ i, 2≤degree a b c i
  width : ∀ i, degree a b c i+2≤roomMin a b c off i
  reserve : ∀ i, 2*degree a b c i+3≤owners a b c i
  fill : ∀ i, (owners a b c i-(2*degree a b c i+3)) ⌈/⌉ (roomMin a b c off i) ≤
    (owners a b c i-(2*degree a b c i+3))/(degree a b c i+1)
  bound : ∀ i, 2≤y i ∧ y i+2≤owners a b c i*degree a b c i
  equation : ∀ i, (y i:ℤ)-y ((finRotate a).symm i) =
    (owners a b c i*degree a b c i : ℕ) - demand a b c (finCycle off i) - s (finCycle off i)
  margin : ∀ g, owners a b c (firstSource (finCycle off) g)+
      owners a b c (secondSource (finRotate a) (finCycle off) g)+s g+
      (slots a b c g-1)*height (d:=degree a b c) (finRotate a) (finCycle off) g <
    N (r:=rank a b c) (M:=owners a b c) (finRotate a) g+slots a b c g

theorem grid_of_sharp_flexible_pure {n b c : ℕ}
    (ha : 12≤n+1) (hb : 65≤b)
    (hc₁ : ((n+1)+b-2)+5≤c) (hc₂ : c+6≤2*((n+1)+b-2))
    (off : Fin (n+1)) (y s : Fin (n+1)→ℕ) (h : SharpFlexiblePure (n+1) b c off y s) :
    GridSpan (n+1) b c (expected (n+1) b c) := by
  classical
  have ha2 : 2≤n+1 := by omega
  obtain ⟨bm,ct,full⟩ := near_head_bounds ha hb hc₁ hc₂
  let A := n+1
  let M := owners A b c
  let d := degree A b c
  let w := roomMin A b c off
  let R := rank A b c
  let rot := finRotate A
  let dest := finCycle off
  have hcard : Fintype.card (Σ i, Fin (M i)) = Fintype.card (Fin R) := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using balanced_owner_total100 (R:=R) (by omega : 0<A)
  let roster := Fintype.equivOfCardEq hcard
  let D (i : Fin A) : DonorPacketPlan (d i) (w i) (M i) (y i) := Classical.choice
    (donor_packets_of_scalar (h.depth i) (h.width i) (h.reserve i) (h.fill i) (h.bound i).1 (h.bound i).2)
  have hu (i : Fin A) : y i≤M i*d i := le_trans (Nat.le_add_right _ 2) (h.bound i).2
  refine grid_of_paired_donors_sharp D rot dest roster (rotate_no_fix100 ha2)
    (shift_outside off h.shiftLo h.shiftHi) bm ct full ?_ ?_ s hu h.equation h.margin
  · intro i
    have hi := full (rot i)
    change b≤M (rot i)+M (rot.symm (rot i)) at hi
    rw [rot.symm_apply_apply] at hi
    have hm := bm (rot i)
    change M (rot i)≤b at hm
    change b-M (rot i)+(M i+M (rot i)-b) = M i
    omega
  · intro i
    exact ⟨min_le_left _ _,min_le_right _ _⟩


def y1365104 (i : Fin 13) : ℕ :=
  ([2,13,30,30,30,2,13,30,30,30,30,30,30] : List ℕ)[i.val]!
def slack1365104 (i : Fin 13) : ℕ :=
  ([20,11,0,0,10,20,11,0,0,10,20,11,27] : List ℕ)[i.val]!

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem witness1365104 : SharpFlexiblePure 13 65 104 2 y1365104 slack1365104 := by
  constructor <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem balanced148_misses1365104 : selectPure (n:=12) 65 104 = none := by decide

theorem grid1365104_sharp : GridSpan 13 65 104 (expected 13 65 104) :=
  grid_of_sharp_flexible_pure (n:=12) (by decide) (by decide) (by decide) (by decide)
    _ _ _ witness1365104

#print axioms grid_of_sharp_flexible_pure
#print axioms grid1365104_sharp
#print axioms balanced148_misses1365104
end
end RectangularH3.SmallWide.Near134
