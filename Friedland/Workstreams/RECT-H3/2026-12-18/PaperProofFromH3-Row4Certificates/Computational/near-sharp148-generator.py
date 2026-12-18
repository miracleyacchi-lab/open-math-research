from pathlib import Path
print('''import NearScan134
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
''')
s=Path('/tmp/h3-near134-compose/NearFiniteSeats134.lean').read_text()
s=s[s.index('namespace '):].replace('build_finite_receiver_seats','build_sharp_receiver_seats').replace(' + e*H ≤ e*K',' + (e-1)*H < e*(K+1)').replace('aggregate_capacity_for_placement','aggregate_capacity_sharp')
print(s)
print('''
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
''')
s=Path('/tmp/h3-near134-compose/NearPairedGrid134.lean').read_text()
s=s[s.index('include D roster in'):].replace('grid_of_paired_donors','grid_of_paired_donors_sharp')
s=s.replace('e (c:=c) (M:=M) next g*height (d:=d) next dest g ≤ N (r:=r) (M:=M) next g','(e (c:=c) (M:=M) next g-1)*height (d:=d) next dest g < N (r:=r) (M:=M) next g+e (c:=c) (M:=M) next g')
s=s.replace('e (c:=c) (M:=M) next g*height (d:=d) next dest g ≤\n          e (c:=c) (M:=M) next g * k (b:=b) (M:=M) g','(e (c:=c) (M:=M) next g-1)*height (d:=d) next dest g <\n          e (c:=c) (M:=M) next g * (k (b:=b) (M:=M) g+1)')
s=s.replace('apply receiver_budget','apply receiver_budget_sharp').replace('build_finite_receiver_seats','build_sharp_receiver_seats').replace('#print axioms paired_design\n','')
print(s)
