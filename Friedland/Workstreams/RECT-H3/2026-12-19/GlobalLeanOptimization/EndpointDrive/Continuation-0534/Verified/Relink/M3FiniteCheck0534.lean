import M3Necessary0534
import EarlyGroupedGate0411
import EarlyActiveGate0338

namespace RectangularH3.Backwards107.M3Check0534
open scoped BigOperators Nat
open EarlyTransport46

theorem high_single {n : ℕ} {M : Fin 7→ℕ} {d : Fin 7→Fin n}
    {A : Fin 7→Fin 7→ℕ} (h : GroupedBudget0411 7 17 29 M d A)
    (i : Fin 7) (hu : M i<2*((d i).val+1)) (hi : 0<M i) :
    ∃ g,0<A i g ∧ ∀ k,A i k=if k=g then M i else 0 := by
  classical
  obtain ⟨g,hg⟩ := positive_row h hi
  have hrow := h.2.1 i
  have hchunk := h.2.2.1 i
  have hzero (k : Fin 7) (hk : k≠g) : A i k=0 := by
    by_contra! hz
    have hkg : A i k+A i g≤M i := by
      calc
        _ ≤ (∑ x ∈ (Finset.univ.erase g),A i x)+A i g := by
          exact Nat.add_le_add_right
            (Finset.single_le_sum (fun x _=>Nat.zero_le (A i x))
              (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)) _
        _ = M i := by rw [Finset.sum_erase_add _ _ (Finset.mem_univ g),hrow]
    have hc := hchunk k
    have hc' := hchunk g
    omega
  have hsum : (∑ k : Fin 7,A i k)=A i g := by
    apply Finset.sum_eq_single g
    · intro k _ hk
      exact hzero k hk
    · simp
  have hAg : A i g=M i := hsum.symm.trans hrow
  refine ⟨g,hg,fun k=>?_⟩
  by_cases hk : k=g
  · simpa [hk] using hAg
  · simp only [hk,if_false,hzero k hk]

theorem high_necessary {n : ℕ} {M : Fin 7→ℕ} {d : Fin 7→Fin n}
    {A : Fin 7→Fin 7→ℕ} (h : GroupedBudget0411 7 17 29 M d A)
    (he : M=owner (fun i=>(d i).val)) (hu : unsplit (fun i=>(d i).val)) :
    ∃ ρ,highFeasible (fun i=>(d i).val) ρ := by
  classical
  let w : Fin 7→ℕ := fun i=>(d i).val
  have hpositive (i : Fin 7) (hi : 2≤w i) : 0<M i := by
    obtain ⟨_,_,_,_,hM,_,_,hclass,_,_,_⟩ := h
    have hc := hclass i
    have hb := hM (finRotate 7 i)
    change 7-M (finRotate 7 i)+w i=M i at hc
    omega
  have hsingle (i : Fin 7) (hi : 2≤w i) :
      ∃ g,0<A i g ∧ ∀ k,A i k=if k=g then M i else 0 := by
    apply high_single h i
    · rw [he]
      exact hu i hi
    · exact hpositive i hi
  let ρ (i : Fin 7) : Fin 7 := if hi : 2≤w i then Classical.choose (hsingle i hi) else 0
  have hp (i : Fin 7) (hi : 2≤w i) : 0<A i (ρ i) := by
    unfold ρ
    rw [dif_pos hi]
    exact (Classical.choose_spec (hsingle i hi)).1
  have ha (i : Fin 7) (hi : 2≤w i) (g : Fin 7) :
      A i g=if g=ρ i then M i else 0 := by
    unfold ρ
    rw [dif_pos hi]
    exact (Classical.choose_spec (hsingle i hi)).2 g
  let low (g : Fin 7) := ∑ i : Fin 7,if w i=1 then A i g else 0
  have hsplit (g : Fin 7) :
      (∑ i : Fin 7,w i*A i g)=highMass M w ρ g+low g := by
    unfold highMass low
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 2≤w i
    · rw [ha i hi]
      have hn : w i≠1 := by omega
      by_cases hg : ρ i=g
      · simp [hi,hg,hn]
      · have hh : g≠ρ i := Ne.symm hg
        simp [hi,hg,hh,hn]
    · have hw : w i=0 ∨ w i=1 := by omega
      rcases hw with hz|ho
      · simp [hz]
      · simp [ho]
  have hn (g : Fin 7) : residual M w ρ g≤low g := by
    have hd := need_le_weight h g
    change need M g≤∑ i : Fin 7,w i*A i g at hd
    rw [hsplit] at hd
    unfold residual
    omega
  have hlow (g : Fin 7) : low g≤lowCap M w g := by
    unfold low lowCap
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : w i=1
    · by_cases hz : A i g=0
      · simp [hi,hz]
      · have he' := positive_edge h i g (Nat.pos_of_ne_zero hz)
        change eligible M w i g at he'
        have hb : A i g≤M i := by
          rw [←h.2.1 i]
          exact Finset.single_le_sum (fun k _=>Nat.zero_le (A i k)) (Finset.mem_univ g)
        simpa [hi,he'] using hb
    · simp [hi]
  have hlowTotal : (∑ g : Fin 7,low g)=lowTotal M w := by
    unfold low lowTotal
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : w i=1
    · simp [hi,h.2.1 i]
    · simp [hi]
  refine ⟨ρ,?_⟩
  unfold highFeasible
  change (∀ i,2≤w i→eligible (owner w) w i (ρ i)) ∧ _ ∧ _
  rw [←show M=owner w from he]
  exact ⟨fun i hi=>positive_edge h i (ρ i) (hp i hi),
    fun g=>(hn g).trans (hlow g),
    (Finset.sum_le_sum (fun g _=>hn g)).trans_eq hlowTotal⟩

#print axioms high_necessary
end RectangularH3.Backwards107.M3Check0534

namespace RectangularH3.Backwards107.M3Check0534
open scoped BigOperators Nat

def placements (w : Fin 7→ℕ) : List (Fin 7)→List (Fin 7→Fin 7)
  | [] => [fun _=>0]
  | i::xs =>
    if 2≤w i then
      ((List.finRange 7).filter fun g=>decide (eligible (owner w) w i g)).flatMap
        fun g => (placements w xs).map fun q=>Function.update q i g
    else placements w xs

theorem placements_cover (w : Fin 7→ℕ) (ρ : Fin 7→Fin 7)
    (hρ : ∀ i,2≤w i→eligible (owner w) w i (ρ i)) (xs : List (Fin 7)) :
    ∃ q ∈ placements w xs,∀ i∈xs,2≤w i→q i=ρ i := by
  classical
  induction xs with
  | nil =>
    refine ⟨fun _=>0,by simp [placements],?_⟩
    simp
  | cons i xs ih =>
    obtain ⟨q,hq,he⟩ := ih
    by_cases hi : 2≤w i
    · refine ⟨Function.update q i (ρ i),?_,?_⟩
      · simp only [placements,hi,if_true,List.mem_flatMap]
        exact ⟨ρ i,by simp [hρ i hi],List.mem_map.mpr ⟨q,hq,rfl⟩⟩
      · intro j hj hjw
        by_cases hj' : j=i
        · simp [hj']
        · rw [Function.update_of_ne hj']
          exact he j (List.mem_cons.mp hj |>.resolve_left hj') hjw
    · refine ⟨q,by simpa [placements,hi] using hq,?_⟩
      intro j hj hjw
      have hne : j≠i := by intro e;subst j;exact hi hjw
      exact he j (List.mem_cons.mp hj |>.resolve_left hne) hjw

theorem highFeasible_congr (w : Fin 7→ℕ) (ρ q : Fin 7→Fin 7)
    (h : ∀ i,2≤w i→q i=ρ i) (hr : highFeasible w ρ) :
    highFeasible w q := by
  have he (g : Fin 7) : highMass (owner w) w q g=highMass (owner w) w ρ g := by
    unfold highMass
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 2≤w i
    · rw [h i hi]
    · simp [hi]
  have he' (g : Fin 7) : residual (owner w) w q g=residual (owner w) w ρ g := by
    unfold residual
    rw [he]
  obtain ⟨h1,h2,h3⟩ := hr
  refine ⟨fun i hi=>by rw [h i hi];exact h1 i hi,?_ ,?_⟩
  · intro g
    rw [he']
    exact h2 g
  · simpa only [he'] using h3

def vector (d0 d1 d2 d3 d4 d5 : Fin 5) : Fin 7→ℕ :=
  ![d0.val,d1.val,d2.val,d3.val,d4.val,d5.val,
    9-(d0.val+d1.val+d2.val+d3.val+d4.val+d5.val)]

def check (d0 d1 d2 d3 d4 d5 : Fin 5) : Bool :=
  let s := d0.val+d1.val+d2.val+d3.val+d4.val+d5.val
  let w := vector d0 d1 d2 d3 d4 d5
  if 5≤s ∧ s≤9 then
    if ownerValid w then
       decide (unsplit w) && !(placements w (List.finRange 7)).any (fun q=>decide (highFeasible w q))
    else true
  else true

theorem check_sound {d0 d1 d2 d3 d4 d5 : Fin 5}
    (hs : 5≤d0.val+d1.val+d2.val+d3.val+d4.val+d5.val ∧
      d0.val+d1.val+d2.val+d3.val+d4.val+d5.val≤9)
    (hv : ownerValid (vector d0 d1 d2 d3 d4 d5))
    (hc : check d0 d1 d2 d3 d4 d5=true) :
    unsplit (vector d0 d1 d2 d3 d4 d5) ∧
      ¬∃ρ,highFeasible (vector d0 d1 d2 d3 d4 d5) ρ := by
  unfold check at hc
  dsimp only at hc
  rw [if_pos hs,if_pos hv] at hc
  have hc' := Bool.and_eq_true_iff.mp hc
  refine ⟨of_decide_eq_true hc'.1,?_⟩
  rintro ⟨ρ,hρ⟩
  let w := vector d0 d1 d2 d3 d4 d5
  obtain ⟨q,hq,he⟩ := placements_cover w ρ hρ.1 (List.finRange 7)
  have hq' : highFeasible w q :=
    highFeasible_congr w ρ q (fun i hi=>he i (by simp) hi) hρ
  have ha : (placements w (List.finRange 7)).any (fun q=>decide (highFeasible w q))=true :=
    List.any_eq_true.mpr ⟨q,hq,by simpa using hq'⟩
  have hz := hc'.2
  change (!(placements w (List.finRange 7)).any (fun q=>decide (highFeasible w q)))=true at hz
  rw [ha] at hz
  simp at hz

#print axioms check_sound
end RectangularH3.Backwards107.M3Check0534

namespace RectangularH3.Backwards107
open scoped BigOperators Nat
open EarlyTransport46

/-- Single-packet active delivery is exactly a special grouped delivery
on the same labels and owner word. -/
theorem active_hit_implies_grouped_0534 {a b c : ℕ} :
    activePermutationHit0338 a b c → activeGroupedHit0411 a b c := by
  classical
  rintro ⟨M,ρ,hR,hleg,hpacket,hM,hct,hfull,hsize,hslot,hX⟩
  let w := activeWidth0338 M b
  let d (i : Fin a) : Fin (b+1) := ⟨w i,by
    have hp := hpacket i
    have hb := hM i
    change w i+1≤M i at hp
    omega⟩
  let A (i g : Fin a) : ℕ := if g=ρ i then M i else 0
  have hd (i : Fin a) : (d i).val=w i := rfl
  have hrow (i : Fin a) : (∑ g,A i g)=M i := by simp [A]
  have hq (j : Fin (b+1)) (g : Fin a) :
      groupedQuota0411 d A j g=if d (ρ.symm g)=j then M (ρ.symm g) else 0 := by
    unfold groupedQuota0411
    rw [Finset.sum_eq_single (ρ.symm g)]
    · simp [A]
    · intro i _ hi
      have hne : g≠ρ i := by
        intro hh
        apply hi
        rw [hh,Equiv.symm_apply_apply]
      simp [A,hne]
    · simp
  refine ⟨M,b+1,d,A,hR,hrow,?_,?_,hM,hct,hfull,?_,?_,?_,?_⟩
  · intro i g
    by_cases he : g=ρ i
    · right
      simpa [A,he,hd,w] using hpacket i
    · left
      simp [A,he]
  · intro i g hg
    by_cases he : g=ρ i
    · simpa [he] using hleg i
    · simp [A,he] at hg
  · intro i
    have hb := hM (finRotate a i)
    have hf := hfull (finRotate a i)
    rw [Equiv.symm_apply_apply] at hf
    simp only [hd,w,activeWidth0338]
    omega
  · intro g j hp
    rw [hq] at hp
    by_cases he : d (ρ.symm g)=j
    · rw [←he,hd]
      exact hsize g
    · simp [he] at hp
  · intro g
    dsimp only
    let t := c-(M g+M ((finRotate a).symm g))
    have ht : 0<t := by dsimp [t];have := hct g;omega
    change (∑ j : Fin (b+1),(j.val+1)*((groupedQuota0411 d A j g+t-1)/t))≤b-M g
    simp_rw [hq]
    rw [Finset.sum_eq_single (d (ρ.symm g))]
    · simp only [if_true,hd]
      exact hslot g
    · intro j _ hj
      simp [Ne.symm hj,ht]
    · simp
  · intro g
    dsimp only
    simp_rw [hq]
    rw [Finset.sum_eq_single (d (ρ.symm g))]
    · simp only [if_true,hd]
      exact hX g
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

#print axioms active_hit_implies_grouped_0534
end RectangularH3.Backwards107
