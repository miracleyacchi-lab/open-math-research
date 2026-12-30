import FAV24PacketOrders2039
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace RectangularH3.FA2039S

/- The exact V24 balancing bound may be proved without importing the
huge Tiny193 ancestor: minimize the sum of squared true column loads
over existing finite row permutations. A local swap strictly lowers
the minimum if a load spread exceeds the allowed row spread. -/

/-- Actual row permutations with spread bounded by the original maximum
row spread. Every packet still assigns its own distinct positions to
distinct real seats. -/
theorem balancePacketSeats2039 {n e : ℕ} (w : Fin n → Fin e→ℤ) (d : ℤ)
    (hd : 0≤d) (spread : ∀i s t,w i s≤w i t+d) :
    ∃pi : Fin n → Equiv.Perm (Fin e),∀s t,
      (∑i,w i (pi i s))≤(∑i,w i (pi i t))+d := by
  classical
  let load (p : Fin n → Equiv.Perm (Fin e)) (s : Fin e) := ∑i,w i (p i s)
  let cost (p : Fin n → Equiv.Perm (Fin e)) := ∑s,(load p s)^2
  let _ : Nonempty (Fin n → Equiv.Perm (Fin e)) := ⟨fun _=>Equiv.refl _⟩
  obtain ⟨pi,_,mincost⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  refine ⟨pi,?_⟩
  intro s t
  change load pi s≤load pi t+d
  by_contra hn
  have gap : load pi t+d<load pi s := lt_of_not_ge hn
  have ne : s≠t := by
    intro eq
    subst t
    omega
  have existsRow : ∃i,w i (pi i t)<w i (pi i s) := by
    by_contra hn'
    push Not at hn'
    have le0 : load pi s≤load pi t := Finset.sum_le_sum (fun i _=>hn' i)
    omega
  obtain ⟨i,hi⟩ := existsRow
  let delta : ℤ := w i (pi i s)-w i (pi i t)
  have deltaPos : 0<delta := sub_pos.mpr hi
  have deltaLe : delta≤d := by dsimp [delta];have :=spread i (pi i s) (pi i t);omega
  let pi' (j : Fin n) : Equiv.Perm (Fin e) :=
    if j=i then (Equiv.swap s t).trans (pi j) else pi j
  have diff (z : Fin e) :
      load pi' z-load pi z=w i (pi' i z)-w i (pi i z) := by
    unfold load
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp [pi',hj]
    · simp
  have pi's : pi' i s=pi i t := by simp [pi',Equiv.swap_apply_left]
  have pi't : pi' i t=pi i s := by simp [pi',Equiv.swap_apply_right]
  have hs : load pi' s=load pi s-delta := by
    have x := diff s
    rw [pi's] at x
    dsimp [delta]
    omega
  have ht : load pi' t=load pi t+delta := by
    have x := diff t
    rw [pi't] at x
    dsimp [delta]
    omega
  have elsewhere (z : Fin e) (hzs:z≠s) (hzt:z≠t) : load pi' z=load pi z := by
    have h0 : pi' i z=pi i z := by simp [pi',Equiv.swap_apply_of_ne_of_ne hzs hzt]
    have x := diff z
    rw [h0] at x
    omega
  have totalDiff : cost pi'-cost pi =
      ((load pi s-delta)^2-(load pi s)^2)+((load pi t+delta)^2-(load pi t)^2) := by
    unfold cost
    rw [←Finset.sum_sub_distrib]
    calc
      _ = ∑z:Fin e, (if z=s then ((load pi s-delta)^2-(load pi s)^2)
          else if z=t then ((load pi t+delta)^2-(load pi t)^2) else 0) := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hzs:z=s
        · subst z
          simp [hs]
        · by_cases hzt:z=t
          · subst z
            simp [ht,ne.symm]
          · simp [hzs,hzt,elsewhere z hzs hzt]
      _ = _ := by
        have eq : (fun z:Fin e=>
          if z=s then ((load pi s-delta)^2-(load pi s)^2)
          else if z=t then ((load pi t+delta)^2-(load pi t)^2) else 0)=
          (fun z=> (if z=s then ((load pi s-delta)^2-(load pi s)^2) else 0)+
            (if z=t then ((load pi t+delta)^2-(load pi t)^2) else 0)) := by
          funext z
          by_cases hz:z=s
          · subst z
            simp [ne]
          · simp [hz]
        rw [eq,Finset.sum_add_distrib]
        simp
  have gapPos : 0<load pi s-load pi t-delta := by omega
  have gain : 0<delta*(load pi s-load pi t-delta) := mul_pos deltaPos gapPos
  have less : cost pi'<cost pi := by
    have hE : ((load pi s-delta)^2-(load pi s)^2)+
        ((load pi t+delta)^2-(load pi t)^2)=
          -2*(delta*(load pi s-load pi t-delta)) := by ring
    rw [hE] at totalDiff
    omega
  exact (not_lt_of_ge (mincost pi' (Finset.mem_univ _))) less

/-- Original V24 capacity gate: if each row has spread at most d and
the total plus (e-1)d is paid, the actual row permutations have every
seat load at most K. The signed outside-subset variant uses exactly this
lemma as well; no saturation by N≤K e is needed. -/
theorem packetSeatsCapacity2039 {n e : ℕ} (w : Fin n → Fin e→ℕ) (d K : ℕ)
    (spread : ∀i s t,w i s≤w i t+d)
    (paid : (∑i,∑s,w i s)+(e-1)*d≤K*e) :
    ∃pi : Fin n → Equiv.Perm (Fin e),∀s,(∑i,w i (pi i s))≤K := by
  classical
  obtain ⟨pi,span⟩ := balancePacketSeats2039 (fun i s=>(w i s:ℤ)) (d:ℤ)
    (by positivity) (fun i s t=>by exact_mod_cast spread i s t)
  let load (s : Fin e) : ℤ := ∑i,(w i (pi i s):ℤ)
  have total : (∑s,load s)=∑i,∑s,(w i s:ℤ) := by
    unfold load
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Equiv.sum_comp (pi i) (fun s=>(w i s:ℤ))
  refine ⟨pi,?_⟩
  intro s
  have epos : 0<e := Nat.zero_lt_of_lt s.isLt
  have one : (1:ℕ)≤e := by omega
  have hbound : (e:ℤ)*load s≤(∑t,load t)+(e-1:ℕ)*(d:ℤ) := by
    calc
      (e:ℤ)*load s = ∑t:Fin e,load s := by simp
      _ ≤ ∑t:Fin e,(load t+if t=s then 0 else (d:ℤ)) := by
        apply Finset.sum_le_sum
        intro t _
        by_cases ht:t=s
        · simp [ht]
        · simp only [if_neg ht]
          exact span s t
      _ = _ := by
        rw [Finset.sum_add_distrib]
        have hcount : (∑t:Fin e, if t=s then (0:ℤ) else d)=(e-1:ℕ)*(d:ℤ) := by
          have heq : (fun t:Fin e=>if t=s then (0:ℤ) else d)=
              (fun t=> (d:ℤ)-(if t=s then d else 0)) := by
            funext t;by_cases h:t=s <;> simp [h]
          rw [heq,Finset.sum_sub_distrib]
          simp [Nat.cast_sub one,sub_mul]
        rw [hcount]
  rw [total] at hbound
  have paid' : (∑i,∑s,(w i s:ℤ))+((e-1:ℕ):ℤ)*(d:ℤ)≤(K:ℤ)*(e:ℤ) := by
    exact_mod_cast paid
  have hmul : (e:ℤ)*load s≤(e:ℤ)*(K:ℤ) := by
    exact hbound.trans (by simpa only [mul_comm (e:ℤ) (K:ℤ)] using paid')
  have epos' : (0:ℤ)<(e:ℤ) := by exact_mod_cast epos
  have hle : load s≤(K:ℤ) := by
    by_contra hn
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge hn) epos'
    exact (not_lt_of_ge hmul) hh
  unfold load at hle
  exact_mod_cast hle

/-- Exact integer-strengthened V24 gate. A padded packet can have
weight 0 at an unused position and weight d+1 at an occupied position.
The integral maximum still cannot exceed K under the original paid
margin (e-1)d, because a maximum K+1 would force an extra unit after
accounting for spread d+1. -/
theorem packetSeatsCapacityStrict2039 {n e : ℕ} (w : Fin n → Fin e→ℕ) (d K : ℕ)
    (spread : ∀i s t,w i s≤w i t+d+1)
    (paid : (∑i,∑s,w i s)+(e-1)*d≤K*e) :
    ∃pi : Fin n → Equiv.Perm (Fin e),∀s,(∑i,w i (pi i s))≤K := by
  classical
  obtain ⟨pi,span⟩ := balancePacketSeats2039 (fun i s=>(w i s:ℤ)) ((d:ℤ)+1)
    (by omega) (fun i s t=>by
      have h : (w i s:ℤ)≤(w i t:ℤ)+(d:ℤ)+1 := by exact_mod_cast spread i s t
      omega)
  let load (s : Fin e) : ℤ := ∑i,(w i (pi i s):ℤ)
  have total : (∑s,load s)=∑i,∑s,(w i s:ℤ) := by
    unfold load
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Equiv.sum_comp (pi i) (fun s=>(w i s:ℤ))
  refine ⟨pi,?_⟩
  intro s
  have ep : 1≤e := Nat.zero_lt_of_lt s.isLt
  have hbound : (e:ℤ)*load s≤(∑t,load t)+((e-1:ℕ):ℤ)*((d:ℤ)+1) := by
    calc
      (e:ℤ)*load s = ∑t:Fin e,load s := by simp
      _ ≤ ∑t:Fin e,(load t+if t=s then 0 else (d:ℤ)+1) := by
        apply Finset.sum_le_sum
        intro t _
        by_cases ht:t=s
        · simp [ht]
        · simp only [if_neg ht]
          exact span s t
      _ = _ := by
        rw [Finset.sum_add_distrib]
        have hcount :
            (∑t:Fin e,if t=s then (0:ℤ) else (d:ℤ)+1)=((e-1:ℕ):ℤ)*((d:ℤ)+1) := by
          have heq : (fun t:Fin e=>if t=s then (0:ℤ) else (d:ℤ)+1)=
              (fun t=> ((d:ℤ)+1)-(if t=s then (d:ℤ)+1 else 0)) := by
            funext t;by_cases h:t=s <;> simp [h]
          rw [heq,Finset.sum_sub_distrib]
          simp [Nat.cast_sub ep,sub_mul]
        rw [hcount]
  rw [total] at hbound
  have paid' : (∑i,∑s,(w i s:ℤ))+((e-1:ℕ):ℤ)*(d:ℤ)≤(K:ℤ)*(e:ℤ) := by exact_mod_cast paid
  have extra : ((e-1:ℕ):ℤ)*((d:ℤ)+1)=((e-1:ℕ):ℤ)*(d:ℤ)+(e:ℤ)-1 := by
    rw [Nat.cast_sub ep,Nat.cast_one]
    ring
  rw [extra] at hbound
  have hmul : (e:ℤ)*load s≤(e:ℤ)*(K:ℤ)+(e:ℤ)-1 := by
    rw [mul_comm (e:ℤ) (K:ℤ)]
    omega
  have ep0 : 0<e := ep
  have epos' : (0:ℤ)<(e:ℤ) := by exact_mod_cast ep0
  have hle : load s≤(K:ℤ) := by
    by_contra hn
    have hn' : (K:ℤ)+1≤load s := by omega
    have hh := mul_le_mul_of_nonneg_left hn' epos'.le
    rw [mul_add,mul_one] at hh
    omega
  unfold load at hle
  exact_mod_cast hle

#print axioms balancePacketSeats2039
#print axioms packetSeatsCapacity2039
#print axioms packetSeatsCapacityStrict2039
end RectangularH3.FA2039S
