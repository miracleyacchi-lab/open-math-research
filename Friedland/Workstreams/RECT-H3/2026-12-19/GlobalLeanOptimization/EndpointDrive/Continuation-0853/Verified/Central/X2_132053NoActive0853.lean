import ActivePotentialMonotone1320530853
import EarlyActiveGate0338
import Plateau
namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

private theorem active_zmin_le1320530853 {p q z x : ℕ}
    (hx : 0<x) (hxt : x<20) (hzt : z<20) (hfull : 20≤z+x)
    (hX : (20-x)*(53-x-z)≤165-x-z+(p+q-20)*p) :
    activeZmin1320530853 p q x≤z := by
  let d:=p+q-20
  let K:=20-x
  let N:=K*(53-x)+x-(165+d*p)
  have hk : 1≤K := by dsimp only [K]; omega
  have hs : 53-x-z+z=53-x := by omega
  have hsplit : K*(53-x-z)+K*z=K*(53-x) := by rw [←Nat.mul_add,hs]
  have hplus : (K-1)*z+z=K*z := by
    calc
      (K-1)*z+z=(K-1)*z+1*z := by simp
      _=(K-1+1)*z := (Nat.add_mul _ _ _).symm
      _=K*z := by rw [Nat.sub_add_cancel hk]
  have hZ : N≤(K-1)*z := by
    change K*(53-x-z)≤165-x-z+d*p at hX
    dsimp only [N]
    omega
  have hbase : K≤z := by dsimp only [K]; omega
  have hceil : (N+(K-1)-1)/(K-1)≤z := by
    by_cases h1 : K=1
    · simp [h1]
    · have hpos : 0<K-1 := by omega
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul hpos).2
      change N+(K-1)-1<(z+1)*(K-1)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm z]
      omega
  exact max_le hbase hceil

private theorem active_potential_edge_sound1320530853 (p q z x : Fin 20)
    (hp : 0<p.val) (hq : 0<q.val) (hx : 0<x.val)
    (hf : 20≤p.val+q.val) (hfull : 20≤z.val+x.val)
    (hslot : p.val+q.val-20+1≤20-x.val)
    (hX : (20-x.val)*(53-x.val-z.val)≤165-x.val-z.val+(p.val+q.val-20)*p.val) :
    161*(p.val:ℤ)≥activeMonoPhi1320530853 p q-activeMonoPhi1320530853 z x+
      activeMonoPsi1320530853 p-activeMonoPsi1320530853 q+2047 := by
  let z0:=activeZmin1320530853 p.val q.val x.val
  have hzle : z0≤z.val := active_zmin_le1320530853 hx x.isLt z.isLt hfull hX
  have hz : z0<20 := lt_of_le_of_lt hzle z.isLt
  let Z : Fin 20 := ⟨z0,hz⟩
  have hZ : 20≤Z.val+x.val := by
    have hh : 20-x.val≤z0 := Nat.le_max_left _ _
    change 20≤z0+x.val
    omega
  have hm := active_phi_monotone1320530853 Z z x hx hZ hzle
  have h := active_min_edges1320530853 p q x
  unfold activeMinEdge1320530853 at h
  dsimp only at h
  rw [dif_pos hz] at h
  have h' := h hp hq hx hf hslot
  change 161*(p.val:ℤ)≥activeMonoPhi1320530853 p q-activeMonoPhi1320530853 Z x+
      activeMonoPsi1320530853 p-activeMonoPsi1320530853 q+2047 at h'
  omega

/-- Exact contradiction for arbitrary old Active owner multiplicities and
arbitrary legal permutation, not only the balanced word. The integer
potential cancels on the original cyclic labels and receiver permutation. -/
theorem x2_132053_no_active_permutation0853 :
    ¬ activePermutationHit0338 13 20 53 := by
  classical
  unfold activePermutationHit0338
  rw [show expected 13 20 53=165 by decide +kernel]
  rintro ⟨M,ρ,hR,hleg,hp,hm,ht,hfull,hsize,hslot,hX⟩
  let s:=finRotate 13
  let d:=activeWidth0338 M 20
  have hMlt (i : Fin 13) : M i<20 := by
    have hh:=hp (s.symm i)
    change M (s.symm i)+M (s (s.symm i))-20+1≤M (s.symm i) at hh
    rw [s.apply_symm_apply] at hh
    omega
  have hMpos (i : Fin 13) : 0<M i := by
    have h:=hfull i
    change 20≤M i+M (s.symm i) at h
    have hh:=hMlt (s.symm i)
    omega
  let V:=fun i : Fin 13=> (⟨M i,hMlt i⟩:Fin 20)
  let P:=fun i : Fin 13=>activeMonoPhi1320530853 (V i) (V (s i))
  let Z:=fun i : Fin 13=>activeMonoPhi1320530853 (V (s.symm i)) (V i)
  let B:=fun i : Fin 13=>activeMonoPsi1320530853 (V i)
  have he (i : Fin 13) : P i=Z (s i) := by
    dsimp only [P,Z]
    rw [s.symm_apply_apply]
  have hpSum : (∑ i,P i)=∑ i,Z i := by
    simp_rw [he]
    exact Fintype.sum_equiv s _ _ (fun _=>rfl)
  have hZsum : (∑ i,Z (ρ i))=∑ i,Z i :=
    Fintype.sum_equiv ρ _ _ (fun _=>rfl)
  have hBsum : (∑ i,B (s i))=∑ i,B i :=
    Fintype.sum_equiv s _ _ (fun _=>rfl)
  have hEdge (i : Fin 13) :
      P i-Z (ρ i)+B i-B (s i)+2047≤161*(M i:ℤ) := by
    let g:=ρ i
    let p:=V i
    let q:=V (s i)
    let z:=V (s.symm g)
    let x:=V g
    let t:=53-(M g+M (s.symm g))
    let K:=20-M g
    have hFullSource : 20≤p.val+q.val := by
      have hh:=hfull (s i)
      change 20≤M (s i)+M (s.symm (s i)) at hh
      rw [s.symm_apply_apply] at hh
      change 20≤M i+M (s i)
      omega
    have hFullTarget : 20≤z.val+x.val := by
      have hh:=hfull g
      change 20≤M g+M (s.symm g) at hh
      change 20≤M (s.symm g)+M g
      omega
    have htp : 0<t := by have hh:=ht g;change M g+M (s.symm g)<53 at hh;dsimp only [t];omega
    have hQ : 1≤(M i+t-1)/t := by
      apply (Nat.le_div_iff_mul_le htp).2
      simp only [Nat.one_mul]
      have hh:=hMpos i
      omega
    have hs:=hslot g
    change (d (ρ.symm g)+1)*((M (ρ.symm g)+t-1)/t)≤K at hs
    rw [show ρ.symm g=i from ρ.symm_apply_apply i] at hs
    have hmul:=Nat.mul_le_mul_left (d i+1) hQ
    simp only [Nat.mul_one] at hmul
    have hslot' : p.val+q.val-20+1≤20-x.val := by
      change d i+1≤K
      omega
    have hX' := hX g
    change ((K*t:ℕ):ℤ)-((165-M g-M (s.symm g):ℕ):ℤ)≤((d (ρ.symm g)*M (ρ.symm g):ℕ):ℤ) at hX'
    rw [show ρ.symm g=i from ρ.symm_apply_apply i] at hX'
    have ht' : 53-M g-M (s.symm g)=t := by dsimp only [t]; omega
    have hXn : (20-x.val)*(53-x.val-z.val)≤165-x.val-z.val+(p.val+q.val-20)*p.val := by
      change K*(53-M g-M (s.symm g))≤165-M g-M (s.symm g)+d i*M i
      rw [ht']
      omega
    exact active_potential_edge_sound1320530853 p q z x (hMpos i) (hMpos (s i))
      (hMpos g) hFullSource hFullTarget hslot' hXn
  have hsum : (∑ i : Fin 13,(P i-Z (ρ i)+B i-B (s i)+2047))≤
      ∑ i : Fin 13,(161*(M i:ℤ)) :=
    Finset.sum_le_sum (fun i _=>hEdge i)
  have hleft : (∑ i : Fin 13,(P i-Z (ρ i)+B i-B (s i)+2047))=26611 := by
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [hpSum,hZsum,hBsum]
    simp
  have hz : (∑ i,(M i:ℤ))=165 := by exact_mod_cast hR
  have hright : (∑ i : Fin 13,(161*(M i:ℤ)))=26565 := by
    rw [←Finset.mul_sum,hz]
    norm_num
  rw [hleft,hright] at hsum
  norm_num at hsum

#print axioms x2_132053_no_active_permutation0853
end RectangularH3.Backwards107
