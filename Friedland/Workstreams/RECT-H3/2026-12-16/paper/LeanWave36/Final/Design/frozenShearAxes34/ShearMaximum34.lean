import ShearAtomic34

/-! The least possible maximum independent width is *exactly* the
least positive denominator in the closed quota interval. No geometric
existence follows just from this arithmetic characterization. -/
namespace RectangularH3.PencilBudget31

private theorem sum_copies (k v : Nat) : (List.replicate k v).sum=k*v := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem quota_of_slope {N L c r d q : Nat} (hd : 0<d)
    (pay : d*N≤d*r+q*L) (rate : c*q≤d*r) :
    ∃ P, Quotas N L c r P ∧ ∀ x ∈ P, 0<x.1 ∧ x.1≤d := by
  let k := c/d
  let u := c%d
  let p := r-k*q
  let B := List.replicate k (d,q)
  have he : u+d*k=c := Nat.mod_add_div c d
  have hu : u<d := Nat.mod_lt c hd
  have m1 : (B.map Prod.fst).sum=k*d := by unfold B;rw [List.map_replicate];exact sum_copies _ _
  have m2 : (B.map Prod.snd).sum=k*q := by unfold B;rw [List.map_replicate];exact sum_copies _ _
  have rate' : u*q+d*(k*q)≤d*r := by rw [←Nat.mul_assoc,←Nat.add_mul,he];exact rate
  have hk : k*q≤r := by
    apply Nat.le_of_mul_le_mul_left _ hd
    omega
  have eq : p+k*q=r := Nat.sub_add_cancel hk
  have hp : u*q≤d*p := by rw [←eq,Nat.mul_add] at rate';omega
  have tail : u*N≤u*r+p*L := by
    have X := Nat.mul_le_mul_left u pay
    have Y := Nat.mul_le_mul_right L hp
    rw [Nat.mul_add,Nat.mul_left_comm u d N,Nat.mul_left_comm u d r,←Nat.mul_assoc u q] at X
    rw [Nat.mul_assoc d p L] at Y
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [Nat.mul_add]
    omega
  have B0 (x) (hx : x∈B) : x=(d,q) := (List.mem_replicate.mp hx).2
  rw [Nat.mul_comm d k] at he
  by_cases hn : u=0
  · refine ⟨B,⟨by omega,by omega,?_⟩,?_⟩
    · intro x h;rw [B0 x h];exact pay
    intro x h;rw [B0 x h];exact ⟨hd,Nat.le_refl _⟩
  refine ⟨(u,p)::B,⟨?_,?_,?_⟩,?_⟩
  · simp only [List.map_cons,List.sum_cons,m1];exact he
  · simp only [List.map_cons,List.sum_cons,m2];omega
  · intro x h
    rcases List.mem_cons.mp h with hx|hx
    · rw [hx];exact tail
    rw [B0 x hx];exact pay
  intro x h
  rcases List.mem_cons.mp h with hx|hx
  · rw [hx];exact ⟨by omega,by omega⟩
  rw [B0 x hx];exact ⟨hd,Nat.le_refl _⟩

theorem quota_max_iff {N L c r W : Nat} (hc : 0<c) :
    (∃ P, Quotas N L c r P ∧ ∀ x ∈ P, 0<x.1 ∧ x.1≤W) ↔
      ∃ d q, 0<d ∧ d≤W ∧ d*N≤d*r+q*L ∧ c*q≤d*r := by
  constructor
  · rintro ⟨P,H,B⟩
    apply Classical.byContradiction
    intro bad
    have slope (x) (hx : x∈P) : x.1*r<c*x.2 := Nat.lt_of_not_ge
      (fun h => bad ⟨_,_,(B x hx).1,(B x hx).2,H.2.2 x hx,h⟩)
    have K := (strict_total P (fun x hx => ⟨Nat.le_of_lt (slope x hx),fun _ => slope x hx⟩)).2
    rw [H.1] at K
    exact (Nat.not_le_of_gt (K hc)) (Nat.mul_le_mul_left c H.2.1)
  rintro ⟨d,q,hd,hW,pay,rate⟩
  obtain ⟨P,H,B⟩ := quota_of_slope hd pay rate
  exact ⟨P,H,fun x h => ⟨(B x h).1,Nat.le_trans (B x h).2 hW⟩⟩

theorem quota_max_L {N L c r : Nat} (hL : 0<L) (ceil : N*c≤r*(c+L)) :
    ∃ P, Quotas N L c r P ∧ ∀ x ∈ P, 0<x.1 ∧ x.1≤L := by
  apply quota_of_slope (q:=N-r) hL
  · rw [Nat.mul_comm (N-r),←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_sub,Nat.mul_comm c N,Nat.mul_comm c r,Nat.mul_comm L r]
  rw [Nat.mul_add] at ceil
  omega

#print axioms quota_of_slope
#print axioms quota_max_iff
#print axioms quota_max_L
end RectangularH3.PencilBudget31
