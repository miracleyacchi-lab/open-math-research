import M2FloorSupport2135V2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace RectangularH3.Gale
noncomputable section
/-- There are x senders, each with p private rows, and y shared rows.
Before sender i have appeared exactly ceil((i+1)y/x) shared rows
and the (i+1)p dedicated rows. This chronological placement achieves
the demanded rank budget, the original FLOOR extra-column allowance,
and disjoint private positions SIMULTANEOUSLY even when p>0. -/
theorem u2_the_actual_row_of_each_true_sender_keeps_its_own_extra_column_and_enough_shared_room_after_all_its_preceding_dedicated_receivers_dec27
 {x y p t s:ℕ}(xp:0<x)(fit:x*t≤y*s):
 let k:=x*(p+1)+y
 let shared:=fun i:ℕ=>((i+1)*y+(x-1))/x
 let sender:=fun i:ℕ=>i*(p+1)+p+shared i
 (∀i:Fin x,sender i<k ∧ x*sender i/k=i.val ∧ (i.val+1)*t≤shared i*s ∧ shared i≤y) ∧
 (∀i j:ℕ,i<j→sender i+p+1≤sender j):=by
 intro k shared sender
 have kx:x≤k:=by dsimp[k];nlinarith only [Nat.zero_le (x*p),Nat.zero_le y]
 have posK:0<k:=lt_of_lt_of_le xp kx
 have sharedBounds(i:ℕ):(i+1)*y≤shared i*x ∧ shared i*x<(i+1)*y+x:=by
   have q:=Nat.div_add_mod ((i+1)*y+(x-1)) x
   have rem:=Nat.mod_lt ((i+1)*y+(x-1)) xp
   have eq:shared i*x+(((i+1)*y+(x-1))%x)=(i+1)*y+(x-1):=by
     simpa only [shared,Nat.mul_comm x] using q
   omega
 have mono:Monotone shared:=by
   intro i j le
   apply Nat.div_le_div_right
   exact Nat.add_le_add_right (Nat.mul_le_mul_right y (Nat.succ_le_succ le)) _
 constructor
 · intro i
   let j:=i.val
   have js:j+1≤x:=i.isLt
   obtain ⟨low,high⟩:=sharedBounds j
   have id0:(sender j+1)*x+(j+1)*y=(j+1)*k+shared j*x:=by dsimp[sender,k];ring
   have lo:j*k≤sender j*x:=by
     have x0:(j+1)*k≤(sender j+1)*x:=by omega
     rw[Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul] at x0
     omega
   have hi:sender j*x<(j+1)*k:=by
     have x0:(sender j+1)*x<(j+1)*k+x:=by omega
     rw[Nat.add_mul (sender j),Nat.one_mul] at x0
     omega
   have hbound:sender j*x<k*x:= lt_of_lt_of_le hi (by simpa only [Nat.mul_comm k] using Nat.mul_le_mul_right k js)
   have capped:shared j≤y:=by
     apply Nat.le_of_lt_succ
     apply Nat.lt_of_mul_lt_mul_right (c:=x)
     rw [Nat.succ_mul]
     apply lt_of_lt_of_le high
     exact Nat.add_le_add_right ((Nat.mul_le_mul_right y js).trans_eq (Nat.mul_comm x y)) x
   have cash:(j+1)*t≤shared j*s:=by
     apply (Nat.mul_le_mul_right_iff xp).mp
     calc
      ((j+1)*t)*x=(j+1)*(x*t):=by ring
      _≤(j+1)*(y*s):=Nat.mul_le_mul_left _ fit
      _≤(shared j*s)*x:=by nlinarith only [Nat.mul_le_mul_right s low]
   exact ⟨Nat.lt_of_mul_lt_mul_right hbound,by rw[Nat.mul_comm x (sender j)];exact Nat.div_eq_of_lt_le lo hi,cash,capped⟩
 · intro i j lt
   have ord:=Nat.mul_le_mul_right (p+1) lt
   have m:=mono (Nat.le_of_lt lt)
   change i*(p+1)+p+shared i+p+1≤j*(p+1)+p+shared j
   rw [Nat.succ_mul] at ord
   omega

/-- All off-diagonal entries may use arbitrary coefficients, restricted
only by real chronological availability. Base-column diagonal entries
are likewise supplied freely, allowing the native own block to be one.
This physical table meets both ORIGINAL prohibitions, not an unrelated
staircase with its own extra-column convention. -/
theorem u2_the_chronological_real_private_and_shared_receiver_coefficients_are_a_literal_original_m2_floor_supported_table_on_all_m_base_slots_and_each_of_the_x_true_sender_extras_dec27
 {V:Type}[Zero V]{x y p t s m:ℕ}(xp:0<x)(fit:x*t≤y*s):
 let k:=x*(p+1)+y
 let shared:=fun i:ℕ=>((i+1)*y+(x-1))/x
 let sender:=fun i:ℕ=>i*(p+1)+p+shared i
 ∀B E:Fin k→Fin (k*m+x)→V,
 M2FloorSupport2135 k m x (fun z c=>
   if c.val<k*m then (if z.val≤c.val/m then B z c else 0)
   else (if z.val≤sender (c.val-k*m) then E z c else 0)):=by
 intro k shared sender B E z col
 have pos:0<k:=by dsimp[k];positivity
 obtain ⟨physical,_⟩:=u2_the_actual_row_of_each_true_sender_keeps_its_own_extra_column_and_enough_shared_room_after_all_its_preceding_dedicated_receivers_dec27 (p:=p) xp fit
 constructor
 · intro early
   have bound:col.val<k*m:=lt_of_lt_of_le early (Nat.mul_le_mul_right m z.isLt.le)
   have mp:0<m:=by by_contra! zero;rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at early;omega
   have dis:¬z.val≤col.val/m:=fun h=>Nat.not_lt_of_ge ((Nat.le_div_iff_mul_le mp).mp h) early
   simp only [bound,if_pos,dis,if_neg]
 · intro base early
   have cx:col.val-k*m<x:=by have e:=col.isLt;omega
   let i:Fin x:=⟨col.val-k*m,cx⟩
   have eq:x*sender i.val/k=i.val:=(physical i).2.1
   have far:¬z.val≤sender (col.val-k*m):=by
     intro h
     have le:x*z.val/k≤x*sender i.val/k:=Nat.div_le_div_right (Nat.mul_le_mul_left x h)
     rw[eq] at le
     change x*z.val/k≤col.val-k*m at le
     omega
   simp only [Nat.not_lt.mpr base,if_neg,far]
end
end RectangularH3.Gale
