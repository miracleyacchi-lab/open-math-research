import U3U5TheSelectivelyReplayedOriginalV24BankPayloadAndUpperFiveOwnerGateDec27
namespace RectangularH3.Bank29
set_option maxHeartbeats 1000000
/-- In height two at the maximal possible j=a−2 every true tall column
has (P,U,H)=(2,1,2) and every true short column has (1,1,1). This is an
iff, not just a sufficient quota or a five-owner subcase. -/
theorem u2_every_maximal_original_owner_allocation_at_height_two_costs_exactly_two_native_bills_at_arbitrary_width_dec27
 {a b E:ℕ}(ha:4≤a)(hb:0<b)(lo:b≤E+(a-2))(hi:E+(a-2)<2*b):
 Feasible a b E (a-2) ↔ 2*(a-2)≤b-1 ∧ a*(a-2)≤E+a-3:=by
 let j:=a-2
 let x:=(E+j)%b
 let y:=b-(x+1)
 have aj:j+2=a:=by dsimp only[j];omega
 have wide:(E+j)/b=1:=by
  have l:1≤(E+j)/b:=(Nat.le_div_iff_mul_le hb).mpr (by simpa only[one_mul] using lo)
  have h:(E+j)/b<2:=(Nat.div_lt_iff_lt_mul hb).mpr hi
  omega
 have xb:x<b:=Nat.mod_lt _ hb
 have xy:x+y=b-1:=by dsimp[y];omega
 have xx:b+x=E+j:=by
  have t:=Nat.div_add_mod (E+j) b
  rw[wide,Nat.mul_one] at t;exact t
 have p2:P a j 2 2=2:=by simp [P,V] <;> omega
 have p1:P a j 2 1=1:=by simp [P,V] <;> omega
 have u2:U a j 2 2=1:=by simp [U,V] <;> omega
 have u1:U a j 2 1=1:=by simp [U,V] <;> omega
 have h2:H a j 2 2=2:=by simp [H,V,p2,u2] <;> omega
 have h1:H a j 2 1=1:=by simp [H,V,p1,u1] <;> omega
 have ap:after 2 x y (P a j 2)=2*x+y:=by change x*P a j 2 2+y*P a j 2 1=_;rw[p2,p1,Nat.mul_one,Nat.mul_comm x 2]
 have au:after 2 x y (U a j 2)=x+y:=by change x*U a j 2 2+y*U a j 2 1=_;rw[u2,u1,Nat.mul_one,Nat.mul_one]
 have ah:after 2 x y (H a j 2)=2*x+y:=by change x*H a j 2 2+y*H a j 2 1=_;rw[h2,h1,Nat.mul_one,Nat.mul_comm x 2]
 have bill:j*j+2*j=a*j:=by rw[←aj,Nat.add_mul]
 have rem:a-(j+1)=1:=by omega
 change Feasible a b E j ↔ _
 unfold Feasible
 dsimp only
 rw[wide]
 change (2≤2 ∧ 2≤a ∧ 1+(j+1-2)*(2-1)≤a ∧ (0<y→1+(j+1-(2-1))*(2-1)≤a) ∧
  j*j≤after 2 x y (P a j 2) ∧ j*2*(a-(j+1))≤after 2 x y (U a j 2) ∧
  j*j+j*2*(a-(j+1))≤after 2 x y (H a j 2)) ↔ 2*j≤b-1 ∧ a*j≤E+a-3
 rw [ap,au,ah,rem,Nat.mul_one,Nat.mul_comm j 2,bill]
 omega
/-- In these two actual branches there is no remaining bank construction
or existential row/quota test: just the two original integer bills and
the SAME native 49/50 test on the full pivot. -/
theorem u2_whole_height_two_full_pivot_stratum_from_the_two_exact_integer_bills_and_one_original_flat_or_clipped_gate_dec27
 {a b c:ℕ}(st:RectangularH3.Strict a b c)(ha:7≤a)
 (lo:b≤RectangularH3.deficit a b c+(a-2))(hi:RectangularH3.deficit a b c+(a-2)<2*b)
 (slots:2*(a-2)≤b-1)(area:a*(a-2)≤RectangularH3.deficit a b c+a-3)
 (test:Test a b c (RectangularH3.expected a b c) (a-1) ∨ RectangularH3.V24U2.Test a b c (RectangularH3.expected a b c) (a-1)):
 RectangularH3.GridSpan a b c (RectangularH3.expected a b c):=by
 have q:= (u2_every_maximal_original_owner_allocation_at_height_two_costs_exactly_two_native_bills_at_arbitrary_width_dec27 (by omega:4≤a) (by have h:=st.ordered₁;omega:0<b) lo hi).mpr ⟨slots,area⟩
 apply apply89 st (j:=a-2)
 refine ⟨ha,by omega,q,?_⟩
 simpa only[show a-2+1=a-1 by omega] using test
end RectangularH3.Bank29
