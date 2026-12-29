import Flight861
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange Mini.Flight
set_option Elab.async false
set_option maxHeartbeats 15600000
set_option maxRecDepth 155000
variable {a b j e x y l c s : ℕ}

def atlas862 : Prop := ∀ s l:ℕ, 8≤s → s≤11 → Mini.Flight.first s≤l → l≤215 → page s l=true

theorem table862 (lib:atlas862) (ha:48≤a) (ab:a≤b) (cc:2*L a b<c+54)
    (lt:L a b≤215) (big:8*L a b<deficit a b c) (hi:deficit a b c+72<12*L a b)
    (edge:L a b+5≤c) (long:Mini.Flight.first ((deficit a b c+72)/L a b)≤L a b)
    (top:c=expected a b c*L a b/deficit a b c) : GridSpan a b c (expected a b c) := by
  let l:=L a b
  let e:=deficit a b c
  let s:=(e+72)/l
  have ll:l+2=a+b:=by unfold l L;omega
  have pos:0<l:=by omega
  have hs:8≤s:=(Nat.le_div_iff_mul_le pos).mpr (by unfold l e;omega)
  have ht:s<12:=(Nat.div_lt_iff_lt_mul pos).mpr hi
  have p:=lib s l hs (by omega) long lt
  simp only [page,Bool.or_eq_true,decide_eq_true_eq] at p
  have t:=p.resolve_left (not_or.mpr ⟨not_lt.mpr long,not_lt.mpr lt⟩)
  have u:=List.all_eq_true.mp t (a-48) (List.mem_range.mpr (by unfold l at ll;omega))
  rw [Nat.sub_add_cancel ha] at u
  simp only [row,show l+2-a=b by omega,Bool.or_eq_true,decide_eq_true_eq] at u
  have lp:107≤l:=by
    change Mini.Flight.first s≤l at long
    unfold Mini.Flight.first at long
    split_ifs at long <;> omega
  change 2*l<c+54 at cc
  change 8*l<e at big
  have eq:expected a b c+e=a*b:=by unfold e deficit at *;omega
  have h:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  change c*a*b≤expected a b c*(c+l) at h
  have price:c*e≤expected a b c*l:=by nlinarith only [h,congrArg (fun t=>t*c) eq]
  have z:c=(a*b-e)*l/e:=by rw [show a*b-e=expected a b c by omega];exact top
  have st:Path861 a b c l e:=⟨ha,ab,rfl,rfl,lp,big,by change e+72<12*l at hi;omega,by omega,eq,price,z⟩
  have low:s*l≤e+72:=Nat.div_mul_le_self _ _
  have high:e+72<(s+1)*l:=(Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have spare:e≤a*b*l/(3*l-53):=by
    apply (Nat.le_div_iff_mul_le (by omega:0<3*l-53)).mpr
    have h1:=Nat.mul_le_mul_left e (show 3*l-53≤c+l by omega)
    nlinarith only [h1,price,congrArg (fun t=>t*l) eq]
  have q:=u.resolve_left (by omega)
  exact walk861 st (by omega) (by omega) (by omega) 8 q

theorem small862 (lib:atlas862) (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (big:8*L a b<deficit a b c) (bad:¬GridSpan a b c (expected a b c)) :
    L a b<Mini.Flight.first ((deficit a b c+72)/L a b) := by
  by_contra! long
  have hi:deficit a b c+72<12*L a b:=by
    by_contra! g
    exact bad (high854 st ha edge g)
  have cc:2*L a b<c+54:=by
    by_contra! g
    exact bad (lower757 ha st.ordered₁ edge g)
  have lt:=(bound821 st ha edge ⟨cc,big,by omega⟩ bad).1
  obtain ⟨le,eq⟩:=top709 (c:=c) ha st.ordered₁ (by omega) (by omega)
  let x:=expected a b c*L a b/deficit a b c
  have ex : deficit a b x=deficit a b c:=by unfold deficit;rw [eq]
  have xtop : x=expected a b x*L a b/deficit a b x:=by rw [eq,ex]
  change c≤x at le
  have grid:=table862 (c:=x) lib ha st.ordered₁ (by omega) lt (by rw [ex];omega)
    (by rw [ex];omega) (by omega) (by rw [ex];exact long) xtop
  exact bad (grid_on_smaller_critical_plateau le eq.symm (complex_of_grid grid))
#print axioms small862
end RectangularH3.Upper.Ridge.Fine
