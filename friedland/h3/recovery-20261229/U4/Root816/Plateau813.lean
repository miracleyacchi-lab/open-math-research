import Gate811
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 150000
variable {a b c s : ℕ}

theorem plateau813 (ha:48≤a) (ab:a≤b) (edge:L a b+5≤c)
    (ss:16≤s) (top:s≤17) (cap:b<cut s) (limit:b≤316) (fit:3*s<a)
    (w:3*s*(a-20)≤(a-3*s)*b+216) (miss:s*s≤L a b+3*s+12)
    (cc:2*L a b<c+54) (big:8*L a b<deficit a b c)
    (lo:s*L a b≤deficit a b c+72) (hi:deficit a b c+72<(s+1)*L a b)
    (lastc:c=expected a b c*L a b/deficit a b c) :
    GridSpan a b c (expected a b c) := by
  by_contra bad
  have hs:8≤s:=by omega
  have ht:s≤18:=by omega
  have gapA:3*(s+1)<a:=by
    by_contra! z
    have u:=Nat.mul_le_mul (show a-3*s≤3 by omega) limit
    have v:=Nat.mul_le_mul (show 48≤3*s by omega) (show 28≤a-20 by omega)
    omega
  have squares:=Nat.mul_le_mul ss ss
  have wide:=Nat.mul_le_mul ss (Nat.sub_le_sub_right ss 1)
  have ll:L a b+2=a+b:=by unfold L;omega
  have v:=Nat.mul_le_mul_left s hs
  have lp:106≤L a b:=by omega
  have past:=left784 ha ab (by omega) big bad
  obtain ⟨base,last⟩:=limit784 (by omega:8≤s) (by omega) lp lo hi past
  have hl:216≤L a b:=by omega
  have eq:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have x:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun t=>c*t) eq]
  obtain ⟨j,h,hj,ee,low,high,cost,cash⟩:=select797 hs ht hl base lo hi
  have core:Within s j a b (L a b) (deficit a b c) h:=
    ⟨ab,by omega,w,miss,ll,ee,low,high⟩
  have fl:floor783 s j≤L a b:=by
    unfold floor783
    split
    · omega
    rename_i ne
    have z:j=s+3:=by omega
    have y:= (front797 hs ht hl base).2.2.2
    have hi':h≤L a b+(s+3)*(s+4)+L a b/(s-2)+1:=by
      unfold Fine.high at high
      rw [if_neg ne,z,show s+3+1=s+4 by omega] at high
      exact high
    rw [z,Nat.add_mul] at ee
    exact Nat.sub_le_iff_le_add.mpr (last (by omega))
  obtain ⟨pay,small⟩:=ready797 hs ht hl base cc.le lo hi price hj ee cost cash
  have rich:3*deficit a b c≤2*expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    nlinarith only [price,Nat.mul_le_mul_right (deficit a b c) (show 3*L a b≤2*c by omega)]
  have record:Table809 a b c (L a b) (deficit a b c) j:=
    ⟨ha,ab,edge,big,by omega,by omega,rfl,rfl,lastc,by omega,price⟩
  have plan:=use811 core fl hl record cost bad ss top ha fit cap hj
  exact bad (plan705 (j:=j) (by omega) ab edge (by omega) (by omega) (by omega)
    (by omega) (by omega) plan pay small)

theorem bound813 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (band:band772 a b c) (bad:¬GridSpan a b c (expected a b c)) :
    deficit a b c+72<16*L a b := by
  obtain ⟨bound,_,cap,_,_,_,n,_,_⟩:=bound800 st ha edge band bad
  obtain ⟨cc,big,_⟩:=band
  let s:=(deficit a b c+72)/L a b
  change 8≤s ∧ s≤21 ∧ b<cut s ∧ 3*s<a ∧ 3*s*(a-20)≤(a-3*s)*b+216 ∧ s*s≤L a b+3*s+12 at n
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have lp:0<L a b:=by omega
  by_contra! many
  have hs:16≤s:=(Nat.le_div_iff_mul_le lp).mpr many
  have ht:s<18:=(Nat.div_lt_iff_lt_mul lp).mpr bound
  have low:s*L a b≤deficit a b c+72:=Nat.div_mul_le_self _ _
  have high:deficit a b c+72<(s+1)*L a b:=(Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  obtain ⟨le,eq⟩:=top709 (c:=c) ha ab (by omega) (by omega)
  let x:=expected a b c*L a b/deficit a b c
  have ex : deficit a b x=deficit a b c:=by unfold deficit;rw [eq]
  have xtop : x=expected a b x*L a b/deficit a b x:=by rw [eq,ex]
  change c≤x at le
  obtain ⟨_,_,t,u,v,z⟩:=n
  have ok:=plateau813 (c:=x) ha ab (by omega) hs (by omega) t cap u v z (by omega)
    (by rw [ex];omega) (by rw [ex];omega) (by rw [ex];omega) xtop
  exact bad (grid_on_smaller_critical_plateau le eq.symm (complex_of_grid ok))
#print axioms plateau813
#print axioms bound813
end RectangularH3.Upper.Ridge
