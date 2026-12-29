import Ready786
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 150000
variable {a b c s : ℕ}

/-- After the lower band and the wide formats have been discharged,
    no shifted quotient >= 19 survives the existing paired-slice test. -/
theorem small787 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (band:band772 a b c) (bad:¬GridSpan a b c (expected a b c)) :
    (deficit a b c+72)/L a b≤18 := by
  have narrow:=pin781 st ha edge band bad
  obtain ⟨cc,big,_⟩:=band
  let s:=(deficit a b c+72)/L a b
  change s≤18
  by_contra! hs
  change 8≤s ∧ s≤21 ∧ b<cut s ∧ 3*s<a ∧ 3*s*(a-20)≤(a-3*s)*b+216 ∧
    s*s≤L a b+3*s+12 at narrow
  obtain ⟨_,top,cap,fit,w,miss⟩:=narrow
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  have v:=Nat.mul_le_mul_left s hs
  have lp:106≤L a b:=by omega
  have lo:s*L a b≤deficit a b c+72:=Nat.div_mul_le_self _ _
  have hi:deficit a b c+72<(s+1)*L a b:=(Nat.div_lt_iff_lt_mul (by omega:0<L a b)).mp (Nat.lt_succ_self _)
  have past:=left784 ha ab (by omega) big bad
  obtain ⟨base,last⟩:=limit784 (by omega:8≤s) top lp lo hi past
  have eq:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have x:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
  have price:c*deficit a b c≤expected a b c*L a b:=by nlinarith only [x,congrArg (fun t=>c*t) eq]
  obtain ⟨j,h,hj,ee,low,high,cost,cash⟩:=select786 hs top base lo hi
  have core:Within s j a b (L a b) (deficit a b c) h:=
    ⟨ab,by omega,w,miss,ll,ee,low,high⟩
  have fl:floor783 s j≤L a b:=by
    unfold floor783
    split
    · omega
    rename_i ne
    have z:j=s+3:=by omega
    have y:= (front784 hs top base).2.2.2
    have hi':h≤L a b+(s+3)*(s+4)+L a b/(s-2)+1:=by
      unfold Fine.high at high
      rw [if_neg ne,z,show s+3+1=s+4 by omega] at high
      exact high
    rw [z,Nat.add_mul] at ee
    exact Nat.sub_le_iff_le_add.mpr (last (by omega))
  have plan:=use785 core fl hs top fit cap hj
  obtain ⟨pay,small⟩:=ready786 hs top base cc.le lo hi price hj ee cost cash
  have rich:3*deficit a b c≤2*expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    nlinarith only [price,Nat.mul_le_mul_right (deficit a b c) (show 3*L a b≤2*c by omega)]
  exact bad (plan705 (j:=j) (by omega) ab edge (by omega) (by omega) (by omega)
    (by omega) (by omega) plan pay small)

#print axioms small787
end RectangularH3.Upper.Ridge
