import U2Audit25
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.PaperPencil RectangularH3.ThirdV
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
variable {a b c r d e l m j w p : ℕ}

/-- A short interval of weights can be rejected directly using p-w ≥ 1.
    On the others, count30 gives back enough independent cells to pay
    for a slack of only 4/5 of a mark, including the parity correction. -/
theorem regain26 (hm : 27≤m) (low : m+2≤d) (mul : m*d≤e) (eq : e=l+d)
    (small : m+1≤j) (top : j≤m+2) (short : w<2*j) :
    (w+1)*e < (j+1)*(l-w-(j-Bank29.count30 j (w/2))) ∨
    (5*j+1)*(l-w) ≤ 5*((j+1)*(l-w-(j-Bank29.count30 j (w/2)))) := by
  have ll : m*m+m≤l+2 := by
    have q:= Nat.mul_le_mul_right (m-1) low
    zify [show 1≤m by omega] at eq mul q ⊢
    nlinarith only [q,mul,eq]
  have mm:= Nat.mul_le_mul_right m hm
  by_cases tiny:w+4≤m
  · left
    have space : 0<l-w-j := by omega
    have bonus : (w+1)*e < (m+2)*(l-w-j) := by
      have k:= Nat.mul_le_mul_right e (show w+1≤m-3 by omega)
      have v:= Nat.mul_le_mul_left (m+2) (show w+j≤2*m-2 by omega)
      have two:=Nat.mul_le_mul_left m low
      zify [show 3≤m by omega,show 2≤2*m by omega,show w≤l by omega,
        show j≤l-w by omega] at k v two mul low hm eq ⊢
      nlinarith only [k,v,two,mul,low,hm,congrArg (fun z:ℤ => ((m:ℤ)+2)*z) eq]
    exact bonus.trans_le (Nat.mul_le_mul (by omega) (by omega))
  right
  let t := Bank29.count30 j (w/2)
  have sub : 2*(j-t)≤m+10 := by
    have parity : (j+1)%2*((w/2)%2)≤1*1 :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold t Bank29.count30
    omega
  have pay : 5*((j+1)*(j-t))≤4*(l-w) := by
    have cut:= Nat.mul_le_mul (show j+1≤m+3 by omega) sub
    have y : 2*w≤4*m+6 := by omega
    zify [show w≤l by omega] at cut ll y hm ⊢
    nlinarith only [cut,ll,y,hm,mul_nonneg (show 0≤(m:ℤ)-27 by omega)
      (show 0≤3*(m:ℤ)+8 by omega)]
  have z : j-t≤l-w := by omega
  change (5*j+1)*(l-w)≤5*((j+1)*(l-w-(j-t)))
  rw [Nat.mul_sub (j+1),Nat.mul_sub 5]
  have id : 5*((j+1)*(l-w))=(5*j+1)*(l-w)+4*(l-w) := by ring
  omega

theorem ratio26 (eq : e=l+d) (sm : 15*d<l)
    (fit : 8*e+7*d≤8*j*d) : 5*(e*e)≤(5*j+1)*d*l := by
  have t:= Nat.mul_le_mul_right l fit
  have q:= Nat.mul_le_mul_right d (show 15*d≤l by omega)
  have id : e*e=e*l+l*d+d*d := by rw [eq];ring
  nlinarith only [t,q,id,Nat.zero_le (d*d)]

theorem marks26 (ab : a≤b) (big : 2*b<3*a) (hb : 501≤b) (form : l+2=a+b)
    (eq : e=l+d) (sm : 15*d<l) (hm : 27≤m) (md : m*d≤e) (ub : e<(m+1)*d)
    (gap : m+2≤d) (side : m+3≤d ∨ 8*e≤8*m*d+d) :
    ∃ j, m+1≤j ∧ j≤m+2 ∧ 8*j≤a ∧ 13*j≤b ∧ j*j+2≤e+j ∧
      5*(e*e)≤(5*j+1)*d*l := by
  have width {i:ℕ} (sq : i*i+2≤e+i) : 8*i≤a ∧ 13*i≤b := by
    have jb : 13*i≤b := by
      by_contra! bad
      have :=Nat.mul_le_mul_right i (show 39 ≤ i by omega)
      omega
    omega
  by_cases take : (m+2)*(m+2)+2≤e+(m+2)
  · have z:=width take
    exact ⟨m+2,by omega,le_rfl,z.1,z.2,take,ratio26 eq sm (by nlinarith only [ub,Nat.zero_le d])⟩
  have ok : (m+1)*(m+1)+2≤e+(m+1) := by
    nlinarith only [md,hm,Nat.mul_le_mul_left m gap]
  have pay : 8*e≤8*m*d+d := by
    rcases side with high|cost
    · nlinarith only [high,hm,Nat.mul_le_mul_left m high,lt_of_not_ge take]
    exact cost
  have z:=width ok
  exact ⟨m+1,le_rfl,by omega,z.1,z.2,ok,ratio26 eq sm (by nlinarith only [pay,Nat.zero_le d])⟩

#print axioms regain26
#print axioms ratio26
#print axioms marks26
end RectangularH3.U2Jan
