import U4OriginalNearSquarePhysicalParityGridDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 2400000

lemma axisBoundsWide16Tall16 {a b c r e : ℕ} (s : Strict a b c)
    (ha : 120000≤a) (thin : b≤16*a) (cc : c≤16*L a b)
    (hr : expected a b c=r) (le : a*b≤r+e) (ge : r+e≤a*b+1) :
    a/34-2≤e/L a b ∧ 33*(e/L a b)≤16*a+7 := by
  let l := L a b
  let W := l+c
  have ab := s.ordered₁
  have bc := s.ordered₂
  have len : l+2=a+b := by unfold l L;omega
  change c≤16*l at cc
  have lp : 5≤l := by omega
  have wp : 0<W := by unfold W;omega
  have low : W≤17*l := by unfold W;omega
  have high : a+2*b≤W+1 := by unfold W;omega
  obtain ⟨x,y⟩ := native_rank_slack_738 a b c (by omega) (by omega)
  rw [hr] at x y
  change a*b*c ≤ r*W at x
  change r*W<a*b*c+W at y
  have ew : W=l+c := rfl
  have lo : (a*b)*l < (e+1)*W := by
    nlinarith only [Nat.mul_le_mul_right W le,y,congrArg (fun z:ℕ=>a*b*z) ew]
  have hi : e*W ≤ a*b*l+W := by
    nlinarith only [Nat.mul_le_mul_right W ge,x,congrArg (fun z:ℕ=>a*b*z) ew]
  have lw : a*W≤34*(a*b) := by
    nlinarith only [Nat.mul_le_mul_left a low,Nat.mul_le_mul_left a (show l≤2*b by omega)]
  have uw : 33*(a*b) ≤ (16*a+6)*W := by
    nlinarith only [Nat.mul_le_mul_left (16*a) high,Nat.mul_le_mul_left a thin,show 16*a≤6*W by omega]
  have p : a*l < 34*(e+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=W)
    nlinarith only [lo,Nat.mul_le_mul_right l lw]
  have q : 33*e≤(16*a+7)*l := by
    apply Nat.le_of_mul_le_mul_right _ wp
    nlinarith only [hi,Nat.mul_le_mul_right l uw,Nat.mul_le_mul_right W (show 33≤l by omega)]
  change a/34-2≤e/l ∧ 33*(e/l)≤16*a+7
  constructor
  · rw [Nat.le_div_iff_mul_le (by omega)]
    by_contra! h
    have := Nat.mul_le_mul_right l (show 34*(a/34-2) ≤ a by omega)
    nlinarith only [this,h,p]
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0<l)
    nlinarith only [q,Nat.div_mul_le_self e l]

/-- The original parity geometry extends to every b/a and c/L ratio up to 16, at
a large enough first axis; no new geometry and no aspect-dependent rank assumption. -/
theorem innerWide16Tall16Cert {a b c : ℕ} (s : Strict a b c)
    (ha : 120000≤a) (thin : b≤16*a) (cc : c≤16*L a b)
    (par : L a b%2=1 ∨ deficit a b c%2=0 ∨
      c*(deficit a b c+1)≤expected a b c*L a b) :
    ∃ e lo hi p, Parity a b c (expected a b c) e lo hi p := by
  let r := expected a b c
  let l := L a b
  let E := deficit a b c
  have ab := s.ordered₁
  have bc := s.ordered₂
  have lp : 5≤l := by unfold l L;omega
  have len : l+2=a+b := by unfold l L;omega
  have er : E+r=a*b := Nat.sub_add_cancel (strict_rank_range0143 s).2.le
  obtain ⟨b1,b2⟩ := native_rank_slack_738 a b c (by omega) (by omega)
  change a*b*c≤r*(l+c) at b1
  change r*(l+c)<a*b*c+(l+c) at b2
  have ra : c*E≤r*l := by nlinarith only [congrArg (fun z:ℕ=>z*c) er,b1]
  have sl : r*l<c*E+17*l := by
    nlinarith only [congrArg (fun z:ℕ=>z*c) er,b2,show c≤16*l from cc]
  obtain ⟨e,le,ge,hp,rk⟩ : ∃ e, E≤e ∧ e≤E+1 ∧ (l%2=1 ∨ e%2=0) ∧ c*e≤r*l := by
    by_cases h : l%2=1 ∨ E%2=0
    · exact ⟨E,le_rfl,by omega,h,ra⟩
    exact ⟨E+1,by omega,le_rfl,.inr (by omega),par.resolve_left (fun x => h (.inl x)) |>.resolve_left (fun x => h (.inr x))⟩
  let q := e/l
  let p := a/40-3
  have vol : a*b≤r+e := by omega
  obtain ⟨m1,m2⟩ := axisBoundsWide16Tall16 s ha thin cc (show expected a b c=r from rfl) vol (by omega)
  change a/34-2≤q at m1
  change 33*q≤16*a+7 at m2
  have ql : (q-1+1)*l≤e := by rw [Nat.sub_add_cancel (by omega)];exact Nat.div_mul_le_self e l
  have qh : e+2*l+(r*l-c*e)≤(q+19+1)*l := by
    have e1 : e < (q+1)*l := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
    have cx := Nat.mul_le_mul_left c le
    simp only [Nat.add_mul,one_mul] at e1 ⊢
    omega
  have cost : (q+19)*(q+19-1)+2*l ≤ p*(p-1)+(q-1)*(q-1-1) := by
    have pp : 2501≤p := by unfold p;omega
    have speed : 2*l+40*q+340≤2500*p := by unfold p;omega
    have big := Nat.mul_le_mul_left p (show 2500≤p-1 by omega)
    have price : 40*q+340+(q-1)*(q-1-1)=(q+19)*(q+19-1) := by
      zify [show 1≤q by omega,show 1≤q-1 by omega,show 1≤q+19 by omega]
      ring
    nlinarith only [price,speed,big]
  refine ⟨e,q-1,q+19,p,?_⟩
  exact ⟨by omega,by omega,ab,by unfold p;omega,by unfold p;omega,by unfold p;omega,
      vol,rk,hp,ql,qh,cost⟩
#check @axisBoundsWide16Tall16
#print axioms axisBoundsWide16Tall16
#check @innerWide16Tall16Cert
#print axioms innerWide16Tall16Cert

theorem innerWide16Tall16 {a b c : ℕ} (s : Strict a b c) (ha : 120000≤a)
 (thin : b≤16*a) (cc : c≤16*L a b)
 (par : L a b%2=1 ∨ deficit a b c%2=0 ∨
       c*(deficit a b c+1)≤expected a b c*L a b):
 GridSpan a b c (expected a b c) := by
 obtain ⟨e,l,h,p,v⟩:=innerWide16Tall16Cert s ha thin cc par
 exact parityGrid v
#print axioms innerWide16Tall16
end RectangularH3.V24Central
