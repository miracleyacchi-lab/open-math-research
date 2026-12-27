import U4OriginalNearSquareTwoBillsPhysicalSliceGridDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 2600000

lemma sliceSizes {a b c r : ℕ} (s : Strict a b c) (ha : 150≤a)
    (thin : b≤2*a) (cc : c≤2*L a b) (hr : expected a b c=r) :
    a/6≤r/c ∧ 5*(r/c)≤2*a+2 := by
  let l := L a b
  let W := l+c
  have ab := s.ordered₁
  have bc := s.ordered₂
  have len : l+2=a+b := by unfold l L;omega
  change c≤2*l at cc
  have wp : 0<W := by unfold W;omega
  have cp : 0<c := by omega
  have low : W≤6*b := by unfold W;omega
  have high : a+2*b≤W+1 := by unfold W;omega
  obtain ⟨x,y⟩ := native_rank_slack_738 a b c (by omega) (by omega)
  rw [hr] at x y
  change a*b*c ≤ r*W at x
  change r*W<a*b*c+W at y
  have uw : 5*(a*b) ≤ (2*a+1)*W := by
    nlinarith only [Nat.mul_le_mul_left a high,Nat.mul_le_mul_left a thin,show 2*a≤W by omega]
  have v : 6*(a/6*W) ≤ 6*(a*b) := by
    nlinarith only [Nat.mul_le_mul_right W (show 6*(a/6)≤a by omega),Nat.mul_le_mul_left a low]
  constructor
  · rw [Nat.le_div_iff_mul_le cp]
    apply Nat.le_of_mul_le_mul_right _ wp
    nlinarith only [x,Nat.mul_le_mul_right c v]
  apply Nat.le_of_mul_le_mul_right _ cp
  apply Nat.le_of_mul_le_mul_right _ wp
  nlinarith only [y,Nat.mul_le_mul_right c uw,Nat.mul_le_mul_right W (show 5≤c by omega),
    Nat.mul_le_mul_right W (Nat.div_mul_le_self r c)]

/-- Number of unit corrections for the two sizes, capped at zero when even the smaller size pays. -/
def losses (l E n c h : ℕ) : ℕ :=
  if E≤l*n then 0 else
  if (E-l*n)%2=0 then (l%2)*h else c-(l%2)*h

lemma chooseD {l E n c h : ℕ} (hl : 2≤l) (hc : h<c)
    (ok : c*E+losses l E n c h ≤ (n*c+h)*l) :
    ∃ d, 1≤d ∧ 2*d≤l+1 ∧ E≤l*n+2*(d*h/c) ∧ E+2*d≤l*(n+1)+2*(d*h/c) := by
  have cp : 0<c := by omega
  by_cases e : E≤l*n
  · exact ⟨l/2,by omega,by omega,by omega,by rw [Nat.mul_add,mul_one];omega⟩
  let y := E-l*n
  have yy : E=l*n+y := by unfold y;omega
  have cl := congrArg (fun x:ℕ => c*x) yy
  have h1 : c*y+losses l E n c h ≤ l*h := by nlinarith only [ok,cl]
  unfold losses at h1
  rw [if_neg e] at h1
  by_cases even : y%2=0
  · rw [if_pos even] at h1
    have b : y/2≤l/2*h/c := by
      rw [Nat.le_div_iff_mul_le cp]
      nlinarith only [h1,congrArg (fun z:ℕ=>z*c) (show y=2*(y/2) by omega),
        congrArg (fun z:ℕ=>z*h) (show l=2*(l/2)+l%2 by omega)]
    
    exact ⟨l/2,by omega,by omega,by omega,
      by rw [Nat.mul_add,mul_one];omega⟩
  rw [if_neg even] at h1
  have cost : (l%2)*h≤c := by
    have := Nat.mul_le_mul_right h (show l%2≤1 by omega)
    omega
  have b : (y+1)/2≤((l+1)/2*h)/c := by
    rw [Nat.le_div_iff_mul_le cp]
    nlinarith only [h1,congrArg (fun z:ℕ=>z*c) (show y+1=2*((y+1)/2) by omega),
      congrArg (fun z:ℕ=>z*h) (show l+l%2=2*((l+1)/2) by omega),Nat.sub_add_cancel cost]
  exact ⟨(l+1)/2,by omega,by omega,by omega,by rw [Nat.mul_add,mul_one];omega⟩

theorem lowerAxis {a b c : ℕ} (s : Strict a b c) (ha : 150≤a) (thin : b≤2*a) (cc : c≤2*L a b)
    (vol : let r := expected a b c
           c*deficit a b c+losses (L a b) (deficit a b c) (r/c) c (r%c)≤r*L a b) :
    ∃ d p, Slice a b c (expected a b c) d p := by
  let r := expected a b c
  let n := r/c
  let p := a/6
  let l := L a b
  let E := deficit a b c
  have ab := s.ordered₁
  have bc := s.ordered₂
  have er : E+r=a*b := Nat.sub_add_cancel (strict_rank_range0143 s).2.le
  have len : l+2=a+b := by unfold l L;omega
  obtain ⟨pn,np⟩ := sliceSizes s ha thin cc (show expected a b c=r from rfl)
  change p≤n at pn
  change 5*n≤2*a+2 at np
  have h : c*E+losses l E n c (r%c)≤(n*c+r%c)*l := by
    rw [show n*c+r%c=r by unfold n;rw [Nat.mul_comm,Nat.div_add_mod]]
    exact vol
  obtain ⟨d,dp,dl,lo,hi⟩ := chooseD (by omega) (Nat.mod_lt r (by omega)) h
  have big := Nat.mul_le_mul_left p (show 24≤p-1 by unfold p;omega)
  have pw : 2*(d+n-1)≤p*(p-1) := by unfold p at *;omega
  refine ⟨d,p,by omega,ab,by change 1≤n;unfold p at *;omega,dp,pn,by change 2*(n+1)+p≤a;unfold p at *;omega,pw,?_,?_⟩
  · change a*b≤r+l*n+2*(d*(r%c)/c)
    omega
  · change a*b+2*d≤r+l*(n+1)+2*(d*(r%c)/c)
    omega
#print axioms lowerAxis

theorem smallInner {a b c : ℕ} (s : Strict a b c) (ha : 150≤a) (thin : b≤2*a)
    (cc : c≤2*L a b) (pay : (L a b%2=0 ∧ deficit a b c%2=0) ∨
      c*(deficit a b c+1)≤expected a b c*L a b) : GridSpan a b c (expected a b c) := by
  let r := expected a b c
  let E := deficit a b c
  let l := L a b
  have er : E+r=a*b := Nat.sub_add_cancel (strict_rank_range0143 s).2.le
  have ab := s.ordered₁
  have bc := s.ordered₂
  have x := (native_rank_slack_738 a b c (by omega) (by omega)).1
  change a*b*c≤r*(l+c) at x
  have v : c*E≤r*l := by nlinarith only [x,congrArg (fun z:ℕ=>z*c) er]
  have ok : c*E+losses l E (r/c) c (r%c)≤r*l := by
    rcases pay with ⟨p,q⟩|y
    · change l%2=0 at p
      change E%2=0 at q
      have even : (E-l*(r/c))%2=0 := by
        have prod : l*(r/c)%2=0 := by rw [Nat.mul_mod,p,zero_mul,Nat.zero_mod]
        omega
      simp [losses,even,p,v]
    change c*(E+1)≤r*l at y
    rw [Nat.mul_add,mul_one] at y
    have pr : (l%2)*(r%c)≤c := by
      have := Nat.mul_le_mul_right (r%c) (show l%2≤1 by omega)
      have := Nat.mod_lt r (show 0<c by omega)
      omega
    unfold losses
    split_ifs <;> omega
  obtain ⟨_,_,h⟩ := lowerAxis s ha thin cc ok
  exact sliceGrid h
#print axioms smallInner
end RectangularH3.V24Central
