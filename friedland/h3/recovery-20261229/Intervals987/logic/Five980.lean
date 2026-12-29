import Root979
namespace RectangularH3.Reduction980
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 125000
variable {a b c r l e d x y q k : ℕ}
private theorem bounds (ha : 12 ≤ a) (hd : 2 ≤ d) (dd : d ≤ 6) (qd : q ≤ d) (dq : d ≤ q+1) :
    1 + (4+1-q)*(d-1) ≤ a ∧
    1 ≤ Bank29.P a 4 d q ∧ a-7 ≤ Bank29.U a 4 d q ∧ a-7 ≤ Bank29.H a 4 d q := by
  have z : 1 + (4+1-q)*(d-1) ≤ 7 := by
    interval_cases d <;> omega
  unfold Bank29.H Bank29.P Bank29.U Bank29.V
  omega

theorem fiveFeasible (ha : 12 ≤ a) (hb : 44 ≤ b) (he : b ≤ e) (be : e+4 < 6*b) :
    Bank29.Feasible a b e 4 := by
  let d := (e+4)/b+1
  let x := (e+4)%b
  let y := b-(x+1)
  have hd : 2 ≤ d := Nat.succ_le_succ ((Nat.le_div_iff_mul_le (by omega : 0<b)).mpr (by omega))
  have dd : d ≤ 6 := Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr (by omega))
  have xy : x+y+1=b := by
    have m : x<b := Nat.mod_lt _ (by omega)
    unfold y
    omega
  obtain ⟨h₁,p₁,u₁,v₁⟩:=bounds ha hd dd le_rfl (by omega)
  obtain ⟨h₂,p₂,u₂,v₂⟩:=bounds (q:=d-1) ha hd dd (by omega) (by omega)
  have add {f:ℕ → ℕ} {n:ℕ} (g:n ≤ f d) (j:n ≤ f (d-1)) :
      (b-1)*n ≤ Bank29.after d x y f := by
    rw [show b-1=x+y by omega,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ g) (Nat.mul_le_mul_left _ j)
  have cap : 4*4+4*d*(a-(4+1)) ≤ (b-1)*(a-7) := by
    have h:=Nat.mul_le_mul_left (a-7) (show 43≤b-1 by omega)
    have u:=Nat.mul_le_mul_right (a-(4+1)) (show 4*d≤24 by omega)
    rw [Nat.mul_comm (a-7) (b-1)] at h
    omega
  exact ⟨hd,by omega,h₁,fun _=>h₂,le_trans (by omega : 4*4≤(b-1)*1) (add p₁ p₂),
    le_trans (by omega : 4*d*(a-(4+1))≤(b-1)*(a-7)) (add u₁ u₂),cap.trans (add v₁ v₂)⟩

theorem fiveFlat (ha:12≤a) (hb:44≤b) (ab:a≤b) (hl:l+2=a+b)
    (he:3*l≤2*e) (be:e≤3*l) (lo:3*l≤c) (alt:e<2*l→6*b≤c+l) :
    Bank29.Ends e l c 5 (4+a-2) := by
  let W := 4+a-2
  let X := 5*(l-4-W)
  have wl : W+4<l := by unfold W;omega
  have Xeq : X=5*(b-8) := by unfold X W;omega
  have lp : 0<l := by omega
  have rate : 2*(e^2) ≤ 9*(e-l)*l := by
    zify [show l≤e by omega] at *
    nlinarith only [mul_nonneg (show 0≤2*(e:ℤ)-3*l by omega) (show 0≤3*(l:ℤ)-e by omega)]
  refine ⟨wl,?_,?_,Or.inl ?_⟩
  · zify at lo he ⊢
    nlinarith only [mul_nonneg (show 0≤(c:ℤ)-3*l by omega) (show 0≤(e:ℤ)-l by omega),
      mul_le_mul_of_nonneg_right he (Int.natCast_nonneg l)]
  · have x : 9*(l-W)≤2*X := by unfold X W;omega
    have q:=Nat.mul_le_mul_right ((e-l)*l) x
    have t:=Nat.mul_le_mul_right (l-W) rate
    change e^2*(l-W)≤X*(e-l)*l
    nlinarith only [t,q]
  · change 2*W*e+X*l≤(e+c)*l
    by_cases h:2*W≤l
    · by_cases z:2*l≤e
      · have u : X ≤ c+2*(l-2*W) := by unfold X W at *;omega
        have v:=Nat.mul_le_mul_right l u
        have w:=Nat.mul_le_mul_left (l-2*W) z
        zify [h] at v w ⊢
        linarith only [v,w]
      · have u : 2*X ≤ 2*c+3*(l-2*W) := by
          have f:=alt (by omega)
          unfold X W at *; omega
        have v:=Nat.mul_le_mul_right l u
        have w:=Nat.mul_le_mul_left (l-2*W) he
        zify [h] at v w ⊢
        linarith only [v,w]
    · have u : X+3*(2*W-l)≤c := by unfold X W at *;omega
      have v:=Nat.mul_le_mul_right l u
      have w:=Nat.mul_le_mul_left (2*W-l) be
      zify [show l≤2*W by omega] at v w ⊢
      linarith only [v,w]
#print axioms fiveFeasible
#print axioms fiveFlat
end RectangularH3.Reduction980
