import PairGrid28
import PairReady28
import A4ManyRank

/-! No remainder or parity restrictions: for a four-row format with
c=b+M+2 and M≥2 the rank b+c−2 is available whenever it is critical. -/
namespace RectangularH3.OneSided.Many.Pair
noncomputable section
set_option linter.unusedSectionVars false

theorem half_room {b m d : ℕ} (hd : 0<d)
    (hc : (m+d)*(m+d+4)<2*b+(m+d)+4) : m≤2*(b/(m+2)) := by
  let n := b/(m+2)
  let t := b%(m+2)
  have ht : t<m+2 := Nat.mod_lt b (by omega)
  have hb : b=(m+2)*n+t := by
    dsimp [n,t]
    rw [add_comm,Nat.mod_add_div]
  by_contra! h
  have hs := Nat.mul_le_mul_left (m+2) (show 2*n+1≤m from h)
  nlinarith [Nat.mul_le_mul (show m+1≤m+d by omega) (show m+4≤m+d+3 by omega)]

theorem balanced (b m d : ℕ) (hb : 2≤b) (hm : 0<m) (hd : 0<d)
    (h₀ : m≤d+1) (h₁ : d≤m+1)
    (hw : m≤2*(b/(m+2))) (hw' : d≤2*(b/(d+2))) :
    GridSpan 4 b (b+(m+d)+2) (2*b+(m+d)) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero d := ⟨hd.ne'⟩
  exact paired_grid hm hd hb (ready hd h₀ hw) (ready hm h₁ hw')

theorem critical (b M : ℕ) (hb : 4≤b) (hM : 2≤M)
    (hc : M*(M+4)<2*b+M+4) :
    GridSpan 4 b (b+M+2) (expected 4 b (b+M+2)) := by
  let m := M/2
  let d := M-m
  have h : M=m+d := by unfold d m; omega
  have hm : 0<m := by unfold m;omega
  have hd : 0<d := by unfold d m;omega
  rw [(long_rank_iff b M hb).mpr hc,h]
  rw [h] at hc
  exact balanced b m d (by omega) hm hd (by unfold d m;omega) (by unfold d m;omega)
    (half_room hd hc) (half_room hm (by rw [add_comm d m];exact hc))

theorem exact_band (b c : ℕ) (hb : 4≤b) (hg : b+4≤c)
    (hc : (c-b)*(c-b-1)<2*b+6) :
    GridSpan 4 b c (expected 4 b c) := by
  let M := c-b-2
  have hM : 2≤M := by unfold M;omega
  rw [show c-b=M+2 by unfold M;omega,show M+2-1=M+1 by omega] at hc
  rw [show c=b+M+2 by unfold M;omega]
  exact critical b M hb hM (by nlinarith)

theorem exact_rank (b c : ℕ) (hb : 4≤b) (hg : b+4≤c) (hc : expected 4 b c=b+c-2) :
    GridSpan 4 b c (expected 4 b c) := by
  let M := c-b-2
  have he : c=b+M+2 := by unfold M;omega
  rw [he] at hc ⊢
  exact critical b M hb (by omega) ((long_rank_iff b M hb).mp (by omega))

#print axioms balanced
#print axioms critical
#print axioms exact_band
#print axioms exact_rank
end
end RectangularH3.OneSided.Many.Pair
