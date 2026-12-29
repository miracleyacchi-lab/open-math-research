import Central963
import FC956
namespace RectangularH3.Upper.Ridge.FC
open Move Link Backwards107 Backwards107.YearEnd CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 165000
set_option exponentiation.threshold 32000000
variable {a b c r l x y e j d u z : ℕ}
open FCCheck
def At95 := ∀ v∈FCCheck.extra, ¬ Need v.1 v.2.1 v.2.2

theorem lowerSound {t mask n data k code:ℕ} (finish:At95) (h:Need a b c)
    (wide:c≤t) (lo:x≤c) (dp:checkDP a b k mask data=true)
    (ok:FCCheck.lower a b t mask n x code=true) : False := by
  induction n generalizing x code with
  | zero =>
    have z:t<x:=of_decide_eq_true ok
    omega
  | succ n ih =>
    rw [FCCheck.lower,Bool.and_eq_true] at ok
    by_cases hz:code%1024<c
    · exact ih hz ok.2
    have pay:=ok.1
    unfold lowerStep at pay
    split at pay
    · exact firstStep h lo (not_lt.mp hz) pay
    split at pay
    · exact centerStep h lo (not_lt.mp hz) pay
    split at pay
    · exact freeStep h lo (not_lt.mp hz) pay
    split at pay
    · exact splitStep h lo (not_lt.mp hz) pay
    rw [Bool.and_eq_true,decide_eq_true_eq] at pay
    have xx:x=c:=by omega
    subst x
    have mid:=pay.2
    split at mid
    · exact directStep h mid
    split at mid
    · exact spotStep h mid
    split at mid
    · exact maskSound h mid dp
    exact finish (a,b,c) (of_decide_eq_true mid) h

def Window (a b n:ℕ) : Prop :=
  ∀ {y c:ℕ}, b≤y → y<b+n → Need a y c → At95 → False

theorem combine {p q:ℕ} (f:Window a b p) (g:Window a (b+p) q) : Window a b (p+q) := by
  intro y c h k d
  by_cases e:y<b+p
  · exact f h e d
  exact g (by omega) (by omega) d

theorem batch {n masks ts:ℕ} (dp:∃ data,series a b n masks data=true)
    (hu:∃ code,batchU a b n ts code=true) (hl:∃ code,batchL a b n ts masks code=true) :
    Window a b n := by
  intro y c l u h finish
  obtain ⟨data,dp⟩:=dp
  obtain ⟨C,hu⟩:=hu
  obtain ⟨D,hl⟩:=hl
  induction n generalizing data masks ts C D with
  | zero => omega
  | succ n ih =>
    rw [series,Bool.and_eq_true] at dp
    rw [batchU,Bool.and_eq_true] at hu
    rw [batchL,Bool.and_eq_true] at hl
    by_cases e:y=b+n
    · subst y
      by_cases high:ts%1024<c
      · exact upperSound h high (Nat.succ_pos _) h.deficitBound hu.1
      exact lowerSound finish h (not_lt.mp high) h.low dp.1 hl.1
    apply ih (data:=data >>> (9+532*(data%512))) (masks:=masks >>> 512) (ts:=ts >>> 10)
      (C:=C >>> (5+20*(C%32))) (D:=D >>> (7+14*(D%128))) <;>
      first | exact dp.2 | exact hu.2 | exact hl.2 | omega

theorem rootBox (win:∀ a, 25≤a → a≤47 → Window a (4*a) (440-4*a))
    (finish:At95) : Box193 (Charge101.unmetBox Unified93.fc) := by
  intro a b r scope bound q _ _ _ _
  obtain ⟨ha,ab,hr,rb,interval,_,lo,he⟩:=bound
  obtain ⟨strict,eq⟩:=direct_rank_top_window0711 ha ab hr rb interval
  let c:=smallRankHigh0225 a b r
  have box:Window63.boxC a b r:=scope.1.1.1.1
  have v:Checked47.C63 a b r:=box.1.1.1
  have w:Checked42.remainder Checked43.lastC47 a b r:=v.1.1.1.1
  have fa:=w.1.1.1
  have aa:25≤a:=fa.1
  have ap:a≤47:=fa.2.1
  have wide:4*a≤b:=fa.2.2.1
  have hh:CurrentP71.hard a b c r:=q.2
  have er:expected a b c=r:=eq
  have gate:¬Checked43.lowFour a b c:=fun t=>w.1.1.2.2.2 (.inr (.inl (.inl ⟨wide,t⟩)))
  have edge:L a b+28≤c:=by
    unfold Checked43.lowFour at gate
    omega
  have high:3*b<deficit a b c:=by unfold deficit;rw [er];exact he
  have cn:c=smallRankHigh0225 a b (expected a b c):=by rw [er]
  have hc:CurrentP71.hard a b c (expected a b c):=by rw [er];exact hh
  have maxR:expected a b c≤13070:=er.le.trans v.2.2
  change GridSpan a b c r
  rw [←er]
  by_contra bad
  exact win a aa ap wide (by have:=v.2.1;omega)
    ⟨aa,ap,wide,v.2.1,strict,edge,high,maxR,cn,not_lt.mp (fun z=>gate (.inr z)),
     w.1.2.2.1,hc,w.2,box.1.1.2,bad⟩ finish
#print axioms batch
#print axioms rootBox
end RectangularH3.Upper.Ridge.FC
