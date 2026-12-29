import Bank848
import CircularBridge
import Circular8470
import Circular8471
import Circular8472
import Circular8473
import Circular8474

import Root828
import ShiftGrid
import Band832
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 165000
variable {a b c l e j h F H s:ℕ}

open Upper.Ridge.Shifted
theorem circ850 : ∀ t∈Mini.Bank12.ids,GridSpan t.1 t.2.1 t.2.2 (expected t.1 t.2.1 t.2.2) := by
  intro t h
  simp only [Mini.Bank12.ids,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact CircularBridge.fromCheck (s:=1) (z:=record50_97_261) accept50_97_261
  · exact CircularBridge.fromCheck (s:=1) (z:=record51_96_266) accept51_96_266
  · exact CircularBridge.fromCheck (s:=1) (z:=record51_96_267) accept51_96_267
  · exact CircularBridge.fromCheck (s:=1) (z:=record52_95_270) accept52_95_270
  · exact CircularBridge.fromCheck (s:=1) (z:=record51_97_269) accept51_97_269
  · exact CircularBridge.fromCheck (s:=1) (z:=record51_97_270) accept51_97_270
  · exact CircularBridge.fromCheck (s:=1) (z:=record51_97_271) accept51_97_271
  · exact CircularBridge.fromCheck (s:=1) (z:=record52_96_273) accept52_96_273
  · exact CircularBridge.fromCheck (s:=1) (z:=record52_96_274) accept52_96_274
  · exact CircularBridge.fromCheck (s:=1) (z:=record53_95_277) accept53_95_277
  · exact CircularBridge.fromCheck (s:=2) (z:=record51_98_271) accept51_98_271
  · exact CircularBridge.fromCheck (s:=1) (z:=record51_98_272) accept51_98_272
  · exact CircularBridge.fromCheck (s:=1) (z:=record52_97_276) accept52_97_276
  · exact CircularBridge.fromCheck (s:=1) (z:=record52_97_277) accept52_97_277
  · exact CircularBridge.fromCheck (s:=1) (z:=record53_96_280) accept53_96_280
  · exact CircularBridge.fromCheck (s:=1) (z:=record52_98_279) accept52_98_279
  · exact CircularBridge.fromCheck (s:=1) (z:=record52_98_280) accept52_98_280
  · exact CircularBridge.fromCheck (s:=1) (z:=record53_97_283) accept53_97_283
  · exact CircularBridge.fromCheck (s:=1) (z:=record75_75_315) accept75_75_315
  · exact CircularBridge.fromCheck (s:=2) (z:=record53_98_286) accept53_98_286
  · exact CircularBridge.fromCheck (s:=1) (z:=record62_89_308) accept62_89_308
  · exact CircularBridge.fromCheck (s:=1) (z:=record65_86_315) accept65_86_315
  · exact CircularBridge.fromCheck (s:=1) (z:=record76_76_326) accept76_76_326
  · exact CircularBridge.fromCheck (s:=1) (z:=record65_88_323) accept65_88_323
  · exact CircularBridge.fromCheck (s:=1) (z:=record76_77_330) accept76_77_330
  · exact CircularBridge.fromCheck (s:=1) (z:=record76_78_332) accept76_78_332
  · exact CircularBridge.fromCheck (s:=1) (z:=record77_77_332) accept77_77_332
  · exact CircularBridge.fromCheck (s:=1) (z:=record77_77_338) accept77_77_338
  · exact CircularBridge.fromCheck (s:=1) (z:=record77_78_341) accept77_78_341
  · exact CircularBridge.fromCheck (s:=1) (z:=record78_78_347) accept78_78_347
  · exact CircularBridge.fromCheck (s:=1) (z:=record78_78_348) accept78_78_348
  · exact CircularBridge.fromCheck (s:=1) (z:=record48_80_208) accept48_80_208
  · exact CircularBridge.fromCheck (s:=1) (z:=record76_76_325) accept76_76_325
#print axioms circ850

theorem long850 (T:Table809 a b c l e j) (reg:3*l≤2*c) (p:Mini.Bank12.pay a b l e=true) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨ha,ab,edge,big,_,_,ll,ee,top,_,_⟩:=T
  have eq:expected a b c+e=a*b:=by unfold deficit at ee;omega
  have y:a*b-e=expected a b c:=by omega
  unfold Mini.Bank12.pay at p
  dsimp only at p
  rw [y,←top] at p
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at p
  rcases p with ((p|⟨h,k⟩)|⟨i,_,ok⟩)|p
  · have z:=(rawVolume (by omega) ab (show L a b≤c by omega)).2
    rw [ll] at z
    nlinarith only [z,p,congrArg (fun t=>t*(l+c)) eq]
  · apply gridAt ha ab _ (show 3≤12 by decide) h
    · rw [ee,ll];exact k
    rw [ll];exact reg
  · exact ShiftRoute.grid (s:=i+1) ok
  exact circ850 (a,b,c) p

theorem atom850 (T:Table809 a b c l e j) (w:Within s j a b l e h) (fl:F≤h) (hh:h≤H)
    (dj:j+1≤(e+j)/b+1) (bad:¬GridSpan a b c (expected a b c))
    (reg:3*l≤2*c) (ok:Mini.Bank12.atom a b l j F H=true) : Windows.funded a b e j := by
  rw [Mini.Bank12.atom,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,cell815] at ok
  rcases or_comm.mp ok with ok|⟨eq,v⟩
  · exact cell810 T w fl hh dj bad ok
  rw [show j*l-H=e by have:=w.eq;omega] at v
  exact (bad (long850 T reg v)).elim

theorem walk850 (T:Table809 a b c l e j) (w:Within s j a b l e h) (fl:F≤h) (hh:h≤H)
    (dj:j+1≤(e+j)/b+1) (bad:¬GridSpan a b c (expected a b c)) (t:ℕ)
    (reg:3*l≤2*c) (ok:Mini.Bank12.walk t a b l j F H=true) : Windows.funded a b e j := by
  induction t generalizing F H with
  | zero => exact atom850 T w fl hh dj bad reg ok
  | succ t ih =>
    rw [Mini.Bank12.walk,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    rcases ok with o|⟨⟨_,o⟩,p⟩
    · exact atom850 T w fl hh dj bad reg o
    rcases le_or_gt h ((F+H)/2) with u|u
    · exact ih fl u o
    exact ih u hh p

#print axioms walk850
end RectangularH3.Upper.Ridge.Fine
