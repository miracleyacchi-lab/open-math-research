import U2G160
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 5000
variable {a b c r:ℕ}

def list26 (b d:Nat):Prop:=
  (b=26 ∧ d=9) ∨
  (b=26 ∧ d=10) ∨
  (b=27 ∧ d=9) ∨
  (b=27 ∧ d=10) ∨
  (b=28 ∧ d=9) ∨
  (b=28 ∧ d=10) ∨
  (b=29 ∧ d=9) ∨
  (b=29 ∧ d=10) ∨
  (b=29 ∧ d=11) ∨
  (b=30 ∧ d=9) ∨
  (b=30 ∧ d=10) ∨
  (b=30 ∧ d=11) ∨
  (b=31 ∧ d=8) ∨
  (b=31 ∧ d=9) ∨
  (b=31 ∧ d=10) ∨
  (b=32 ∧ d=9) ∨
  (b=33 ∧ d=9) ∨
  (b=34 ∧ d=9) ∨
  (b=35 ∧ d=9) ∨
  (b=35 ∧ d=10) ∨
  (b=36 ∧ d=9) ∨
  (b=36 ∧ d=10) ∨
  (b=37 ∧ d=9) ∨
  (b=37 ∧ d=10) ∨
  (b=38 ∧ d=9) ∨
  (b=38 ∧ d=10) ∨
  (b=39 ∧ d=9) ∨
  (b=39 ∧ d=10) ∨
  (b=40 ∧ d=9) ∨
  (b=40 ∧ d=10) ∨
  (b=41 ∧ d=9) ∨
  (b=41 ∧ d=10) ∨
  (b=41 ∧ d=11) ∨
  (b=42 ∧ d=9)
instance dec26 (b d:Nat):Decidable (list26 b d):=by unfold list26;infer_instance

def entry214_26 (i:Nat):Bool:=
  let b:=26+i
  check54 (fun d=>Bare55.plain157 26 b d || (exclude160 26 b d || decide (list26 b d)))
    (3*b-(26+b-2)+1)

theorem append214_26 (i:Nat)
    (h:check54 entry214_26 i=true) (v:entry214_26 i=true):
    check54 entry214_26 (i+1)=true:=by rw [check54,h,v];rfl

theorem first214_26:check54 entry214_26 0=true:=rfl
theorem test214_26_0:entry214_26 0=true:=by decide +kernel
theorem test214_26_1:entry214_26 1=true:=by decide +kernel
theorem test214_26_2:entry214_26 2=true:=by decide +kernel
theorem test214_26_3:entry214_26 3=true:=by decide +kernel
theorem test214_26_4:entry214_26 4=true:=by decide +kernel
theorem test214_26_5:entry214_26 5=true:=by decide +kernel
theorem test214_26_6:entry214_26 6=true:=by decide +kernel
theorem test214_26_7:entry214_26 7=true:=by decide +kernel
theorem test214_26_8:entry214_26 8=true:=by decide +kernel
theorem test214_26_9:entry214_26 9=true:=by decide +kernel
theorem test214_26_10:entry214_26 10=true:=by decide +kernel
theorem test214_26_11:entry214_26 11=true:=by decide +kernel
theorem test214_26_12:entry214_26 12=true:=by decide +kernel
theorem test214_26_13:entry214_26 13=true:=by decide +kernel
theorem test214_26_14:entry214_26 14=true:=by decide +kernel
theorem test214_26_15:entry214_26 15=true:=by decide +kernel
theorem test214_26_16:entry214_26 16=true:=by decide +kernel
theorem test214_26_17:entry214_26 17=true:=by decide +kernel
theorem test214_26_18:entry214_26 18=true:=by decide +kernel
theorem test214_26_19:entry214_26 19=true:=by decide +kernel
theorem test214_26_20:entry214_26 20=true:=by decide +kernel
theorem test214_26_21:entry214_26 21=true:=by decide +kernel
theorem test214_26_22:entry214_26 22=true:=by decide +kernel
theorem test214_26_23:entry214_26 23=true:=by decide +kernel
theorem test214_26_24:entry214_26 24=true:=by decide +kernel
theorem test214_26_25:entry214_26 25=true:=by decide +kernel
theorem test214_26_26:entry214_26 26=true:=by decide +kernel
theorem test214_26_27:entry214_26 27=true:=by decide +kernel
theorem test214_26_28:entry214_26 28=true:=by decide +kernel
theorem test214_26_29:entry214_26 29=true:=by decide +kernel
theorem test214_26_30:entry214_26 30=true:=by decide +kernel

theorem run26:Bare55.search157 26
    (fun b d=>exclude160 26 b d || decide (list26 b d))=true:=by
  exact append214_26 30 (append214_26 29 (append214_26 28 (append214_26 27 (append214_26 26 (append214_26 25 (append214_26 24 (append214_26 23 (append214_26 22 (append214_26 21 (append214_26 20 (append214_26 19 (append214_26 18 (append214_26 17 (append214_26 16 (append214_26 15 (append214_26 14 (append214_26 13 (append214_26 12 (append214_26 11 (append214_26 10 (append214_26 9 (append214_26 8 (append214_26 7 (append214_26 6 (append214_26 5 (append214_26 4 (append214_26 3 (append214_26 2 (append214_26 1 (append214_26 0 (first214_26) test214_26_0) test214_26_1) test214_26_2) test214_26_3) test214_26_4) test214_26_5) test214_26_6) test214_26_7) test214_26_8) test214_26_9) test214_26_10) test214_26_11) test214_26_12) test214_26_13) test214_26_14) test214_26_15) test214_26_16) test214_26_17) test214_26_18) test214_26_19) test214_26_20) test214_26_21) test214_26_22) test214_26_23) test214_26_24) test214_26_25) test214_26_26) test214_26_27) test214_26_28) test214_26_29) test214_26_30
#print axioms run26

theorem colour26x26x513:arbitraryColourPlanHit2135 26 26 513:=by
  apply colour160 (d:=10) (w:=6) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem exact26x29x571 (st:Strict 26 29 571):GridSpan 26 29 571 (expected 26 29 571):=by
  apply exact75 (j:=6) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

theorem colour26x30x614:arbitraryColourPlanHit2135 26 30 614:=by
  apply colour160 (d:=9) (w:=7) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem colour26x36x742:arbitraryColourPlanHit2135 26 36 742:=by
  apply colour160 (d:=10) (w:=7) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem colour26x39x824:arbitraryColourPlanHit2135 26 39 824:=by
  apply colour160 (d:=9) (w:=8) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

end
end RectangularH3.U2Jan
