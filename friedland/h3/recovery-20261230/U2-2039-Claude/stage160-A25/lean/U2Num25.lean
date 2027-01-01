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

def list25 (b d:Nat):Prop:=
  (b=25 ∧ d=9) ∨
  (b=25 ∧ d=10) ∨
  (b=26 ∧ d=9) ∨
  (b=26 ∧ d=10) ∨
  (b=27 ∧ d=9) ∨
  (b=27 ∧ d=10) ∨
  (b=28 ∧ d=9) ∨
  (b=28 ∧ d=10) ∨
  (b=29 ∧ d=9) ∨
  (b=29 ∧ d=10) ∨
  (b=30 ∧ d=9) ∨
  (b=30 ∧ d=10) ∨
  (b=30 ∧ d=11) ∨
  (b=31 ∧ d=9) ∨
  (b=31 ∧ d=10) ∨
  (b=31 ∧ d=11) ∨
  (b=32 ∧ d=8) ∨
  (b=32 ∧ d=9) ∨
  (b=32 ∧ d=10) ∨
  (b=33 ∧ d=9) ∨
  (b=34 ∧ d=9) ∨
  (b=35 ∧ d=9) ∨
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
  (b=42 ∧ d=11)
instance dec25 (b d:Nat):Decidable (list25 b d):=by unfold list25;infer_instance

def entry214_25 (i:Nat):Bool:=
  let b:=25+i
  check54 (fun d=>Bare55.plain157 25 b d || (exclude160 25 b d || decide (list25 b d)))
    (3*b-(25+b-2)+1)

theorem append214_25 (i:Nat)
    (h:check54 entry214_25 i=true) (v:entry214_25 i=true):
    check54 entry214_25 (i+1)=true:=by rw [check54,h,v];rfl

theorem first214_25:check54 entry214_25 0=true:=rfl
theorem test214_25_0:entry214_25 0=true:=by decide +kernel
theorem test214_25_1:entry214_25 1=true:=by decide +kernel
theorem test214_25_2:entry214_25 2=true:=by decide +kernel
theorem test214_25_3:entry214_25 3=true:=by decide +kernel
theorem test214_25_4:entry214_25 4=true:=by decide +kernel
theorem test214_25_5:entry214_25 5=true:=by decide +kernel
theorem test214_25_6:entry214_25 6=true:=by decide +kernel
theorem test214_25_7:entry214_25 7=true:=by decide +kernel
theorem test214_25_8:entry214_25 8=true:=by decide +kernel
theorem test214_25_9:entry214_25 9=true:=by decide +kernel
theorem test214_25_10:entry214_25 10=true:=by decide +kernel
theorem test214_25_11:entry214_25 11=true:=by decide +kernel
theorem test214_25_12:entry214_25 12=true:=by decide +kernel
theorem test214_25_13:entry214_25 13=true:=by decide +kernel
theorem test214_25_14:entry214_25 14=true:=by decide +kernel
theorem test214_25_15:entry214_25 15=true:=by decide +kernel
theorem test214_25_16:entry214_25 16=true:=by decide +kernel
theorem test214_25_17:entry214_25 17=true:=by decide +kernel
theorem test214_25_18:entry214_25 18=true:=by decide +kernel
theorem test214_25_19:entry214_25 19=true:=by decide +kernel
theorem test214_25_20:entry214_25 20=true:=by decide +kernel
theorem test214_25_21:entry214_25 21=true:=by decide +kernel
theorem test214_25_22:entry214_25 22=true:=by decide +kernel
theorem test214_25_23:entry214_25 23=true:=by decide +kernel
theorem test214_25_24:entry214_25 24=true:=by decide +kernel
theorem test214_25_25:entry214_25 25=true:=by decide +kernel
theorem test214_25_26:entry214_25 26=true:=by decide +kernel
theorem test214_25_27:entry214_25 27=true:=by decide +kernel
theorem test214_25_28:entry214_25 28=true:=by decide +kernel
theorem test214_25_29:entry214_25 29=true:=by decide +kernel
theorem test214_25_30:entry214_25 30=true:=by decide +kernel
theorem test214_25_31:entry214_25 31=true:=by decide +kernel

theorem run25:Bare55.search157 25
    (fun b d=>exclude160 25 b d || decide (list25 b d))=true:=by
  exact append214_25 31 (append214_25 30 (append214_25 29 (append214_25 28 (append214_25 27 (append214_25 26 (append214_25 25 (append214_25 24 (append214_25 23 (append214_25 22 (append214_25 21 (append214_25 20 (append214_25 19 (append214_25 18 (append214_25 17 (append214_25 16 (append214_25 15 (append214_25 14 (append214_25 13 (append214_25 12 (append214_25 11 (append214_25 10 (append214_25 9 (append214_25 8 (append214_25 7 (append214_25 6 (append214_25 5 (append214_25 4 (append214_25 3 (append214_25 2 (append214_25 1 (append214_25 0 (first214_25) test214_25_0) test214_25_1) test214_25_2) test214_25_3) test214_25_4) test214_25_5) test214_25_6) test214_25_7) test214_25_8) test214_25_9) test214_25_10) test214_25_11) test214_25_12) test214_25_13) test214_25_14) test214_25_15) test214_25_16) test214_25_17) test214_25_18) test214_25_19) test214_25_20) test214_25_21) test214_25_22) test214_25_23) test214_25_24) test214_25_25) test214_25_26) test214_25_27) test214_25_28) test214_25_29) test214_25_30) test214_25_31
#print axioms run25

theorem exact25x25x469 (st:Strict 25 25 469):GridSpan 25 25 469 (expected 25 25 469):=by
  apply exact75 (j:=6) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

theorem colour25x27x512:arbitraryColourPlanHit2135 25 27 512:=by
  apply colour160 (d:=10) (w:=6) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem colour25x31x610:arbitraryColourPlanHit2135 25 31 610:=by
  apply colour160 (d:=9) (w:=7) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem colour25x37x732:arbitraryColourPlanHit2135 25 37 732:=by
  apply colour160 (d:=10) (w:=7) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem colour25x40x812:arbitraryColourPlanHit2135 25 40 812:=by
  apply colour160 (d:=9) (w:=8) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

end
end RectangularH3.U2Jan
