import U2G160
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 145000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

def list27 (b d:Nat):Prop:=
  (b=27 ∧ d=9) ∨
  (b=27 ∧ d=10) ∨
  (b=28 ∧ d=9) ∨
  (b=28 ∧ d=10) ∨
  (b=28 ∧ d=11) ∨
  (b=29 ∧ d=9) ∨
  (b=29 ∧ d=10) ∨
  (b=29 ∧ d=11) ∨
  (b=30 ∧ d=8) ∨
  (b=30 ∧ d=9) ∨
  (b=30 ∧ d=10) ∨
  (b=31 ∧ d=9) ∨
  (b=32 ∧ d=9) ∨
  (b=33 ∧ d=9) ∨
  (b=34 ∧ d=9) ∨
  (b=34 ∧ d=10) ∨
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
  (b=41 ∧ d=9) ∨
  (b=42 ∧ d=9) ∨
  (b=43 ∧ d=9) ∨
  (b=44 ∧ d=10)
instance dec27 (b d:Nat):Decidable (list27 b d):=by unfold list27;infer_instance

def entry214_27 (i:Nat):Bool:=
  let b:=27+i
  check54 (fun d=>Bare55.plain157 27 b d || (exclude160 27 b d || decide (list27 b d)))
    (3*b-(27+b-2)+1)

theorem append214_27 (i:Nat)
    (h:check54 entry214_27 i=true) (v:entry214_27 i=true):
    check54 entry214_27 (i+1)=true:=by rw [check54,h,v];rfl

theorem first214_27:check54 entry214_27 0=true:=rfl
theorem test214_27_0:entry214_27 0=true:=by decide +kernel
theorem test214_27_1:entry214_27 1=true:=by decide +kernel
theorem test214_27_2:entry214_27 2=true:=by decide +kernel
theorem test214_27_3:entry214_27 3=true:=by decide +kernel
theorem test214_27_4:entry214_27 4=true:=by decide +kernel
theorem test214_27_5:entry214_27 5=true:=by decide +kernel
theorem test214_27_6:entry214_27 6=true:=by decide +kernel
theorem test214_27_7:entry214_27 7=true:=by decide +kernel
theorem test214_27_8:entry214_27 8=true:=by decide +kernel
theorem test214_27_9:entry214_27 9=true:=by decide +kernel
theorem test214_27_10:entry214_27 10=true:=by decide +kernel
theorem test214_27_11:entry214_27 11=true:=by decide +kernel
theorem test214_27_12:entry214_27 12=true:=by decide +kernel
theorem test214_27_13:entry214_27 13=true:=by decide +kernel
theorem test214_27_14:entry214_27 14=true:=by decide +kernel
theorem test214_27_15:entry214_27 15=true:=by decide +kernel
theorem test214_27_16:entry214_27 16=true:=by decide +kernel
theorem test214_27_17:entry214_27 17=true:=by decide +kernel
theorem test214_27_18:entry214_27 18=true:=by decide +kernel
theorem test214_27_19:entry214_27 19=true:=by decide +kernel
theorem test214_27_20:entry214_27 20=true:=by decide +kernel
theorem test214_27_21:entry214_27 21=true:=by decide +kernel
theorem test214_27_22:entry214_27 22=true:=by decide +kernel
theorem test214_27_23:entry214_27 23=true:=by decide +kernel
theorem test214_27_24:entry214_27 24=true:=by decide +kernel
theorem test214_27_25:entry214_27 25=true:=by decide +kernel
theorem test214_27_26:entry214_27 26=true:=by decide +kernel
theorem test214_27_27:entry214_27 27=true:=by decide +kernel
theorem test214_27_28:entry214_27 28=true:=by decide +kernel
theorem test214_27_29:entry214_27 29=true:=by decide +kernel

theorem run27:Bare55.search157 27
    (fun b d=>exclude160 27 b d || decide (list27 b d))=true:=by
  exact append214_27 29 (append214_27 28 (append214_27 27 (append214_27 26 (append214_27 25 (append214_27 24 (append214_27 23 (append214_27 22 (append214_27 21 (append214_27 20 (append214_27 19 (append214_27 18 (append214_27 17 (append214_27 16 (append214_27 15 (append214_27 14 (append214_27 13 (append214_27 12 (append214_27 11 (append214_27 10 (append214_27 9 (append214_27 8 (append214_27 7 (append214_27 6 (append214_27 5 (append214_27 4 (append214_27 3 (append214_27 2 (append214_27 1 (append214_27 0 (first214_27) test214_27_0) test214_27_1) test214_27_2) test214_27_3) test214_27_4) test214_27_5) test214_27_6) test214_27_7) test214_27_8) test214_27_9) test214_27_10) test214_27_11) test214_27_12) test214_27_13) test214_27_14) test214_27_15) test214_27_16) test214_27_17) test214_27_18) test214_27_19) test214_27_20) test214_27_21) test214_27_22) test214_27_23) test214_27_24) test214_27_25) test214_27_26) test214_27_27) test214_27_28) test214_27_29
#print axioms run27

theorem colour27x29x617:arbitraryColourPlanHit2135 27 29 617:=by
  apply colour160 (d:=9) (w:=7) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem exact27x34x725 (st:Strict 27 34 725):GridSpan 27 34 725 (expected 27 34 725):=by
  apply exact75 (j:=7) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

theorem colour27x35x750:arbitraryColourPlanHit2135 27 35 750:=by
  apply colour160 (d:=10) (w:=7) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem colour27x38x834:arbitraryColourPlanHit2135 27 38 834:=by
  apply colour160 (d:=9) (w:=8) <;> first | decide +kernel | (unfold AxisGraph.canonicalEmptySlot2135;decide +kernel)

theorem exact27x44x968 (st:Strict 27 44 968):GridSpan 27 44 968 (expected 27 44 968):=by
  apply exact75 (j:=8) (t:=0) st <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)

end
end RectangularH3.U2Jan
