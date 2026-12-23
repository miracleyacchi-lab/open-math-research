# 受理宣言の正確な原ソース型
名前空間は各宣言直前に明記。section変数・各定義は原ソースを維持。

## WidthEarlyFirstAxesConsumer1442
```lean
theorem RectangularH3.Backwards107.valid_short_early_closed1442 : Valid shortEarlyClosedHit1442
theorem RectangularH3.Backwards107.early_short_consume1442 (Q : Scope) :
    (∀ {a b c},Strict a b c→Q a b c→c≤L a b+4→
        GridSpan a b c (expected a b c)) ↔
    (∀ {a b c},Strict a b c→Q a b c→c≤L a b+4→
        ¬shortEarlyClosedHit1442 a b c→GridSpan a b c (expected a b c))
```

## WidthExceptionGrid1405
```lean
theorem RectangularH3.WidthStep.width_exception_grid1405 {a b c : ℕ} (ha : 4≤a) (hab : a≤b)
    (hbc : b≤c) (hc : c<a+b-2)
    (hbad : a-2 < b+c-2*(2*expected a b c/a))
    (old : GridSpan a b c (expected a b c)) :
    GridSpan a (b+2) (c+2) (expected a b c+a)
theorem RectangularH3.WidthStep.width_short_strict_step1405 {a b c : ℕ} (ha:4≤a)(hab:a≤b)(hbc:b≤c)(hc:c<a+b-2)
    (old : GridSpan a b c (expected a b c)) :
    GridSpan a (b+2) (c+2) (expected a b c+a)
theorem RectangularH3.WidthStep.width_short_of_jump_bases1405 {a d : ℕ} (ha:4≤a)(hd:d<a-2)
    (base : ∀ b,a≤b→(b<a+2∨expected a b (b+d)≠expected a (b-2) (b-2+d)+a)→
      GridSpan a b (b+d) (expected a b (b+d))) :
    ∀ b,a≤b→GridSpan a b (b+d) (expected a b (b+d))
theorem RectangularH3.WidthStep.width_short_of_bounded_bases1405 {a d : ℕ} (ha:4≤a)(hd:d<a-2)
    (base : ∀ b,a≤b→(b<a+2∨a*((a-2)^2-d^2)≥a+(b-2)+(b-2+d)-2)→
       GridSpan a b (b+d) (expected a b (b+d))) :
    ∀ b,a≤b→GridSpan a b (b+d) (expected a b (b+d))
```

## WidthFiveAllShort1442
```lean
theorem RectangularH3.WidthStep.expected_five_short_odd_two1442 {b:ℕ}(hb:5≤b)(he:b%2=1) :
    expected 5 b (b+2)=5*(b/2)+2
theorem RectangularH3.WidthStep.grid_five_short_odd_two1442 {b:ℕ}(hb:5≤b)(he:b%2=1) :
    GridSpan 5 b (b+2) (expected 5 b (b+2))
theorem RectangularH3.WidthStep.grid_five_all_short1442 {b c:ℕ}(hb:5≤b)(hbc:b<c)(hc:c≤L 5 b) :
    GridSpan 5 b c (expected 5 b c)
theorem RectangularH3.Backwards107.valid_five_all_short1442 : Valid fiveAllShortHit1442
```

## WidthFiveShortAll1442
```lean
theorem RectangularH3.WidthStep.expected_five_short_even_one1442 {b:ℕ} (hb:8≤b) (he:b%2=0) :
    expected 5 b (b+1)=5*(b/2)-2
theorem RectangularH3.WidthStep.grid_five_short_all1442 {b:ℕ}(hb:5≤b) :
    GridSpan 5 b (b+1) (expected 5 b (b+1))
```

## WidthFiveShortValid1442
```lean
theorem RectangularH3.Backwards107.valid_five_short_all1442 : Valid fiveShortAllHit1442
theorem RectangularH3.Backwards107.five_short_first_axes_early1442 {a b c:ℕ} (h:fiveShortAllHit1442 a b c) :
    Piece a b c (deficit a b c) ∧ c≤L a b+4
```

## WidthJumpRank1442
```lean
theorem RectangularH3.WidthStep.expected_five_short_even_tail1442 {b:ℕ} (hb:10≤b) (he:b%2=0) :
    expected 5 b (b+2)=5*(b/2)-1
theorem RectangularH3.WidthStep.expected_six_short_odd1442 {b:ℕ} (hb:7≤b) :
    expected 6 b (b+3)=3*b-1
theorem RectangularH3.WidthStep.expected_eight_short_odd1442 {b:ℕ} (hb:9≤b) :
    expected 8 b (b+5)=4*b-1
theorem RectangularH3.WidthStep.expected_twelve_short_odd_tail1442 {b:ℕ} (hb:19≤b) :
    expected 12 b (b+9)=6*b-2
```

## WidthPairBlockWitness1405
```lean
theorem RectangularH3.WidthStep.pair_block_witness1405 {E A B C : Type}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C] [DecidableEq E] [DecidableEq A]
    (f g : E→A) (hfg : ∀ e,f e≠g e) (s : A→ℂ) (hs : Function.Injective s)
    (i l : A) (sec : E)
    (hi : edgeInc1405 f g i sec) (hl : ¬edgeInc1405 f g l sec)
    (hNo : ∀ e, ¬(edgeInc1405 f g i e ∧ edgeInc1405 f g l e))
    {k a b c : ℕ} (ha : Fintype.card A=a)
    (hb : Fintype.card (Unit⊕B)=b) (hc : Fintype.card C=c)
    (hBC : b≤c) (hkB : k+1≤b) (hSpan : b+1≤2*k) (hSum : b+c-2*k=a-1)
    (hdH : Fintype.card {e // edgeInc1405 f g i e}=k+1)
    (hdL : Fintype.card {e // edgeInc1405 f g l e}=k) :
    ∃ v : WidthRaw E A (Unit⊕B) C→ℂ,
      Function.Surjective ((secPairBlock1405 f g s i l sec).map (eval v)).mulVec
```

## WidthPairDerivativeScalar1405
```lean
theorem RectangularH3.WidthStep.securedYColumn_eval1405 (v : WidthRaw E A B C→ℂ) (sec : E) :
    (securedYColumn1302 sec).map (eval v)=Matrix.of (fun j (_:Unit)=>securedYVec1405 v sec j)
theorem RectangularH3.WidthStep.sec_derivative_mulVec1405 (f g : E→A) (s : A→ℂ)
    (i l : A) (sec : E) (he : edgeInc1405 f g i sec)
    (v : WidthRaw E A B C→ℂ)
    (z : ActiveRowCol1338 (edgeInc1405 f g) i→ℂ) :
    let e : {e // edgeInc1405 f g i e}:=⟨sec,he⟩
    let ratio:=(s (otherEnd1405 f g i sec)-s l)/(s (otherEnd1405 f g i sec)-s i)
    ((secDerivative1405 f g s i l sec).map (eval v)).mulVec z=
      (ratio*z (.inl e))•securedYVec1405 v sec+
      (ratio*z (.inr (.inl e)))•securedZVec1405 v sec
theorem RectangularH3.WidthStep.securedYVec_vary1405 (v : WidthRaw E A B C→ℂ) (q : A) (ω : B→ℂ) (t : ℂ) (sec : E) :
    securedYVec1405 (varyU1302 v q ω t) sec=securedYVec1405 v sec
theorem RectangularH3.WidthStep.securedZVec_vary1405 (v : WidthRaw E A B C→ℂ) (q : A) (ω : B→ℂ) (t : ℂ) (sec : E) :
    securedZVec1405 (varyU1302 v q ω t) sec=securedZVec1405 v sec
```

## WidthPairFin1405
```lean
theorem RectangularH3.WidthStep.active_row_reindex1405 {E A B B' C : Type*} [DecidableEq A]
    (inc : A→E→Prop) [DecidableRel inc] (s : A→ℂ) (i : A)
    (p : B≃B') (v : WidthRaw E A B' C→ℂ) :
    ((activeRowMatrix1338 inc s i).map (eval (v ∘ rawBReindex1405 p)))=
      ((activeRowMatrix1338 inc s i).map (eval v)).submatrix (rowBReindex1405 p) id
theorem RectangularH3.WidthStep.sec_derivative_reindex1405 {E A B B' C : Type*}
    [DecidableEq E] [DecidableEq A] (f g : E→A) (s : A→ℂ) (i l : A) (sec : E)
    (p : B≃B') (v : WidthRaw E A B' C→ℂ) :
    ((secDerivative1405 f g s i l sec).map (eval (v ∘ rawBReindex1405 p)))=
      ((secDerivative1405 f g s i l sec).map (eval v)).submatrix (rowBReindex1405 p) id
theorem RectangularH3.WidthStep.pair_block_reindex1405 {E A B B' C : Type*}
    [DecidableEq E] [DecidableEq A] (f g : E→A) (s : A→ℂ) (i l : A) (sec : E)
    (p : B≃B') (v : WidthRaw E A B' C→ℂ) :
    ((secPairBlock1405 f g s i l sec).map (eval (v ∘ rawBReindex1405 p)))=
      ((secPairBlock1405 f g s i l sec).map (eval v)).submatrix
        (Equiv.sumCongr (rowBReindex1405 p) (rowBReindex1405 p)) id
theorem RectangularH3.WidthStep.row_reindex_surj1405 {I I' J : Type*} [Fintype J] (p : I≃I')
    (M : Matrix I' J ℂ) (h : Function.Surjective M.mulVec) :
    Function.Surjective (M.submatrix p id).mulVec
theorem RectangularH3.WidthStep.pair_block_witness_fin1405 {a b c r k : ℕ}
    (f g : Fin r→Fin a) (hfg : ∀ e,f e≠g e)
    (s : Fin a→ℂ) (hs : Function.Injective s)
    (i l : Fin a) (sec : Fin r)
    (hi : edgeInc1405 f g i sec) (hl : ¬edgeInc1405 f g l sec)
    (hNo : ∀ e, ¬(edgeInc1405 f g i e ∧ edgeInc1405 f g l e))
    (hBC : b≤c) (hkB : k+1≤b) (hSpan : b+1≤2*k) (hSum : b+c-2*k=a-1)
    (hdH : Fintype.card {e // edgeInc1405 f g i e}=k+1)
    (hdL : Fintype.card {e // edgeInc1405 f g l e}=k) :
    ∃ v : WidthRaw (Fin r) (Fin a) (Fin b) (Fin c)→ℂ,
      Function.Surjective ((secPairBlock1405 f g s i l sec).map (eval v)).mulVec
```

## WidthPairPhysicalExit1405
```lean
theorem RectangularH3.WidthStep.physical_active_residual1405 {E A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f g : E→A) (hfg : ∀ e,f e≠g e) (s : A→ℂ) (hs : Function.Injective s)
    (v : WidthRaw E A B C→ℂ) (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s (fromEdges1140 f g v))ᵀ.mulVec q=0) (i : A) :
    (physicalRow1338 q i) ᵥ* ((activeRowMatrix1338 (edgeInc1405 f g) s i).map (eval v))=0
theorem RectangularH3.WidthStep.scheduleShift_read1405 {a r ell : ℕ} (f g : Fin r→Fin a)
    (H L : Fin ell↪Fin a) (sec : Fin ell↪Fin r)
    (hOther : ∀ j j',j≠j'→¬edgeInc1405 f g (H j') (sec j))
    (j : Fin ell) (e : {e//edgeInc1405 f g (H j) e}) (i : Fin a) :
    scheduleShift1405 L sec e.val i=
      if e.val=sec j then if i=L j then 1 else 0 else 0
theorem RectangularH3.WidthStep.grid_step_of_pair_blocks1405 {a b c r ell : ℕ}
    (old : GridSpan a b c r)
    (f g : Fin r→Fin a) (hfg : ∀ e,f e≠g e)
    (H L : Fin ell↪Fin a) (sec : Fin ell↪Fin r)
    (_hSec : ∀ j,edgeInc1405 f g (H j) (sec j))
    (hOther : ∀ j j',j≠j'→¬edgeInc1405 f g (H j') (sec j))
    (s : Fin a→ℂ) (hs : Function.Injective s)
    (v : WidthRaw (Fin r) (Fin a) (Fin b) (Fin c)→ℂ)
    (hHigh : ∀ i, (∀ j,i≠L j)→Function.Surjective
       ((activeRowMatrix1338 (edgeInc1405 f g) s i).map (eval v)).mulVec)
    (hPairs : ∀ j,Function.Surjective
       ((secPairBlock1405 f g s (H j) (L j) (sec j)).map (eval v)).mulVec) :
    GridSpan a (b+2) (c+2) (r+a)
```

## WidthPairWitness1405
```lean
theorem RectangularH3.WidthStep.pair_witness1405 {E A B C : Type}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C] [DecidableEq E] [DecidableEq A]
    (f g : E→A) (s : A→ℂ) (hs : Function.Injective s) (i l : A) (sec : E)
    (hi : edgeInc1405 f g i sec) (hl : ¬edgeInc1405 f g l sec)
    (hNo : ∀ e, ¬(edgeInc1405 f g i e ∧ edgeInc1405 f g l e))
    {k a b c : ℕ} (ha : Fintype.card A=a)
    (hb : Fintype.card (Unit⊕B)=b) (hc : Fintype.card C=c)
    (hBC : b≤c) (hkB : k+1≤b) (hSpan : b+1≤2*k) (hSum : b+c-2*k=a-1)
    (hdH : Fintype.card {e // edgeInc1405 f g i e}=k+1)
    (hdL : Fintype.card {e // edgeInc1405 f g l e}=k) :
    let inc := edgeInc1405 f g
    ∃ v : WidthRaw E A (Unit⊕B) C→ℂ,
      Function.Surjective ((activeRowMatrix1338 inc s i).map (eval v)).mulVec ∧
      Function.Surjective ((Matrix.fromCols (activeRowMatrix1338 inc s l)
        (securedYColumn1302 sec)).map (eval v)).mulVec ∧
      ∃ u : ActiveRowCol1338 inc i→ℂ,
      ((activeRowMatrix1338 inc s i).map (eval v)).mulVec u=0 ∧
      (∃ j : {j // j≠i},u (.inr (.inr j))≠0) ∧
      ∃ q : RowIndex (Unit⊕B) C→ℂ,
      ((activeRowMatrix1338 inc s l).map (eval v))ᵀ.mulVec q=0 ∧
      dotProduct q (securedYVec1405 v sec)≠0 ∧
      ∃ ω : Unit⊕B→ℂ,∃ bH : {e // inc i e}→ℂ,∃ bL : {e // inc l e}→ℂ,
        ((oldYPoly1302 (fun e : {e // inc i e}=>e.val)).map (eval v)).mulVec bH=ω ∧
        ((oldYPoly1302 (fun e : {e // inc l e}=>e.val)).map (eval v)).mulVec bL=ω ∧
        bH ⟨sec,hi⟩=1
```

## WidthRowKernelLift1405
```lean
theorem RectangularH3.WidthStep.row_velocity_own_read1405 (f g : E→A) (hfg : ∀ e,f e≠g e)
    (s : A→ℂ) (hs : Function.Injective s) (v : WidthRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s (fromEdges1140 f g v)*ownVelocitySelector1302)ᵀ.mulVec q=0)
    (i : A) :
    (quotientAt1302 s (fromEdges1140 f g v)*rowVelocity1405 f g s i)ᵀ.mulVec q=
      ((activeRowMatrix1338 (edgeInc1405 f g) s i).map (eval v))ᵀ.mulVec
        (physicalRow1338 q i)
theorem RectangularH3.WidthStep.row_kernel_physical_lift1405
    (f g : E→A) (hfg : ∀ e,f e≠g e) (s : A→ℂ) (hs : Function.Injective s)
    (v : WidthRaw E A B C→ℂ) (i : A)
    (u : ActiveRowCol1338 (edgeInc1405 f g) i→ℂ)
    (hu : ((activeRowMatrix1338 (edgeInc1405 f g) s i).map (eval v)).mulVec u=0)
    (d : E→A→ℂ) :
    let M := quotientAt1302 s (fromEdges1140 f g v)
    let N := quotientAt1302 s (shiftRaw1302 (fromEdges1140 f g v) d 1)-M
    ∃ z : AllArms E A B C→ℂ, M.mulVec z=0 ∧
      N.mulVec z=N.mulVec ((rowVelocity1405 f g s i).mulVec u)
```

## WidthRowVelocity1405
```lean
theorem RectangularH3.WidthStep.normal_B_edge_own1405 (f g : E→A) (hfg : ∀ e,f e≠g e)
    (s : A→ℂ) (hs : Function.Injective s) (v : WidthRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s (fromEdges1140 f g v)*ownVelocitySelector1302)ᵀ.mulVec q=0)
    (i : A) (e : {e // edgeInc1405 f g i e}) :
    dotProduct q ((quotientAt1302 s (fromEdges1140 f g v)).mulVec
      (normalBVelocity1302 s e.val i (otherEnd1405 f g i e.val)))=
        ∑ b,oldYEval1140 v e.val b*physicalRow1338 q i (.inl b)
theorem RectangularH3.WidthStep.normal_C_edge_own1405 (f g : E→A) (hfg : ∀ e,f e≠g e)
    (s : A→ℂ) (hs : Function.Injective s) (v : WidthRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s (fromEdges1140 f g v)*ownVelocitySelector1302)ᵀ.mulVec q=0)
    (i : A) (e : {e // edgeInc1405 f g i e}) :
    dotProduct q ((quotientAt1302 s (fromEdges1140 f g v)).mulVec
      (normalCVelocity1302 s e.val i (otherEnd1405 f g i e.val)))=
        ∑ c,oldZEval1140 v e.val c*physicalRow1338 q i (.inr (.inl c))
theorem RectangularH3.WidthStep.foreign_arm_own1405 (f g : E→A) (s : A→ℂ) (v : WidthRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s (fromEdges1140 f g v)*ownVelocitySelector1302)ᵀ.mulVec q=0)
    (i j : A) :
    ((quotientAt1302 s (fromEdges1140 f g v))ᵀ).mulVec q (.inr j,.inl i)=
      (s j-s i)*(∑ b,(newUEval1140 v j b-newUEval1140 v i b)*physicalRow1338 q i (.inl b))+
      (s j-s i)*(∑ c,(newVEval1140 v j c-newVEval1140 v i c)*physicalRow1338 q i (.inr (.inl c)))+
      (s j-s i)^2*physicalRow1338 q i (.inr (.inr ()))
```

## WidthSeamAll1442
```lean
theorem RectangularH3.WidthStep.expected_seam_even_product1442 {a b r:ℕ}(ha:4≤a)(hab:a≤b)
    (hr:a*b=2*r) : expected a b (L a b)=r
theorem RectangularH3.WidthStep.grid_even_first_seam1442 {a b:ℕ}(ha:4≤a)(hab:a≤b)(he:a%2=0) :
    GridSpan a b (L a b) (expected a b (L a b))
theorem RectangularH3.WidthStep.grid_even_second_seam1442 {a b:ℕ}(ha:4≤a)(hab:a≤b)(he:b%2=0) :
    GridSpan a b (L a b) (expected a b (L a b))
theorem RectangularH3.WidthStep.grid_seam_all1442 {a b:ℕ}(ha:4≤a)(hab:a≤b) :
    GridSpan a b (L a b) (expected a b (L a b))
```

## WidthSeamValid1442
```lean
theorem RectangularH3.Backwards107.valid_width_seam_all1442 : Valid widthSeamAllHit1442
theorem RectangularH3.Backwards107.width_seam_early1442 {a b c:ℕ}(h:widthSeamAllHit1442 a b c) :
    c≤L a b+4
```

## WidthSecDerivative1405
```lean
theorem RectangularH3.WidthStep.sec_derivative_read1405 (f g : E→A) (s : A→ℂ)
    (i l : A) (sec : E) (v : WidthRaw E A B C→ℂ) (d : E→A→ℂ)
    (hD : ∀ e : {e // edgeInc1405 f g i e},∀ j,
        d e.val j=if e.val=sec then if j=l then 1 else 0 else 0)
    (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s (fromEdges1140 f g v))ᵀ.mulVec q=0) :
    let M:=quotientAt1302 s (fromEdges1140 f g v)
    let N:=quotientAt1302 s (shiftRaw1302 (fromEdges1140 f g v) d 1)-M
    (N*rowVelocity1405 f g s i)ᵀ.mulVec q=
      ((secDerivative1405 f g s i l sec).map (eval v))ᵀ.mulVec (physicalRow1338 q l)
```

## WidthSecuredBank1405
```lean
theorem RectangularH3.WidthStep.securedBank_coeff_read1405 {E A B C : Type*} [Fintype E] [Fintype B]
    [DecidableEq E] (inc : A→E→Prop) [DecidableRel inc]
    (i : A) (sec : E) (he : inc i sec)
    (v : WidthRaw E A B C→ℂ)
    (u : Unit⊕{e // inc i e ∧ e≠sec}→ℂ) :
    let F := fun x : {e // inc i e ∧ e≠sec}=>x.val
    let P := securedBankEquiv1405 inc i sec he
    ((oldYPoly1302 (fun e : {e // inc i e}=>e.val)).map (eval v)).mulVec (u ∘ P.symm)=
      ((oldYPoly1302 (Sum.elim (fun _ : Unit=>sec) F)).map (eval v)).mulVec u ∧
      (u ∘ P.symm) ⟨sec,he⟩=u (.inl ())
```

## WidthSevenShortOdd1442
```lean
theorem RectangularH3.WidthStep.expected_seven_short_odd_tail1442 {b:ℕ}(hb:21≤b) (he:b%2=1) :
    expected 7 b (b+2)=7*(b/2)-1
theorem RectangularH3.WidthStep.grid_seven_short_odd1442 {b:ℕ}(hb:7≤b) (he:b%2=1) :
    GridSpan 7 b (b+2) (expected 7 b (b+2))
```

## WidthShortFourRays1442
```lean
theorem RectangularH3.WidthStep.width_short_ray1442 {a b d:ℕ}(ha:4≤a) (hb:a≤b) (hd:d<a-2)
    (base:GridSpan a b (b+d) (expected a b (b+d)))
    (hR:∀ n:ℕ, expected a (b+2*(n+1)) (b+2*(n+1)+d)=
      expected a (b+2*n) (b+2*n+d)+a) :
    ∀ n:ℕ, GridSpan a (b+2*n) (b+2*n+d) (expected a (b+2*n) (b+2*n+d))
theorem RectangularH3.WidthStep.grid_five_short_even1442 {b:ℕ}(hb:5≤b) (he:b%2=0) :
    GridSpan 5 b (b+2) (expected 5 b (b+2))
theorem RectangularH3.WidthStep.grid_six_short_odd1442 {b:ℕ}(hb:6≤b) (he:b%2=1) :
    GridSpan 6 b (b+3) (expected 6 b (b+3))
theorem RectangularH3.WidthStep.grid_eight_short_odd1442 {b:ℕ}(hb:8≤b) (he:b%2=1) :
    GridSpan 8 b (b+5) (expected 8 b (b+5))
theorem RectangularH3.WidthStep.grid_twelve_short_odd1442 {b:ℕ}(hb:12≤b) (he:b%2=1) :
    GridSpan 12 b (b+9) (expected 12 b (b+9))
```

## WidthShortRaysValid1442
```lean
theorem RectangularH3.Backwards107.valid_width_short_rays1442 : Valid widthShortRaysHit1442
theorem RectangularH3.Backwards107.width_short_rays_first_axes_early1442 {a b c:ℕ}(h:widthShortRaysHit1442 a b c) :
    Piece a b c (deficit a b c) ∧ c<L a b
```
