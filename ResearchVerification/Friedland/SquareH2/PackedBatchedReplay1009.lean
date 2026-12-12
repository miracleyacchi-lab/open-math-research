import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

/-! Preserve the exact packed rank certificate, but elaborate only one
16-row tile at a time. Each finished tile is an independent auxiliary
theorem. A separate metavariable context prevents the main proof from
retaining all intermediate row goals simultaneously. Native execution
only proposes integer data; the existing checked product theorem and
decide +kernel still prove every concrete obligation. -/
namespace ResearchVerification.Friedland.SquareH2.PackedBatchedReplay1009
open Matrix PackedRectangular1009 PackedUnitReplayTactic1009
open Lean Meta Elab Tactic

theorem all_of_chunks {n k : ℕ} (hn : 0<n) (hk : n≤16*k)
    (P : Fin n → Prop)
    (h : ∀ b : Fin k,∀ j : Fin 16,P (chunkIndex hn b j)) :
    ∀ i,P i := by
  intro i
  let b : Fin k := ⟨i.val/16,by have hi := i.isLt; omega⟩
  let j : Fin 16 := ⟨i.val%16,Nat.mod_lt _ (by decide)⟩
  have he : chunkIndex hn b j=i := by
    apply Fin.ext
    change (16*(i.val/16)+i.val%16)%n=i.val
    rw [Nat.div_add_mod,Nat.mod_eq_of_lt i.isLt]
  simpa only [he] using h b j

private def numTerm (n : ℕ) : TSyntax `term :=
  ⟨Syntax.mkNumLit (toString n)⟩

private structure Segment where
  start : ℕ
  len : ℕ
  v : ℕ
  w : ℕ
  value : ℕ
  deriving Inhabited

/-- Given actual closed row codes, generate exact suffix equalities.
Only 16 packed multiplications occur in each arithmetic leaf. -/
private def closeDot (rs cs : TSyntax `term) (rows codes : Array ℕ)
    (i : ℕ) : TacticM Unit := do
  let n := codes.size
  if i ≥ rows.size then throwError "packed row index out of range"
  let v := rows[i]!
  let mut suffix := v
  let mut segments : Array Segment := #[]
  for k in [:(n+15)/16] do
    let start := 16*k
    let len := min 16 (n-start)
    let w0 := suffix
    let mut h := 0
    for j in [start:start+len] do
      h := h+(suffix%1009)*codes[j]!
      suffix := suffix/1009
    segments := segments.push ⟨start,len,w0,suffix,h⟩
  let mut total := 0
  let mut tail := mkIdent (← mkFreshUserName `packedTail)
  let nStx := numTerm n
  let suffixStx := numTerm suffix
  evalTactic (← `(tactic| have $tail : PackedChunkedRows1009.dotList 1009
    (($cs).toList.drop $nStx) $suffixStx = 0 := by decide +kernel))
  for k in [:segments.size] do
    let seg := segments[segments.size-1-k]!
    let lo := numTerm seg.start
    let len := numTerm seg.len
    let vv := numTerm seg.v
    let ww := numTerm seg.w
    let hh := numTerm seg.value
    let tt := numTerm total
    let result := numTerm (seg.value+total)
    let next := mkIdent (← mkFreshUserName `packedTail)
    let tailTerm : TSyntax `term := ⟨tail.raw⟩
    evalTactic (← `(tactic| have $next : PackedChunkedRows1009.dotList 1009
      (($cs).toList.drop $lo) $vv = $result := by
        exact drop_value 1009 ($cs).toList $lo $len $vv $ww $hh $tt
          (by decide +kernel) (by decide +kernel) $tailTerm))
    tail := next
    total := seg.value+total
  let hv := mkIdent (← mkFreshUserName `packedIndex)
  let hs := mkIdent (← mkFreshUserName `packedSum)
  let ii := numTerm i
  let vv := numTerm v
  let ss := numTerm total
  let tailTerm : TSyntax `term := ⟨tail.raw⟩
  evalTactic (← `(tactic| have $hv : (($rs)[$ii]?.getD 0 : ℕ) = $vv := by
    decide +kernel))
  evalTactic (← `(tactic| have $hs : PackedChunkedRows1009.dotList 1009
    ($cs).toList $vv = $ss := by
      simpa only [List.drop_zero] using $tailTerm))
  let hvTerm : TSyntax `term := ⟨hv.raw⟩
  let hsTerm : TSyntax `term := ⟨hs.raw⟩
  evalTactic (← `(tactic| rw [$hvTerm:term, $hsTerm:term]))
  unless (← getGoals).isEmpty do
    evalTactic (← `(tactic| decide +kernel))


private def declareRows (label : Name) (rows : Array ℕ) : TacticM (TSyntax `term) := do
  let name ← mkAuxDeclName (kind := label)
  let e ← mkAuxDefinitionFor name (toExpr rows) (compile := false)
  return ⟨(mkIdent e.constName!).raw⟩



/-- Seal a completed tile as a kernel-checked auxiliary theorem, then
discard its temporary metavariable assignments. -/
private def proveTile (g : MVarId) (prove : TacticM Unit) : TacticM Unit :=
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let saved ← getMCtx
    let fresh ← mkFreshExprSyntheticOpaqueMVar ty
    setGoals [fresh.mvarId!]
    prove
    Term.synthesizeSyntheticMVarsNoPostponing
    unless (← getUnsolvedGoals).isEmpty do
      throwError "unfinished exact packed tile"
    let pr ← instantiateMVars fresh
    if pr.hasMVar then throwError "unresolved metavariable in packed tile"
    let sealed ← mkAuxTheorem ty pr (kind? := some `packedTile) (cache := false)
    setMCtx saved
    g.assign sealed
    setGoals []

syntax (name := packedBatchedReplay) "packed_batched_unit1009 " term:max " dim " num : tactic

elab_rules : tactic
  | `(tactic| packed_batched_unit1009 $a:term dim $n:num) => unsafe do
    withMainContext do
      let size := n.getNat
      if size=0 ∨ size>4096 then throwError "packed dimension outside 1..4096"
      let nn := numTerm size
      let tiles := (size+15)/16
      let kk := numTerm tiles
      let matrixTerm ← `(term| Array.ofFn (fun i : Fin $nn =>
        Array.ofFn (fun j : Fin $nn => ($a) i j)))
      let input ← Term.evalTerm (Array (Array ℤ)) (toTypeExpr (Array (Array ℤ))) matrixTerm
      let some inverse := inverseMod input | throwError "singular modular witness"
      let matrix := input.map (fun row => row.map (fun x => (x%1009).toNat))
      let rows := inverse.map (fun row => Nat.ofDigits 1009 row.toList)
      let codes := matrix.map (fun row => Nat.ofDigits (1016064*size+2) row.toList)
      let digits := matrix.map (fun row => Nat.ofDigits 1009 row.toList)
      let rs ← declareRows `packedInverse rows
      let cs ← declareRows `packedCodes codes
      let cf ← `(term| fun i : Fin $nn => ($cs)[i.val]?.getD 0)
      evalTactic (← `(tactic| apply PackedSquareUnit1009.unit_of_rows (n := $nn)
        ($a) (PackedRectangular1009.packedMatrix $rs) $cf))
      let [gc,gp] := ← getGoals | throwError "expected two exact certificate obligations"
      setGoals [gc]
      evalTactic (← `(tactic| apply all_of_chunks (k := $kk) (hn := by decide) (hk := by decide)))
      evalTactic (← `(tactic| intro b; fin_cases b))
      let checks ← getGoals
      if checks.length ≠ tiles then throwError "code tile inventory mismatch"
      for b in [:tiles] do
        proveTile checks[b]! do
          evalTactic (← `(tactic| intro j; fin_cases j))
          let goals ← getGoals
          if goals.length ≠ 16 then throwError "code row inventory mismatch"
          for j in [:16] do
            setGoals [goals[j]!]
            let idx := (16*b+j)%size
            let dd := numTerm digits[idx]!
            evalTactic (← `(tactic| apply code_of_chunks (k := $kk)
              (hn := by decide) (hk := by decide)
              (g := fun l => ($dd / 1009^l.val)%1009)))
            let [gcode,gchunk] := ← getGoals | throwError "expected code and chunk checks"
            setGoals [gcode]
            evalTactic (← `(tactic| decide +kernel))
            setGoals [gchunk]
            evalTactic (← `(tactic| intro b; fin_cases b <;> decide +kernel))
      setGoals [gp]
      evalTactic (← `(tactic| apply all_of_chunks (k := $kk) (hn := by decide) (hk := by decide)))
      evalTactic (← `(tactic| intro b; fin_cases b))
      let products ← getGoals
      if products.length ≠ tiles then throwError "product tile inventory mismatch"
      for b in [:tiles] do
        proveTile products[b]! do
          evalTactic (← `(tactic| intro j; fin_cases j))
          let goals ← getGoals
          if goals.length ≠ 16 then throwError "product row inventory mismatch"
          for j in [:16] do
            setGoals [goals[j]!]
            let idx := (16*b+j)%size
            let ii := numTerm idx
            evalTactic (← `(tactic| change PackedRectangular1009.rowCheck
              (1 : Matrix (Fin $nn) (Fin $nn) (ZMod 1009))
              (PackedRectangular1009.packedMatrix $rs) $cf ($ii : Fin $nn)))
            evalTactic (← `(tactic| unfold PackedRectangular1009.rowCheck))
            evalTactic (← `(tactic| rw [PackedChunkedRows1009.rowSum_eq $rs $cf ($ii : Fin $nn)
              ($cs).toList (PackedChunkedRows1009.ofFn_getD $nn $cs (by decide +kernel))]))
            evalTactic (← `(tactic| change
              (Nat.digitsAppend (PackedRectangular1009.base $nn) $nn
                (PackedChunkedRows1009.dotList 1009 ($cs).toList
                  (($rs)[$ii]?.getD 0))).map (fun x => x%1009)=_))
            closeDot rs cs rows codes idx
      unless (← getGoals).isEmpty do throwError "unfinished batched certificate"

-- Non-multiple-of-16 smoke checks exercise the wraparound tail tile.
private def smokeMatrix : Matrix (Fin 17) (Fin 17) ℤ :=
  fun i j => if i=j then 2 else if i.val+1=j.val then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smoke_batched_unit : IsUnit (smokeMatrix.map (Int.castRingHom ℂ)) := by
  packed_batched_unit1009 smokeMatrix dim 17

#print axioms all_of_chunks
#print axioms smoke_batched_unit
end ResearchVerification.Friedland.SquareH2.PackedBatchedReplay1009
