import ResearchVerification.Friedland.SquareH2.PackedSquareUnit1009
import ResearchVerification.Friedland.SquareH2.PackedChunkedRows1009
import Lean.Elab.Eval
import Lean.Meta.Closure

/-! Closed, untrusted certificate production followed by bounded kernel proofs.
The executable producer is never used as a proof oracle. The checked theorem
is PackedSquareUnit1009.unit_of_rows, and all concrete arithmetic obligations
use decide +kernel, not native_decide. The generated data remain in the
compilation environment and are not bulk source files in the repository. -/
namespace ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009
open Matrix PackedRectangular1009
open Lean Meta Elab Tactic

theorem drop_value (b : ℕ) (cs : List ℕ) (start len v w h t : ℕ)
    (hw : v / b^((cs.drop start).take len).length = w)
    (hh : PackedChunkedRows1009.dotList b ((cs.drop start).take len) v = h)
    (ht : PackedChunkedRows1009.dotList b (cs.drop (start+len)) w = t) :
    PackedChunkedRows1009.dotList b (cs.drop start) v = h+t := by
  have H := PackedChunkedRows1009.append_value b
    ((cs.drop start).take len) ((cs.drop start).drop len) v w h t
    hw hh (by simpa only [List.drop_drop] using ht)
  simpa only [List.take_append_drop] using H

def chunkIndex {n k : ℕ} (hn : 0<n) (b : Fin k) (j : Fin 16) : Fin n :=
  ⟨(16*b.val+j.val)%n,Nat.mod_lt _ hn⟩

theorem code_of_chunks {n k : ℕ} (hn : 0<n) (hk : n≤16*k)
    (c : ℕ) (f g : Fin n → ℕ)
    (hc : c=PackedProduct.packNat (base n) g)
    (h : ∀ b : Fin k,∀ j : Fin 16,f (chunkIndex hn b j)=g (chunkIndex hn b j)) :
    c=PackedProduct.packNat (base n) f := by
  have he : f=g := by
    funext i
    let b : Fin k := ⟨i.val/16,by have hi := i.isLt; omega⟩
    let j : Fin 16 := ⟨i.val%16,Nat.mod_lt _ (by decide)⟩
    have hi : chunkIndex hn b j=i := by
      apply Fin.ext
      change (16*(i.val/16)+i.val%16)%n=i.val
      rw [Nat.div_add_mod, Nat.mod_eq_of_lt i.isLt]
    simpa only [hi] using h b j
  rw [he]
  exact hc

/-- This is only a witness producer. A wrong return value cannot prove
a theorem, because every emitted product is checked independently. -/
private def invScalar (x : ℕ) : ℕ := Id.run do
  let mut z := 1
  for _ in [:1007] do
    z := (z*x)%1009
  return z

def inverseMod (input : Array (Array ℤ)) : Option (Array (Array ℕ)) := Id.run do
  let n := input.size
  if input.any (fun row => row.size != n) then return none
  let mut M := (Array.range n).map fun i =>
    (input[i]!).map (fun x => (x%1009).toNat) ++
      (Array.range n).map (fun j => if i=j then 1 else 0)
  for k in [:n] do
    let mut p := n
    for i in [k:n] do
      if (M[i]!)[k]! ≠ 0 then
        p := i
        break
    if p=n then return none
    let a := M[k]!
    let b := M[p]!
    M := (M.set! k b).set! p a
    let inv := invScalar b[k]!
    if inv*b[k]!%1009 ≠ 1 then return none
    let upper := b.map (fun x => x*inv%1009)
    M := M.set! k upper
    for i in [:n] do
      if i ≠ k then
        let mut row := M[i]!
        let z := row[k]!
        if z ≠ 0 then
          for j in [k:2*n] do
            row := row.set! j ((row[j]!+1009-(z*upper[j]!)%1009)%1009)
          M := M.set! i row
  return some (M.map (fun row => row.extract n (2*n)))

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

syntax (name := packedRowClose) "packed_row_close1009 " term:max ", " term:max ", " num : tactic

elab_rules : tactic
  | `(tactic| packed_row_close1009 $rs:term, $cs:term, $i:num) => unsafe do
    withMainContext do
      let ty := toTypeExpr (Array ℕ)
      let rows ← Term.evalTerm (Array ℕ) ty rs
      let codes ← Term.evalTerm (Array ℕ) ty cs
      closeDot rs cs rows codes i.getNat

private def declareRows (label : Name) (rows : Array ℕ) : TacticM (TSyntax `term) := do
  let name ← mkAuxDeclName (kind := label)
  let e ← mkAuxDefinitionFor name (toExpr rows) (compile := false)
  return ⟨(mkIdent e.constName!).raw⟩

syntax (name := packedUnitReplay) "packed_unit1009 " term:max " dim " num : tactic

elab_rules : tactic
  | `(tactic| packed_unit1009 $a:term dim $n:num) => unsafe do
    withMainContext do
      let size := n.getNat
      if size=0 ∨ size>4096 then
        throwError "packed certificate dimension outside 1..4096"
      let nn := numTerm size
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
      evalTactic (← `(tactic| intro i; fin_cases i))
      let checks ← getGoals
      if checks.length ≠ size then throwError "unexpected code-check inventory"
      let kk := numTerm ((size+15)/16)
      for j in [:size] do
        setGoals [checks[j]!]
        let dd := numTerm digits[j]!
        evalTactic (← `(tactic|
          apply code_of_chunks (k := $kk) (hn := by decide) (hk := by decide)
            (g := fun l => ($dd / 1009^l.val)%1009)))
        let [gcode,gchunk] := ← getGoals | throwError "expected code and chunk checks"
        setGoals [gcode]
        evalTactic (← `(tactic| decide +kernel))
        setGoals [gchunk]
        evalTactic (← `(tactic| intro b; fin_cases b <;> decide +kernel))
      setGoals [gp]
      evalTactic (← `(tactic| intro i; fin_cases i))
      let products ← getGoals
      if products.length ≠ size then throwError "unexpected product-check inventory"
      for j in [:size] do
        setGoals [products[j]!]
        let ii := numTerm j
        evalTactic (← `(tactic| change PackedRectangular1009.rowCheck
          (1 : Matrix (Fin $nn) (Fin $nn) (ZMod 1009))
          (PackedRectangular1009.packedMatrix $rs) $cf ($ii : Fin $nn)))
        evalTactic (← `(tactic| unfold PackedRectangular1009.rowCheck))
        evalTactic (← `(tactic| rw [PackedChunkedRows1009.rowSum_eq $rs $cf ($ii : Fin $nn)
          ($cs).toList (PackedChunkedRows1009.ofFn_getD $nn $cs (by decide +kernel))]))
        -- The rowSum rewrite retains the Fin coercion on the array index.
        -- Expose its exact natural-number value before the scalar rewrites.
        evalTactic (← `(tactic| change
          (Nat.digitsAppend (PackedRectangular1009.base $nn) $nn
            (PackedChunkedRows1009.dotList 1009 ($cs).toList
              (($rs)[$ii]?.getD 0))).map (fun x => x%1009)=_))
        closeDot rs cs rows codes j
      unless (← getGoals).isEmpty do
        throwError "unfinished packed certificate obligations"

private def smokeRows : Array ℕ :=
  #[Nat.ofDigits 1009 (List.replicate 17 1)]
private def smokeCodes : Array ℕ := Array.replicate 17 1

set_option maxRecDepth 100000 in
theorem smoke_chunks : PackedChunkedRows1009.dotList 1009 smokeCodes.toList
    (smokeRows[0]?.getD 0)=17 := by
  packed_row_close1009 smokeRows, smokeCodes, 0

private def smokeMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => if i=j then 2 else 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smoke_unit : IsUnit (smokeMatrix.map (Int.castRingHom ℂ)) := by
  packed_unit1009 smokeMatrix dim 2

private def smokeSize : ℕ := (#[0,1,2] : Array ℕ).size
private def smokeDependentMatrix : Matrix (Fin smokeSize) (Fin smokeSize) ℤ :=
  fun i j => if i=j then 2 else 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smoke_dependent_unit : IsUnit (smokeDependentMatrix.map (Int.castRingHom ℂ)) := by
  packed_unit1009 smokeDependentMatrix dim 3

#print axioms smoke_dependent_unit
#print axioms drop_value
#print axioms code_of_chunks
#print axioms smoke_chunks
#print axioms smoke_unit
end ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009
