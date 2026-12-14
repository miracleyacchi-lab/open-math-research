import LinearDot

/-! Evaluate four adjacent coefficients at a time. The last block has
zero to three entries. The length test concerns only the right operand. -/
namespace Friedland.Word.Numeric.ChunkDot

def run (m : Nat) : Nat → List Nat → Nat
  | r, a::b::c::d::xs =>
      (r%1024%1009) * (a &&& m) +
      (((r >>> 10)%1024%1009) * (b &&& m) +
      (((r >>> 20)%1024%1009) * (c &&& m) +
      (((r >>> 30)%1024%1009) * (d &&& m) + run m (r >>> 40) xs)))
  | r, [a,b,c] =>
      (r%1024%1009) * (a &&& m) +
      (((r >>> 10)%1024%1009) * (b &&& m) + ((r >>> 20)%1024%1009) * (c &&& m))
  | r, [a,b] => (r%1024%1009) * (a &&& m) + ((r >>> 10)%1024%1009) * (b &&& m)
  | r, [a] => (r%1024%1009) * (a &&& m)
  | _, [] => 0

theorem run_eq (m r : Nat) (xs : List Nat) (i : Nat) :
    run m (r >>> (10*i)) xs = LinearDot.run m r xs.length i xs := by
  have gen : ∀ (u : Nat) (ys : List Nat) (j : Nat), u = r >>> (10*j) →
      run m u ys = LinearDot.run m r ys.length j ys := by
    intro u ys
    induction u, ys using run.induct with
    | case1 u a b c d ys ih =>
      intro j h
      subst u
      have aux := ih (j+1+1+1+1) (by rw [← Nat.shiftRight_add]; congr 1)
      rw [run, aux]
      simp only [List.length_cons, LinearDot.run, List.head?_cons, List.tail_cons,
        Option.getD_some, entry, ← Nat.shiftRight_add, Nat.mul_succ, Nat.add_assoc]
    | _ =>
      intro j h
      rw [h]
      simp only [run, LinearDot.run, List.length_cons, List.length_nil, List.head?_cons,
        List.tail_cons, Option.getD_some, entry, Nat.add_zero, ← Nat.shiftRight_add, Nat.mul_succ,
        Nat.add_assoc]
  exact gen _ xs i rfl

theorem packed (m r n : Nat) (x : Array Nat) (size : x.size = n) :
    run m r x.toList = LinearDot.run m r n 0 x.toList := by
  simpa only [Nat.mul_zero, Nat.shiftRight_zero, Array.length_toList, size] using
    run_eq m r x.toList 0

def unit (n : Nat) (a x : Array Nat) (i : Nat) : Bool :=
  let z := (1008 <<< (39*i)) + run (lanes n 1023) (a[i]?.getD 0) x.toList
  z == 1009*((z/1009) &&& lanes n (2^29-1))

theorem unit_eq (n : Nat) (a x : Array Nat) (size : x.size = n) :
    unit n a x = LinearDot.unitRow n a x := by
  funext i
  unfold unit LinearDot.unitRow
  rw [packed _ _ n x size]

theorem check_ok (n : Nat) (a x : Array Nat) (size : x.size = n)
    (h : scan (unit n a x) n = true) : check n a x = true := by
  rw [unit_eq n a x size] at h
  exact LinearDot.unit_ok _ _ _ h

def row (w : Nat) (a x y : Array Nat) (i : Nat) : Bool :=
  let z := targetBits (y[i]?.getD 0) 0 w + run (lanes w 1023) (a[i]?.getD 0) x.toList
  z == 1009*((z/1009) &&& lanes w (2^29-1))

theorem product_ok (u v w : Nat) (a x y : Array Nat) (size : x.size = v)
    (h : scan (row w a x y) u = true) : productCheck u v w a x y = true := by
  have eq : row w a x y = LinearDot.row v w a x y := by
    funext i
    unfold row LinearDot.row
    rw [packed _ _ v x size]
  rw [eq] at h
  exact LinearDot.product_ok _ _ _ _ _ _ h

#print axioms run_eq
#print axioms packed
#print axioms unit_eq
#print axioms check_ok
#print axioms product_ok
end Friedland.Word.Numeric.ChunkDot
