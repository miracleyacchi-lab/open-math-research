import NumericRows

/-! Rectangular products in the Schur complement. The target array is
the additive inverse of the desired answer, with ten bits per digit. -/
namespace Friedland.Word.Numeric
def targetBits (r k:Nat) : Nat→Nat
  | 0 => 0
  | n+1 => entry r k + 2^39*targetBits r (k+1) n

def productRow (v w:Nat) (a x y:Array Nat) (i:Nat) : Bool :=
  let z:=targetBits (y[i]?.getD 0) 0 w + dot w x (a[i]?.getD 0) v
  z == 1009*((z/1009) &&& lanes w (2^29-1))

def productCheck (u v w:Nat) (a x y:Array Nat) :=
  scan (productRow v w a x y) u

theorem product_at (u v w:Nat) (a x y:Array Nat)
    (h:productCheck u v w a x y=true) (i:Fin u) :
    productRow v w a x y i.val=true :=
  at_index (productRow v w a x y) u h i.val i.isLt
#print axioms product_at
end Friedland.Word.Numeric
