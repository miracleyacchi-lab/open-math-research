/-! Numerical part of an F_1009 right inverse. A left row occupies ten
bits per entry. The right rows have 39-bit lanes. Only Init is required
to reduce a concrete certificate in the kernel. -/
namespace Friedland.Word.Numeric

def lanes : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,b => b+2^39*lanes n b

def entry (r k:Nat) := ((r >>> (10*k)) % 1024) % 1009

def atRow (x:Array Nat) (w k:Nat) := x[k]?.getD 0 &&& lanes w 1023

def dot (w:Nat) (x:Array Nat) (r:Nat) : Nat → Nat
  | 0 => 0
  | n+1 => dot w x r n + entry r n * atRow x w n

def test (n:Nat) (a x:Array Nat) (i:Nat) : Bool :=
  let z := (1008 <<< (39*i)) + dot n x (a[i]?.getD 0) n
  z == 1009*((z/1009) &&& lanes n (2^29-1))

def scan (p:Nat→Bool) : Nat→Bool
  | 0 => true
  | n+1 => scan p n && p n

theorem at_index (p:Nat→Bool) (n:Nat) (h:scan p n=true) (i:Nat) (hi:i<n) :
    p i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact h.2
    · exact ih h.1 hlt

def check (n:Nat) (a x:Array Nat) := scan (test n a x) n
#print axioms at_index
end Friedland.Word.Numeric
