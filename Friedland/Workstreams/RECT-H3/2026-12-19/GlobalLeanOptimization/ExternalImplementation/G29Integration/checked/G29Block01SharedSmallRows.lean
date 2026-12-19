import G29Block01SharedReadback
import G29Block01SharedSeeds

namespace RectangularH3.External.G29
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def sharedSource01 (b : Bool) : Fin 608 := if b then 121 else 120
def sharedSeed01 (b : Bool) : Nat := if b then 317661904 else 1374087476
def ownerSeed01 (k : Fin 2) : Nat := if k.val = 0 then 1 else 1003765604

theorem sharedSeed01_exact (b : Bool) : pmAt ((sharedSource01 b).val*72) = sharedSeed01 b := by
  rw [pmAt_advance]
  cases b <;> decide +kernel

theorem ownerSeed01_exact (k : Fin 2) : pmAt ((ownerLift01 k).val*72) = ownerSeed01 k := by
  rw [pmAt_advance]
  fin_cases k <;> decide +kernel

def fastX01 (s : Nat) (p : Fin 25) : F01 := (pmAdvance (p.val+1) s % 1009 : Nat)
def fastY01 (s : Nat) (q : Fin 47) : F01 := (pmAdvance (25+q.val+1) s % 1009 : Nat)

theorem rawX01_eq_fast (x : Fin 608) (p : Fin 25) (s : Nat)
    (h : pmAt (x.val*72) = s) : (rawX01Int x p : F01) = fastX01 s p := by
  rw [rawX01Int_eq, Nat.add_assoc, pmAt_add_advance, h]
  exact Int.cast_natCast _

theorem rawY01_eq_fast (x : Fin 608) (q : Fin 47) (s : Nat)
    (h : pmAt (x.val*72) = s) : (rawY01Int x q : F01) = fastY01 s q := by
  rw [rawY01Int_eq, Nat.add_assoc, pmAt_add_advance, h]
  exact Int.cast_natCast _

def sharedXFast01 (k : Fin 2) (b : Bool) (p : Fin 24) : F01 :=
  fastX01 (sharedSeed01 b) p.succ -
    (fastX01 (ownerSeed01 k) p.succ / fastX01 (ownerSeed01 k) 0) * fastX01 (sharedSeed01 b) 0

def sharedYFast01 (k : Fin 2) (b : Bool) (q : Fin 46) : F01 :=
  fastY01 (sharedSeed01 b) q.succ -
    (fastY01 (ownerSeed01 k) q.succ / fastY01 (ownerSeed01 k) 0) * fastY01 (sharedSeed01 b) 0

theorem sharedProd01_fast_eq (k : Fin 2) (b : Bool) (p : Fin 24) (q : Fin 46) :
    shared01_product k (sharedSource01 b) (sharedSource01 (!b)) p q =
      sharedXFast01 k b p * sharedYFast01 k (!b) q := by
  unfold shared01_product sharedXFast01 sharedYFast01
  simp only [xmod01,ymod01, rawX01_eq_fast _ _ _ (sharedSeed01_exact _),
    rawY01_eq_fast _ _ _ (sharedSeed01_exact _),
    rawX01_eq_fast _ _ _ (ownerSeed01_exact _),
    rawY01_eq_fast _ _ _ (ownerSeed01_exact _)]

#print axioms sharedSeed01_exact
#print axioms sharedProd01_fast_eq
end
end RectangularH3.External.G29
