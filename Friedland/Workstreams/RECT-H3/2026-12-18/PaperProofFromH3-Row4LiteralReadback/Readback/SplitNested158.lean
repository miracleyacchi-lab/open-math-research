import ClearedPivot154

/-! The exact nested adjugate frame used by the paired modular replay.
Every coordinate of the resulting donor row is integral polynomial
in the original owner quotient matrix, with no choice at a later point. -/
namespace RectangularH3.SmallWide.Split158
open RectangularH3.Packet RectangularH3.SmallWide.Split154 Matrix

variable {R S : Type*} [CommRing R] [CommRing S]
variable {m k d h t : ℕ}

theorem map_clearedDonor (φ : R →+* S) (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin k) R) (want : Fin d → R) :
    φ ∘ clearedDonor E Y want = clearedDonor E (Y.map φ) (φ ∘ want) := by
  funext i
  exact congrFun (clearedKernel_specialize φ (Y.submatrix (inPart E) id)
    (Y.submatrix (outPart E) id) want) (E.symm i)

def donorFrame (E : Fin k ⊕ Fin d ≃ Fin m) (Y : Matrix (Fin m) (Fin k) R) :
    Matrix (Fin d) (Fin m) R :=
  Matrix.of fun j => clearedDonor E Y (Pi.single j 1)

def earlierFrame (E : Fin k ⊕ Fin d ≃ Fin m) (Y : Matrix (Fin m) (Fin k) R)
    (earlier : Fin h → Fin m) : Matrix (Fin d) (Fin h) R :=
  (donorFrame E Y).submatrix id earlier

def nestedDonor (E : Fin k ⊕ Fin d ≃ Fin m) (Y : Matrix (Fin m) (Fin k) R)
    (earlier : Fin h → Fin m) (T : Fin h ⊕ Fin t ≃ Fin d) (want : Fin t → R) : Fin m → R :=
  vecMul (clearedDonor T (earlierFrame E Y earlier) want) (donorFrame E Y)

theorem donorFrame_killed (E : Fin k ⊕ Fin d ≃ Fin m) (Y : Matrix (Fin m) (Fin k) R) :
    donorFrame E Y * Y=0 := by
  ext i j
  change vecMul (clearedDonor E Y (Pi.single i 1)) Y j=0
  exact congrFun (clearedDonor_killed E Y (Pi.single i 1)) j

theorem nestedDonor_killed (E : Fin k ⊕ Fin d ≃ Fin m) (Y : Matrix (Fin m) (Fin k) R)
    (earlier : Fin h → Fin m) (T : Fin h ⊕ Fin t ≃ Fin d) (want : Fin t → R) :
    vecMul (nestedDonor E Y earlier T want) Y=0 := by
  rw [nestedDonor,vecMul_vecMul,donorFrame_killed,vecMul_zero]

theorem nestedDonor_earlier (E : Fin k ⊕ Fin d ≃ Fin m) (Y : Matrix (Fin m) (Fin k) R)
    (earlier : Fin h → Fin m) (T : Fin h ⊕ Fin t ≃ Fin d) (want : Fin t → R) (l : Fin h) :
    nestedDonor E Y earlier T want (earlier l)=0 := by
  have hw := congrFun (clearedDonor_killed T (earlierFrame E Y earlier) want) l
  exact hw

theorem map_donorFrame (φ : R →+* S) (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin k) R) :
    (donorFrame E Y).map φ = donorFrame E (Y.map φ) := by
  ext i j
  have he : φ ∘ (Pi.single i (1:R) : Fin d→R) = Pi.single i 1 := by
    funext l
    by_cases h : i=l
    · subst l
      simp [Function.comp_apply]
    · simp [Function.comp_apply,Pi.single_eq_of_ne (Ne.symm h)]
  change φ (clearedDonor E Y (Pi.single i 1) j) = clearedDonor E (Y.map φ) (Pi.single i 1) j
  rw [← he]
  exact congrFun (map_clearedDonor φ E Y (Pi.single i 1)) j

theorem map_earlierFrame (φ : R →+* S) (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin k) R) (earlier : Fin h → Fin m) :
    (earlierFrame E Y earlier).map φ = earlierFrame E (Y.map φ) earlier := by
  ext i j
  exact congrFun (congrFun (map_donorFrame φ E Y) i) (earlier j)

theorem map_nestedDonor (φ : R →+* S) (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin k) R) (earlier : Fin h → Fin m)
    (T : Fin h ⊕ Fin t ≃ Fin d) (want : Fin t → R) :
    φ ∘ nestedDonor E Y earlier T want = nestedDonor E (Y.map φ) earlier T (φ ∘ want) := by
  rw [nestedDonor,map_vecMul_cleared,map_clearedDonor,map_earlierFrame,map_donorFrame]
  rfl

/-- The projected middle combination keeps precisely the literal core
labels, while the earlier-tail restrictions were imposed in the full
donor chart before discarding the noncore coordinates. -/
def coreRows {b : ℕ} (Y : Matrix (Fin m) (Fin b) R) (core : Fin m → Bool) :
    Matrix (Fin m) (Fin b) R :=
  Matrix.of fun i j => if core i then Y i j else 0

theorem map_coreRows {b : ℕ} (φ : R →+* S) (Y : Matrix (Fin m) (Fin b) R)
    (core : Fin m → Bool) :
    (coreRows Y core).map φ = coreRows (Y.map φ) core := by
  ext i j
  by_cases h : core i=true <;> simp [coreRows,h]

def projectedNested {b K : ℕ} (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin b) R) (succ : Matrix (Fin b) (Fin k) R)
    (F : Matrix (Fin b) (Fin K) R) (core : Fin m → Bool) (earlier : Fin h → Fin m)
    (T : Fin h ⊕ Fin t ≃ Fin d) (want : Fin t → R) : Fin K → R :=
  vecMul (nestedDonor E (Y*succ) earlier T want) (coreRows Y core * F)

theorem map_projectedNested {b K : ℕ} (φ : R →+* S) (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin b) R) (succ : Matrix (Fin b) (Fin k) R)
    (F : Matrix (Fin b) (Fin K) R) (core : Fin m → Bool) (earlier : Fin h → Fin m)
    (T : Fin h ⊕ Fin t ≃ Fin d) (want : Fin t → R) :
    φ ∘ projectedNested E Y succ F core earlier T want =
      projectedNested E (Y.map φ) (succ.map φ) (F.map φ) core earlier T (φ ∘ want) := by
  rw [projectedNested,map_vecMul_cleared,map_nestedDonor,Matrix.map_mul,Matrix.map_mul,map_coreRows]
  rfl

#print axioms nestedDonor_killed
#print axioms nestedDonor_earlier
#print axioms map_projectedNested
end RectangularH3.SmallWide.Split158
