import WideSharedBlockAssembly

namespace RectangularH3.Packet

variable {c : ℕ}
def widePairClass (mate : Fin c → Fin c) (k : Fin c) : Fin c := min k (mate k)

theorem widePairClass_mate (mate : Fin c → Fin c)
    (hm : Function.Involutive mate) (i : Fin c) :
    widePairClass mate (mate i) = widePairClass mate i := by
  simp [widePairClass,hm i,min_comm]

theorem widePairClass_eq_iff (mate : Fin c → Fin c)
    (hm : Function.Involutive mate) (i j : Fin c) :
    widePairClass mate i = widePairClass mate j ↔ i=j ∨ mate i=j := by
  constructor
  · unfold widePairClass
    intro h
    rcases le_total i (mate i) with hi | hi <;> rcases le_total j (mate j) with hj | hj
    · exact Or.inl (by simpa [min_eq_left hi,min_eq_left hj] using h)
    · have hh : i = mate j := by simpa [min_eq_left hi,min_eq_right hj] using h
      exact Or.inr (by simpa only [hm j] using congrArg mate hh)
    · exact Or.inr (by simpa [min_eq_right hi,min_eq_left hj] using h)
    · have hh : mate i = mate j := by simpa [min_eq_right hi,min_eq_right hj] using h
      exact Or.inl (hm.injective hh)
  · rintro (rfl|rfl)
    · rfl
    · exact (widePairClass_mate mate hm i).symm

theorem widePairClass_axis_support (mate : Fin c → Fin c) (i k : Fin c)
    (h : widePairClass mate k ≠ widePairClass mate i) :
    axis i k = 0 := by
  have h' : i ≠ k := fun h' => h (by rw [h'])
  simp [axis,h']

/-- A physical shared row can stay intact in the pair block. -/
theorem widePairClass_share_support (mate : Fin c → Fin c) (hm : Function.Involutive mate)
    (i k : Fin c) (h : widePairClass mate k ≠ widePairClass mate i) :
    (axis i + axis (mate i)) k = 0 := by
  have h' : widePairClass mate k ≠ widePairClass mate (mate i) := by
    rwa [widePairClass_mate mate hm]
  simp only [Pi.add_apply,widePairClass_axis_support mate i k h,
    widePairClass_axis_support mate (mate i) k h',add_zero]

#print axioms widePairClass_eq_iff
#print axioms widePairClass_share_support
end RectangularH3.Packet
