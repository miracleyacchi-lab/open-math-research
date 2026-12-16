import SplitCols26
import SplitSparse26

namespace RectangularH3.Split26
set_option linter.unusedSimpArgs false
variable {I J K L R S A U B V C : Type*} [DecidableEq I] [DecidableEq J]
  [DecidableEq K] [DecidableEq L]
variable (p : Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C → ℂ)

theorem left_left (i : Row I J K) (v : Col I J K R A B (C ⊕ S)) :
    matrix (zeroInactive p) (rowSplit (.inl i)) (colSplit (.inl v)) =
      matrix (p ∘ injLeft) i v := by
  obtain ⟨i,j,k⟩ := i
  rcases v with (⟨r,i'|j'|k'⟩|⟨a,i'⟩|⟨b,j'⟩|⟨c|s,k'⟩) <;>
    simp [rowSplit,colSplit,matrix,x,y,z,zeroInactive,injLeft,leftXY,leftZ,sideZ,sideAxis] <;> rfl

theorem left_right (i : Row I J K) (v : Col I J L S U V (C ⊕ R)) :
    matrix (zeroInactive p) (rowSplit (.inl i)) (colSplit (.inr v)) = 0 := by
  obtain ⟨i,j,k⟩ := i
  rcases v with (⟨r,i'|j'|k'⟩|⟨a,i'⟩|⟨b,j'⟩|⟨c|s,k'⟩) <;>
    simp [rowSplit,colSplit,matrix,x,y,z,zeroInactive,sideZ,sideAxis]

theorem right_left (i : Row I J L) (v : Col I J K R A B (C ⊕ S)) :
    matrix (zeroInactive p) (rowSplit (.inr i)) (colSplit (.inl v)) = 0 := by
  obtain ⟨i,j,k⟩ := i
  rcases v with (⟨r,i'|j'|k'⟩|⟨a,i'⟩|⟨b,j'⟩|⟨c|s,k'⟩) <;>
    simp [rowSplit,colSplit,matrix,x,y,z,zeroInactive,sideZ,sideAxis]

theorem right_right (i : Row I J L) (v : Col I J L S U V (C ⊕ R)) :
    matrix (zeroInactive p) (rowSplit (.inr i)) (colSplit (.inr v)) =
      matrix (p ∘ injRight) i v := by
  obtain ⟨i,j,k⟩ := i
  rcases v with (⟨r,i'|j'|k'⟩|⟨a,i'⟩|⟨b,j'⟩|⟨c|s,k'⟩) <;>
    simp [rowSplit,colSplit,matrix,x,y,z,zeroInactive,injRight,rightXY,rightZ,sideZ,sideAxis] <;> rfl

end RectangularH3.Split26
