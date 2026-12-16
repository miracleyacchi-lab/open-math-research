import PencilWideBudget
namespace RectangularH3.QuotientBinary

/-- The 11 doubled slices each take seven labels, so no GF(2)
inverse data are needed for this seed. -/
theorem seed_12_13_22 : GridSpan 12 13 22 77 :=
  ShortPencil.Wide.grid_divisible (a:=12) (b:=13) (n:=11)
    ⟨by decide,by decide,by decide,by decide⟩ (by decide)

#print axioms seed_12_13_22
end RectangularH3.QuotientBinary
