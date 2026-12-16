import PencilSteinerExpandedGrid
import PencilSteinerProjective

namespace RectangularH3.ShortPencil.Steiner

abbrev projectiveOrder (k : ℕ) := 2^(2*k+3)-1

theorem grid_projective_axes {a b c k n r : ℕ}
    (ha : projectiveOrder k≤a) (hb : projectiveOrder k≤b)
    (hproj : c≤3*n) (hmark : n*projectiveOrder k≤r)
    (hcost : 3*(a*b)+((a-projectiveOrder k)%3+(b-projectiveOrder k)%3)≤
      3*r+projectiveOrder k*L a b) :
    GridSpan a b c r := by
  let t := projectiveOrder k
  let d := (a-t)/3
  let f := (b-t)/3
  let p := (a-t)%3
  let q := (b-t)%3
  have ht : t = 3*binaryS k+1 := (binary_order k).symm
  have hA : a=3*binaryS k+1+3*d+p := by dsimp [d,p]; omega
  have hB : b=3*binaryS k+1+3*f+q := by dsimp [f,q]; omega
  apply grid_of_complex
  apply span_project_last hproj
  apply complex_of_grid
  rw [hA,hB]
  apply grid_expanded (d:=d) (f:=f) (p:=p) (q:=q) (binaryS_pos k) (projectiveDesign k) (by simpa only [←ht] using hmark)
  rwa [←hA,←hB,←ht]

theorem grid_projective_axes_le_two {a b c k n r : ℕ}
    (ha : projectiveOrder k≤a) (hb : projectiveOrder k≤b)
    (hproj : c≤3*n) (hmark : n*projectiveOrder k≤r)
    (hres : (a-projectiveOrder k)%3+(b-projectiveOrder k)%3≤2)
    (hcost : 3*(a*b)≤3*r+projectiveOrder k*L a b) :
    GridSpan a b c r := by
  let t := projectiveOrder k
  let d := (a-t)/3
  let f := (b-t)/3
  let p := (a-t)%3
  let q := (b-t)%3
  have ht : t = 3*binaryS k+1 := (binary_order k).symm
  have hA : a=3*binaryS k+1+3*d+p := by dsimp [d,p]; omega
  have hB : b=3*binaryS k+1+3*f+q := by dsimp [f,q]; omega
  apply grid_of_complex
  apply span_project_last hproj
  apply complex_of_grid
  rw [hA,hB]
  apply grid_expanded_le_two (d:=d) (f:=f) (p:=p) (q:=q) (binaryS_pos k) (projectiveDesign k)
    (by simpa only [←ht] using hmark) hres
  rwa [←hA,←hB,←ht]

#print axioms grid_projective_axes
#print axioms grid_projective_axes_le_two
end RectangularH3.ShortPencil.Steiner
