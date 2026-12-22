import StarFastPacking0450
namespace RectangularH3.StarBlocks0338
open Packed5 SparseTangentPacked2033

/-- Aligned data trees use exactly the same raw word at each address. The
checker compares each leaf once, rather than repeatedly traversing both
large literal trees to check each Fin address separately. -/
def treeWideOK (n : ℕ) : Tree → Tree → Bool
  | .leaf x,.leaf y => if x=0 then y==0 else y==widenWord 3 8 n x
  | .fork l r,.fork L R => treeWideOK n l L && treeWideOK n r R
  | _,_ => false

theorem widenWord_zero0615 (step base n : ℕ) : widenWord step base n 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [widenWord,ih]

theorem treeWideOK_at0615 (n : ℕ) (B W : Tree) (h : treeWideOK n B W=true)
    (i : ℕ) : W.at i=widenWord 3 8 n (B.at i) := by
  induction B generalizing W i with
  | leaf x =>
    cases W with
    | leaf y =>
      by_cases hx : x=0
      · subst x
        have hy : y=0 := by simpa [treeWideOK] using h
        simp [Tree.at,hy,widenWord_zero0615]
      · have he : y=widenWord 3 8 n x := eq_of_beq (by simpa [treeWideOK,hx] using h)
        simpa only [Tree.at] using he
    | fork l r => simp [treeWideOK] at h
    | window T s => simp [treeWideOK] at h
  | fork l r ihl ihr =>
    cases W with
    | leaf x => simp [treeWideOK] at h
    | window T s => simp [treeWideOK] at h
    | fork L R =>
      have h2 : treeWideOK n l L=true ∧ treeWideOK n r R=true := by simpa only [treeWideOK,Bool.and_eq_true] using h
      simp only [Tree.at]
      split <;> rename_i hi
      · exact ihl L h2.1 (i/2)
      · exact ihr R h2.2 (i/2)
  | window T s ih => cases W <;> simp [treeWideOK] at h

theorem treeWideOK_pack0615 (n : ℕ) (B W : Tree) (h : treeWideOK n B W=true)
    (i : ℕ) : W.at i=pack 8192 n (entry B i) :=
  wide_input_fast B W n i (treeWideOK_at0615 n B W h i)

theorem treeWideOK_fork0615 (n : ℕ) (l r L R : Tree)
    (hl : treeWideOK n l L=true) (hr : treeWideOK n r R=true) :
    treeWideOK n (.fork l r) (.fork L R)=true := by
  simp only [treeWideOK,hl,hr,Bool.true_and]

#print axioms treeWideOK_pack0615
#print axioms treeWideOK_fork0615
end RectangularH3.StarBlocks0338
