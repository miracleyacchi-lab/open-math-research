import StarFastPacking0450
namespace RectangularH3.StarBlocks0338
open Packed5 SparseTangentPacked2033

theorem projRange_sound {a b c r n : ℕ} (row : Fin n → TensorIndex a b c)
    (X Y Z W Q : Tree) (hn : 0<n) (off count : ℕ) (hc : off+count≤n)
    (h : verifyRange (fun j => projCheckFast (r:=r) row X Y Z W Q
      ⟨(off+j)%n,Nat.mod_lt _ hn⟩) count=true) (i : Fin count) :
    projCheck (r:=r) row X Y Z W Q ⟨off+i.val,by have := i.isLt;omega⟩=true := by
  apply projCheckFast_sound
  have h' := verifyRange_at h i.isLt
  change projCheckFast (r:=r) row X Y Z W Q ⟨(off+i.val)%n, _⟩=true at h'
  have he : (⟨(off+i.val)%n, Nat.mod_lt _ hn⟩ : Fin n) =
      ⟨off+i.val,by have := i.isLt;omega⟩ := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by have := i.isLt;omega)
  rwa [he] at h'

#print axioms projRange_sound
end RectangularH3.StarBlocks0338
