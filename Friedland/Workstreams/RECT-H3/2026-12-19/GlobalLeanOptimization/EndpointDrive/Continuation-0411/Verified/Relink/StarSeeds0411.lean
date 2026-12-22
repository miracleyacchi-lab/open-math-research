import StarGenericGrid0411

namespace RectangularH3.StarBlocks0338
open Matrix
open scoped BigOperators

def repeatOne {b c r n} (P : Marks b c r 1 ℂ) : Marks b c r n ℂ where
  x0 := P.x0
  y0 := P.y0
  z0 := P.z0
  x1 _ := P.x1 0
  y1 _ := P.y1 0
  z1 _ := P.z1 0

def extendPair {b c r n} (P : Marks b c r 2 ℂ) (p : Pair n) : Marks b c r n ℂ where
  x0 := P.x0
  y0 := P.y0
  z0 := P.z0
  x1 j := P.x1 (if j=p.val.1 then 0 else 1)
  y1 j := P.y1 (if j=p.val.1 then 0 else 1)
  z1 j := P.z1 (if j=p.val.1 then 0 else 1)

def pair01 : Pair 2 := ⟨(0,1),by decide⟩

theorem repeat_core_read {b c r n} (P : Marks b c r 1 ℂ) :
    ((phys (repeatOne (n:=n) P)).submatrix (row (.inl ())) (col (.inl ()))) =
      ((phys P).submatrix (row (.inl ())) (col (.inl ()))) := by
  ext u v
  change TensorIndex 5 b c at u
  change ArmIndex 5 b c r at v
  change phys (repeatOne (n:=n) P) (row (.inl ()) u) (col (.inl ()) v) =
    phys P (row (.inl ()) u) (col (.inl ()) v)
  rcases u with ⟨a,i,j⟩
  rcases v with ⟨t,k|k|k⟩ <;> simp [phys,row,col,gx,gy,gz,repeatOne]
  all_goals split_ifs <;> simp_all

theorem repeat_local_read {b c r n} (P : Marks b c r 1 ℂ) (j : Fin n) :
    ((phys (repeatOne P)).submatrix (row (.inr (.inl j))) (col (.inr (.inl j)))) =
      ((phys P).submatrix (row (.inr (.inl 0))) (col (.inr (.inl 0)))) := by
  ext u v
  change LocRows b c at u
  change LocCols b c r at v
  change phys (repeatOne P) (row (.inr (.inl j)) u) (col (.inr (.inl j)) v) =
    phys P (row (.inr (.inl 0)) u) (col (.inr (.inl 0)) v)
  rcases u with ⟨a,⟨i,k⟩|⟨i,k⟩|⟨i,k⟩⟩
  all_goals rcases v with ⟨t|t,s|s|s⟩
  all_goals try rcases s with s|s
  all_goals simp [phys,row,col,blk,gx,gy,gz,repeatOne]

theorem extend_cross_read {b c r n} (P : Marks b c r 2 ℂ) (p : Pair n) :
    ((phys (extendPair P p)).submatrix (row (.inr (.inr p))) (col (.inr (.inr p)))) =
      ((phys P).submatrix (row (.inr (.inr pair01))) (col (.inr (.inr pair01)))) := by
  have hp : p.val.2 ≠ p.val.1 := Ne.symm p.property
  ext u v
  change CrossRows at u
  change CrossCols at v
  change phys (extendPair P p) (row (.inr (.inr p)) u) (col (.inr (.inr p)) v) =
    phys P (row (.inr (.inr pair01)) u) (col (.inr (.inr pair01)) v)
  rcases u with ⟨a,i,k⟩
  rcases v with ⟨t,s⟩|⟨t,s⟩ <;>
    simp [phys,row,col,gx,gy,gz,extendPair,pair01,hp]

/-- Fixed size seeds (one core, one projected local star, one pair)
suffice for every number of leaves. The same raw variables are chosen
by common_physical, not by freely combining unrelated evaluations. -/
theorem grid_of_star_seeds {b c r n : ℕ}
    (P : Marks b c r 1 ℂ)
    (hcore : Function.Surjective ((phys P).submatrix (row (.inl ())) (col (.inl ()))).mulVec)
    (hlocal : Function.Surjective ((phys P).submatrix (row (.inr (.inl 0))) (col (.inr (.inl 0)))).mulVec)
    (Q : Marks b c r 2 ℂ)
    (hcross : Function.Surjective ((phys Q).submatrix (row (.inr (.inr pair01))) (col (.inr (.inr pair01)))).mulVec) :
    GridSpan 5 (b+n*2) (c+n*2) (r+n*5) := by
  apply grid_of_common_star
  intro j
  rcases j with ⟨⟩|j|j
  · exact ⟨repeatOne P, (repeat_core_read (n:=n) P).symm ▸ hcore⟩
  · exact ⟨repeatOne P, (repeat_local_read P j).symm ▸ hlocal⟩
  · exact ⟨extendPair Q j, (extend_cross_read Q j).symm ▸ hcross⟩

#print axioms repeat_core_read
#print axioms repeat_local_read
#print axioms extend_cross_read
#print axioms grid_of_star_seeds
end RectangularH3.StarBlocks0338
