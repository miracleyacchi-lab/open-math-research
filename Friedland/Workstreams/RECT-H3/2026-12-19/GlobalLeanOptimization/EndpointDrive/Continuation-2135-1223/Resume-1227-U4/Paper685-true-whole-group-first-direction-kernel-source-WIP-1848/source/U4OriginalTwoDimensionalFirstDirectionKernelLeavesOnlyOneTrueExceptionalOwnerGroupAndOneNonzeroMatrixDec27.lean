import U4V24OriginalTwoDimensionalInternalBlockHasExactlyTheNativeGroupCellParameterUpperBoundDec27R2
namespace RectangularH3.PaperPencil.V24TwoInternalDec27
open scoped BigOperators Classical
noncomputable section

/-- Literal first-axis kernel case of V24 §6.126: one nonzero matrix Q
and one coefficient pair, with at most one whole owner group excluded.
The matrix is one actual slice of the SAME form, not supplied
independently at a different configuration. -/
theorem original_two_dimensional_nonzero_owner_form_with_a_first_direction_kernel_has_one_matrix_and_at_most_one_exception_group_dec27
    {E:Type}[Field E][CharZero E]{g:ℕ}{sz:Fin g→ℕ}{m n:ℕ}
    (F:Tensor E g sz m n)(ok:OwnerConditions F)(nz:F≠0)
    (s t:E)(ne:s≠0∨t≠0)
    (kernel:∀ i j,s*F 0 i j+t*F 1 i j=0):
    ∃(x y:E)(Q:AAxis g sz m→AAxis g sz n→E),
      (x≠0∨y≠0) ∧ Q≠0 ∧
      (∀ i j,F 0 i j=x*Q i j ∧ F 1 i j=y*Q i j) ∧
      (∀ p : Marks g sz,x+(p.1.val:E)*y≠0→∀ j,Q (.inl p) j=0) ∧
      (∀ p : Marks g sz,x+(p.1.val:E)*y≠0→∀ i,Q i (.inl p)=0) ∧
      (∀ i j:Fin g,x+(i.val:E)*y=0→x+(j.val:E)*y=0→i=j) := by
  classical
  have factor:∃(x y:E)(Q:AAxis g sz m→AAxis g sz n→E),
      (x≠0∨y≠0) ∧ (∀ i j,F 0 i j=x*Q i j ∧ F 1 i j=y*Q i j):=by
    by_cases hs:s=0
    · have ht:t≠0:=ne.resolve_left (fun hn=>hn hs)
      refine ⟨1,0,F 0,Or.inl one_ne_zero,?_⟩
      intro i j
      have k:=kernel i j
      rw [hs,zero_mul,zero_add] at k
      simp [(mul_eq_zero.mp k).resolve_left ht]
    · refine ⟨-t/s,1,F 1,Or.inr one_ne_zero,?_⟩
      intro i j
      have k:=kernel i j
      have f0:F 0 i j=(-t*F 1 i j)/s:=(eq_div_iff hs).mpr
        (by rw [mul_comm];have h:=eq_neg_of_add_eq_zero_left k;simpa only [neg_mul] using h)
      exact ⟨by simpa only [div_mul_eq_mul_div] using f0,by simp⟩
  obtain ⟨x,y,Q,xy,f⟩:=factor
  have qnz:Q≠0:=by
    intro h
    apply nz
    funext i j k
    have c:i=0∨i=1:=by omega
    rcases c with rfl|rfl
    · rw [(f j k).1,h];simp
    · rw [(f j k).2,h];simp
  refine ⟨x,y,Q,xy,qnz,f,?_,?_,?_⟩
  · intro p good j
    have h:=ok.2.1 p j
    rw [(f (.inl p) j).1,(f (.inl p) j).2] at h
    have eq:(x+(p.1.val:E)*y)*Q (.inl p) j=0:=by
      rw [add_mul,mul_assoc];exact h
    exact (mul_eq_zero.mp eq).resolve_left good
  · intro p good i
    have h:=ok.2.2 p i
    rw [(f i (.inl p)).1,(f i (.inl p)).2] at h
    have eq:(x+(p.1.val:E)*y)*Q i (.inl p)=0:=by
      rw [add_mul,mul_assoc];exact h
    exact (mul_eq_zero.mp eq).resolve_left good
  · intro i j ei ej
    by_cases hy:y=0
    · rw [hy,mul_zero,add_zero] at ei
      exact False.elim (xy.resolve_right (fun hn=>hn hy) ei)
    · have dif:((i.val:E)-(j.val:E))*y=0:=by
        calc _=(x+(i.val:E)*y)-(x+(j.val:E)*y):=by ring
             _=0:=by rw [ei,ej,sub_zero]
      exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp dif).resolve_right hy)))

/-- All still allowed scalar matrix row labels after excluding the
genuine owner groups with a nonzero direction coefficient. -/
def Allowed {g:ℕ}{sz:Fin g→ℕ}{m:ℕ}
    (exception:Fin g→Prop)(i:AAxis g sz m):Prop :=
 match i with | .inl p=>exception p.1 | .inr _=>True

theorem actual_allowed_group_axis_count_at_most_one_group_and_unowned_dec27
    {g m G:ℕ}(sz:Fin g→ℕ)(exception:Fin g→Prop)
    (unique:∀ i j,exception i→exception j→i=j)(size:∀ i,sz i≤G):
    Fintype.card {i:AAxis g sz m // Allowed exception i}≤m+G := by
  classical
  let Z:=(Σ q:{q:Fin g // exception q},Fin (sz q.1))
  let e : {i:AAxis g sz m // Allowed exception i} ≃ Z ⊕ Fin m :=
    {toFun:=fun t=>match t with
      | ⟨.inl ⟨q,i⟩,h⟩=>.inl ⟨⟨q,h⟩,i⟩
      | ⟨.inr i,_⟩=>.inr i,
     invFun:=fun t=>match t with
      | .inl ⟨⟨q,h⟩,i⟩=>⟨.inl ⟨q,i⟩,h⟩
      | .inr i=>⟨.inr i,trivial⟩,
     left_inv:=by rintro ⟨i,h⟩;rcases i with ⟨q,i⟩|i <;> rfl,
     right_inv:=by rintro ⟨⟨q,h⟩,i⟩|i <;> rfl}
  have cc:(Fintype.card {q:Fin g // exception q})≤1:=
    Fintype.card_le_one_iff.mpr (fun q t=>Subtype.ext (unique q.1 t.1 q.2 t.2))
  have cZ:Fintype.card Z≤G:=by
    dsimp only [Z]
    simp only [Fintype.card_sigma,Fintype.card_fin]
    calc ∑ q:{q:Fin g // exception q},sz q.1
       ≤ ∑ _q:{q:Fin g // exception q},G := Finset.sum_le_sum (fun q _=>size q.1)
     _=(Fintype.card {q:Fin g // exception q})*G:=by simp
     _≤G:=by simpa only [one_mul] using Nat.mul_le_mul_right G cc
  rw [Fintype.card_congr e,Fintype.card_sum,Fintype.card_fin]
  omega

#print axioms original_two_dimensional_nonzero_owner_form_with_a_first_direction_kernel_has_one_matrix_and_at_most_one_exception_group_dec27
#print axioms actual_allowed_group_axis_count_at_most_one_group_and_unowned_dec27
end
end RectangularH3.PaperPencil.V24TwoInternalDec27
