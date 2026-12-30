import FAV24PacketOrders2039

open scoped BigOperators
namespace RectangularH3.FA2039S

/-- Every real element, together with its certified owner, belongs to
exactly one owner fiber. This counts the actual row tokens rather than
independent projections of a transfer. -/
def ownerFiberEquiv2039 {I : Type*} {n : ℕ} (f : I → Fin n) :
    (Σi:Fin n,{x:I//f x=i})≃I where
  toFun z := z.2.val
  invFun x := ⟨f x,⟨x,rfl⟩⟩
  left_inv := by
    rintro ⟨i,⟨x,h⟩⟩
    subst i
    rfl
  right_inv := fun _=>rfl

theorem ownerFiberCard2039 {I : Type*} [Fintype I] {n : ℕ} (f : I → Fin n) :
    (∑i:Fin n,Fintype.card {x:I//f x=i})=Fintype.card I := by
  rw [←Fintype.card_sigma]
  exact Fintype.card_congr (ownerFiberEquiv2039 f)

/-- The actual tokens at a seat form a dependent disjoint union of the
genuine placed mark fibers. -/
def tokenSeatEquiv2039 {I : Type*} {e : ℕ} (seat : I → Fin e) (w : I → ℕ) (s : Fin e) :
    {z:Σi:I,Fin (w i)//seat z.1=s}≃(Σi:{x:I//seat x=s},Fin (w i.val)) where
  toFun z := ⟨⟨z.val.1,z.2⟩,z.val.2⟩
  invFun z := ⟨⟨z.1.val,z.2⟩,z.1.2⟩
  left_inv := by rintro ⟨⟨i,j⟩,h⟩;rfl
  right_inv := by rintro ⟨⟨i,h⟩,j⟩;rfl

theorem tokenSeatCard2039 {I : Type*} [Fintype I] {e : ℕ}
    (seat : I → Fin e) (w : I → ℕ) (s : Fin e) :
    Fintype.card {z:Σi:I,Fin (w i)//seat z.1=s} =
      ∑i:{x:I//seat x=s},w i.val := by
  rw [Fintype.card_congr (tokenSeatEquiv2039 seat w s),Fintype.card_sigma]
  simp

/-- True ordered cumulative row counts need no further witness. -/
def seatPrefix2039 {t e : ℕ} (n : Fin t → Fin e → ℕ) (j : Fin (t+1)) (s : Fin e) : ℕ :=
  ∑i:Fin t,if i.val<j.val then n i s else 0

theorem seatPrefix_zero2039 {t e : ℕ} (n : Fin t → Fin e → ℕ) (s : Fin e) :
    seatPrefix2039 n 0 s=0 := by simp [seatPrefix2039]

theorem seatPrefix_last2039 {t e : ℕ} (n : Fin t → Fin e → ℕ) (s : Fin e) :
    seatPrefix2039 n (Fin.last t) s=∑i,n i s := by
  unfold seatPrefix2039
  apply Finset.sum_congr rfl
  intro i _
  exact if_pos i.isLt

theorem seatPrefix_next2039 {t e : ℕ} (n : Fin t → Fin e → ℕ) (j : Fin t) (s : Fin e) :
    seatPrefix2039 n j.castSucc s+n j s=seatPrefix2039 n j.succ s := by
  classical
  unfold seatPrefix2039
  have h : (fun i:Fin t=>if i.val<j.succ.val then n i s else 0)=
      fun i => (if i.val<j.castSucc.val then n i s else 0)+(if i=j then n i s else 0) := by
    funext i
    change (if i.val<j.val+1 then n i s else 0)=
      (if i.val<j.val then n i s else 0)+(if i=j then n i s else 0)
    by_cases hi:i=j
    · subst i
      rw [if_pos (Nat.lt_succ_self _),if_neg (Nat.lt_irrefl _),if_pos rfl,zero_add]
    · have hv : i.val≠j.val := fun eq=>hi (Fin.ext eq)
      by_cases hlt:i.val<j.val
      · have h1 : i.val<j.val+1 := by omega
        rw [if_pos h1,if_pos hlt,if_neg hi,add_zero]
      · have h1 : ¬i.val<j.val+1 := by omega
        rw [if_neg h1,if_neg hlt,if_neg hi,zero_add]
  rw [h,Finset.sum_add_distrib]
  simp

theorem seatPrefix_cap2039 {t e K : ℕ} (n : Fin t → Fin e → ℕ)
    (mass : ∀s,∑i,n i s=K) (j : Fin (t+1)) (s : Fin e) :
    seatPrefix2039 n j s≤K := by
  rw [←mass s]
  unfold seatPrefix2039
  apply Finset.sum_le_sum
  intro i _
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

#print axioms ownerFiberCard2039
#print axioms tokenSeatCard2039
#print axioms seatPrefix_zero2039
#print axioms seatPrefix_last2039
#print axioms seatPrefix_next2039
#print axioms seatPrefix_cap2039
end RectangularH3.FA2039S
