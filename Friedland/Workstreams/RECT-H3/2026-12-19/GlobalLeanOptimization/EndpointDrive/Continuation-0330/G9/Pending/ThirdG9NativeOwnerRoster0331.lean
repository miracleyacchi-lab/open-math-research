import ThirdG9ActualG2PhysicalRows0245

namespace RectangularH3.ThirdG9
noncomputable section

/-! Source-only absent the pinned Lean toolchain. G9 Step B's three genuine
classes as one R-mark type. The donor-local order does not assume the finite
equivalence numbers the global labels in increasing order. -/

abbrev G9NativeMark0331 (u s v t : ℕ) := Fin u ⊕ (Fin s ⊕ (Fin v × Fin t))

def g9NativeMarkEquiv0331 (u s v t R : ℕ) (hR : R = u+s+v*t) :
    G9NativeMark0331 u s v t ≃ Fin R :=
  Fintype.equivFinOfCardEq (by
    subst R
    simp [G9NativeMark0331,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.add_assoc])

def g9NativeOwner0331 {u s v t c : ℕ} (hc : c = u+1+v) :
    G9NativeMark0331 u s v t → Fin c
  | .inl i => ⟨i,by have h := i.isLt; omega⟩
  | .inr (.inl _) => ⟨u,by omega⟩
  | .inr (.inr (g,_)) => ⟨u+1+g,by have h := g.isLt; omega⟩

def g9NativeOrder0331 {u s v t : ℕ} : G9NativeMark0331 u s v t → ℕ
  | .inl _ => 0
  | .inr (.inl j) => j
  | .inr (.inr (_,j)) => j

/-- Every case of equality of owners, literally on the new single
shared original label space. In particular no two different t blocks
are the same owner even if the order numbers agree. -/
theorem g9_native_owner_eq_iff0331 {u s v t c : ℕ} (hc : c = u+1+v)
    (p q : G9NativeMark0331 u s v t) :
    g9NativeOwner0331 hc p = g9NativeOwner0331 hc q ↔
      match p,q with
      | .inl i,.inl j => i=j
      | .inr (.inl _),.inr (.inl _) => True
      | .inr (.inr (g,_)),.inr (.inr (h,_)) => g=h
      | _,_ => False := by
  rcases p with i|i|⟨i,k⟩ <;> rcases q with j|j|⟨j,l⟩
  all_goals simp only [g9NativeOwner0331,Fin.mk.injEq]
  all_goals try exact ⟨Fin.ext,congrArg Fin.val⟩
  all_goals try (have hi := i.isLt; omega)
  all_goals try (have hj := j.isLt; omega)
  all_goals first | simp | omega

/-- The physical owner list and physical within-donor order on the *same*
Fin R original marks passed to the weighted literal matrix. -/
def g9NativePhysicalOwners0331 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) : Fin R → Fin c :=
  g9NativeOwner0331 hc ∘ (g9NativeMarkEquiv0331 u s v t R hR).symm

def g9NativePhysicalOrder0331 {u s v t R : ℕ}
    (hR : R=u+s+v*t) : Fin R → ℕ :=
  g9NativeOrder0331 ∘ (g9NativeMarkEquiv0331 u s v t R hR).symm

/-- The last weight-one star of a t donor is its pair of literal
last two marks, not independently chosen after seeing rank. -/
theorem g9_native_terminal_star0331 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v)
    (ht : 2≤t) (g : Fin v) :
    let e := g9NativeMarkEquiv0331 u s v t R hR
    let i := e (.inr (.inr (g,⟨t-2,by omega⟩)))
    let k := e (.inr (.inr (g,⟨t-1,by omega⟩)))
    g9NativePhysicalOwners0331 (u:=u) (s:=s) (v:=v) (t:=t) hR hc i = g9NativePhysicalOwners0331 (u:=u) (s:=s) (v:=v) (t:=t) hR hc k ∧
      g9NativePhysicalOrder0331 (u:=u) (s:=s) (v:=v) (t:=t) hR i < g9NativePhysicalOrder0331 (u:=u) (s:=s) (v:=v) (t:=t) hR k := by
  dsimp only
  simp only [g9NativePhysicalOwners0331,g9NativePhysicalOrder0331,
    Function.comp_apply,Equiv.symm_apply_apply,g9NativeOwner0331,g9NativeOrder0331]
  constructor
  · rfl
  · omega

#print axioms g9_native_owner_eq_iff0331
#print axioms g9_native_terminal_star0331
end
end RectangularH3.ThirdG9
