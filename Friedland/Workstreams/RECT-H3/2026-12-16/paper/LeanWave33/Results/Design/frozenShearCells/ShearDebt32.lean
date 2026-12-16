import ShearCross32

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ}

def DebtPaid (S : Lab s d f) (r : Fin s) (v : Bool → Owner s d) :=
  ∀ b w, cell (.inl r) (y (v b)) w ∈ S

/-- Settle three row-pair debts simultaneously. Three separate products
would lose one label; the two links below use previously known off-block
cells and leave no rounding. -/
theorem settle (a : Fin s) (r : Fin 3 ↪ Fin s) (v : Fin 3 → Bool ↪ Owner s d)
    (hne : ∀ i b, Sum.inl (r i)≠v i b) :
    Pack 2 (fun S : Lab s d f => Owned a S →
      (∀ i j, i≠j → DebtPaid S (r i) (v j)) → ∀ i, DebtPaid S (r i) (v i)) := by
  let X (b : Bool) : Row s d → ℂ := two (.inl (r (lo b))) (.inl (r (hi b)))
  let Y (i : Fin 3) : Col s d f → ℂ := two (y (v i false)) (y (v i true))
  refine Pack.ofType Fintype.card_bool X (fun b => Y (lo b)+Y (hi b)) ?_
  intro S prod H cross
  let T (i : Fin 3) (w : Fin 3 → ℂ) : Row s d × Col s d f × Fin 3 → ℂ :=
    cell (Sum.inl (r i) : Row s d) (y (v i false) : Col s d f) w + cell (Sum.inl (r i) : Row s d) (y (v i true) : Col s d f) w
  have lin (i : Fin 3) (x y z : ℂ) (a b c : Fin 3 → ℂ) :
      T i (x • a+y • b+z • c) = x • T i a+y • T i b+z • T i c := by
    funext k
    simp only [T,cell,ten,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have own (i) : T i (moment (r i)) ∈ S := S.add_mem (H.oldRow _ _) (H.oldRow _ _)
  have link (b w) : T (lo b) w+T (hi b) w ∈ S := by
    have n : lo b≠hi b := by cases b <;> decide
    have A := cross (lo b) (hi b) n
    have B := cross (hi b) (lo b) n.symm
    have ok := S.add_mem (S.add_mem (A false w) (A true w)) (S.add_mem (B false w) (B true w))
    apply (S.add_mem_iff_left ok).mp
    convert prod b w using 1
    funext q
    simp only [T,X,Y,cell,ten,two,Pi.add_apply]
    ring
  have step := propagate S r T lin own link
  intro i
  have p := triple S (hne i false) (hne i true) ((v i).injective.ne Bool.false_ne_true)
    (H.oldRow _ _) (H.right _ _) ((S.add_mem_iff_left (H.right _ (v i true))).mp (step i _))
  rintro (_|_) w
  · exact p w
  · exact (S.add_mem_iff_right (p w)).mp (step i w)

theorem except_pair {m : ℕ} (a i : Fin s) (hai : a≠i) (hs : s=2+m*3) (p : Fin d) :
    Pack (m*2) (fun S : Lab s d f => Owned a S → ∀ j, j≠i → ∀ b, Cross S j p b) := by
  classical
  let o (b : Bool) : Fin s := if b then i else a
  let W : Bool ↪ Fin s := ⟨o,by
    rintro (_|_) (_|_) <;> simp [o,hai,hai.symm]⟩
  let T := ((Set.range W)ᶜ : Set (Fin s))
  let : Fintype T := Fintype.ofFinite _
  have hc : Fintype.card (Fin m × Fin 3)=Fintype.card T := by
    unfold T
    rw [Fintype.card_compl_set,Fintype.card_range,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]
    omega
  let E := Fintype.equivOfCardEq hc
  let z (j : Fin m) : Fin 3 ↪ Fin s := ⟨fun k => (E (j,k)).val,
    fun _ _ e => congrArg Prod.snd (E.injective (Subtype.ext e))⟩
  have B := Pack.each (R:=fun j : Fin m => fun S : Lab s d f => Owned a S →
    ∀ k b, Cross S (z j k) p b) (fun j => rows_three a (z j) p)
  rw [Fintype.card_fin] at B
  apply B.map
  intro S H own j hi b
  by_cases h : j∈Set.range W
  · obtain ⟨k,rfl⟩ := h
    cases k with
    | false => exact (own.own p b).1
    | true => exact (hi rfl).elim
  obtain ⟨⟨k,l⟩,e⟩ := E.surjective ⟨j,h⟩
  have he : j=z k l := congrArg Subtype.val e.symm
  rw [he]
  exact H k own l b

#print axioms settle
#print axioms except_pair
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
