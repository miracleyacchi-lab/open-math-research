import ShearPack32

/-! A zero-loss collision. In the distinguished double row p use
e_p and e_p+e_0 as the two first factors. At either of their own
columns the anchor direction together with the other owner's direction
recovers the anchor and double cells, with no genericity premise. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ}

abbrev Owner (s d : ℕ) := Fin s ⊕ Fin d × Bool
abbrev Row (s d : ℕ) := Fin s ⊕ Fin d
abbrev Col (s d f : ℕ) := Owner s d ⊕ Fin f
abbrev Lab (s d f : ℕ) := Space (Row s d) (Col s d f)

theorem card_owner : Fintype.card (Owner s d)=s+2*d := by
  simp only [Owner,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

def code (u : Owner s d) : Fin (s+2*d) :=
  Fin.cast (show s+Fintype.card (Fin d × Bool)=s+2*d by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];omega)
    (finSumFinEquiv (Sum.map id (Fintype.equivFin (Fin d × Bool)) u))

theorem code_inj : Function.Injective (code (s:=s) (d:=d)) := by
  intro u v e
  have h0 := finSumFinEquiv.injective (Fin.cast_injective _ e)
  exact (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin (Fin d × Bool))).injective h0

def dir (u : Owner s d) := moment (code u)
theorem dir_old (i : Fin s) : dir (d:=d) (.inl i)=moment i := by rfl

def x (a : Fin s) : Owner s d → Row s d → ℂ
  | .inl i => e (.inl i)
  | .inr (p,false) => e (.inr p)
  | .inr (p,true) => two (.inr p) (.inl a)
def y : Owner s d → Col s d f := Sum.inl

structure Owned (a : Fin s) (S : Lab s d f) : Prop where
  left : ∀ i j, ten (x a i) (e j) (dir i) ∈ S
  right : ∀ i j, cell i (y j) (dir j) ∈ S
  diag : ∀ i w, ten (x a i) (e (y i)) w ∈ S

variable {a : Fin s} {S : Lab s d f}
theorem Owned.oldRow (H : Owned a S) (i : Fin s) (j : Col s d f) :
    cell (.inl i) j (moment i) ∈ S := H.left (.inl i) j

theorem Owned.oldCol (H : Owned a S) (i : Row s d) (j : Fin s) :
    cell i (y (.inl j)) (moment j) ∈ S := H.right i (.inl j)

theorem Owned.first (H : Owned a S) (p : Fin d) (j : Col s d f) :
    cell (.inr p) j (dir (s:=s) (.inr (p,false))) ∈ S := H.left (.inr (p,false)) j

theorem Owned.second (H : Owned a S) (p : Fin d) (j : Col s d f) :
    cell (.inr p) j (dir (s:=s) (.inr (p,true))) + cell (.inl a) j (dir (s:=s) (.inr (p,true))) ∈ S := by
  convert H.left (.inr (p,true)) j using 1
  funext z
  simp only [x,cell,ten,two,Pi.add_apply]
  ring

theorem triple (S : Lab s d f) {i : Row s d} {j : Col s d f}
    {u v w : Owner s d} (uv : u≠v) (uw : u≠w) (vw : v≠w)
    (hu : cell i j (dir u) ∈ S) (hv : cell i j (dir v) ∈ S)
    (hw : cell i j (dir w) ∈ S) : ∀ z, cell i j z ∈ S :=
  three_cell S i j (code_inj.ne uv) (code_inj.ne uw) (code_inj.ne vw) hu hv hw

theorem Owned.own (H : Owned a S) (p : Fin d) (b : Bool) :
    (∀ w, cell (.inl a) (y (.inr (p,b))) w ∈ S) ∧
    (∀ w, cell (.inr p) (y (.inr (p,b))) w ∈ S) := by
  have ne : (Sum.inr (p,false) : Owner s d) ≠ .inr (p,true) := by simp
  have m (b : Bool) : (Sum.inl a : Owner s d)≠.inr (p,b) := by simp
  cases b with
  | false =>
    have diag : ∀ w, cell (.inr p) (y (.inr (p,false))) w ∈ S := H.diag (.inr (p,false))
    exact ⟨triple S (m false) (m true) ne (H.oldRow a _) (H.right _ _)
      ((S.add_mem_iff_right (diag _)).mp (H.second p _)),diag⟩
  | true =>
    have diag (w) : cell (.inr p) (y (.inr (p,true))) w +
        cell (.inl a) (y (.inr (p,true))) w ∈ S := by
      convert H.diag (.inr (p,true)) w using 1
      funext z
      simp only [x,cell,ten,two,Pi.add_apply]
      ring
    have h := triple S (m false) (m true) ne (i:=.inl a) (j:=y (.inr (p,true)))
      (H.oldRow a _) ((S.add_mem_iff_right (H.first p _)).mp (diag _)) (H.right _ _)
    exact ⟨h,fun w => (S.add_mem_iff_left (h w)).mp (diag w)⟩

theorem Owned.head (H : Owned a S) (p : Fin d) (j : Owner s d)
    (anchor : ∀ w, cell (.inl a) (y j) w ∈ S) : ∀ w, cell (.inr p) (y j) w ∈ S := by
  by_cases h : ∃ b, j=.inr (p,b)
  · obtain ⟨b,rfl⟩ := h
    exact (H.own p b).2
  have ne (b : Bool) : Sum.inr (p,b)≠j := fun e => h ⟨b,e.symm⟩
  exact triple S (by simp : (Sum.inr (p,false) : Owner s d) ≠ .inr (p,true))
    (ne false) (ne true) (H.first p _) ((S.add_mem_iff_left (anchor _)).mp (H.second p _))
    (H.right _ j)

#print axioms Owned.own
#print axioms Owned.head
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
