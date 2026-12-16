import ShearProfile34
import ShearDebt32

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f h : ℕ}

def rowStub (i : Fin s) (v : Bool ↪ Owner s d) : Stub s d f :=
  ⟨e (.inl i),two (y (v false)) (y (v true)),.inl i⟩

theorem row_split (i : Fin s) (v : Bool ↪ Owner s d) (w : Fin 3 → ℂ) :
    ten (rowStub (f:=f) i v).x (rowStub (f:=f) i v).y w =
      cell (.inl i) (y (v false)) w + cell (.inl i) (y (v true)) w := by
  funext z
  simp only [rowStub,two,cell,ten,Pi.add_apply]
  ring

theorem row_given {a : Fin s} {S : Lab s d f} (H : Owned a S)
    (i : Fin s) (v : Bool ↪ Owner s d) : (rowStub i v).Given S := by
  unfold Stub.Given
  rw [row_split]
  exact S.add_mem (H.oldRow _ _) (H.oldRow _ _)

theorem row_paid {a : Fin s} {S : Lab s d f} (H : Owned a S)
    (i : Fin s) (v : Bool ↪ Owner s d) (hne : ∀ b, Sum.inl i≠v b)
    (G : (rowStub i v).Paid S) : DebtPaid S i v := by
  unfold Stub.Paid at G
  simp only [row_split] at G
  have p := triple S (hne false) (hne true) (v.injective.ne Bool.false_ne_true)
    (H.oldRow _ _) (H.right _ _) ((S.add_mem_iff_left (H.right _ (v true))).mp (G _))
  rintro (_|_) w
  · exact p w
  · exact (S.add_mem_iff_right (p w)).mp (G w)

def rowProfile (r : Fin h ↪ Fin s) (v : Fin h → Bool ↪ Owner s d)
    (z : Bool → Fin s) (hz : ∀ k,∃ b, z b=r k) : Profile s d f h where
  shadow := z
  V := fun k => rowStub (r k) (v k)
  inj := fun _ _ e => r.injective (Sum.inl.inj e)
  ne := by
    intro k i h e
    obtain ⟨b,g⟩ := hz k
    exact h b ((Sum.inl.inj e).symm.trans g.symm)
  span := by
    intro S k j h
    obtain ⟨b,g⟩ := hz k
    exact g ▸ h b

theorem row_prepared {r : Fin h ↪ Fin s} {v : Fin h → Bool ↪ Owner s d}
    {z : Bool → Fin s} {hz : ∀ k,∃ b, z b=r k} {a : Fin s} {S : Lab s d f}
    (H : Owned a S) (hne : ∀ k b, Sum.inl (r k)≠v k b)
    (hc : ∀ i, (∀ b, i≠z b) → ∀ j w, cell (.inl i) (y j) w ∈ S)
    (finish : (∀ k, DebtPaid S (r k) (v k)) → FullHead a S) :
    (rowProfile r v z hz).Prepared a S := by
  intro _
  refine ⟨fun k => row_given H _ _,?_,fun G => finish (fun k => row_paid H _ _ (hne k) (G k))⟩
  intro k i ne w
  change ten (rowStub (f:=f) i (v k)).x (rowStub (f:=f) i (v k)).y w ∈ S
  rw [row_split]
  exact S.add_mem (hc i ne _ _) (hc i ne _ _)

theorem shadow_pair (r : Fin h ↪ Fin s) (ho : 1≤h) (hu : h≤2) :
    ∃ z : Bool → Fin s, ∀ k,∃ b, z b=r k := by
  refine ⟨fun b => if b then r ⟨h-1,by omega⟩ else r ⟨0,by omega⟩,?_⟩
  intro k
  by_cases e : k.val=0
  · exact ⟨false,congrArg r (Fin.ext (by change 0=k.val;omega))⟩
  exact ⟨true,congrArg r (Fin.ext (by change h-1=k.val;omega))⟩

#print axioms row_prepared
#print axioms shadow_pair
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
