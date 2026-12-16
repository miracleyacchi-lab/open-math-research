import ShearProfile34
import ShearCross32

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f h : ℕ}

def colStub (z : Bool ↪ Fin s) (v : Fin d × Bool) : Stub s d f :=
  ⟨two (.inl (z false)) (.inl (z true)),e (y (.inr v)),.inr v⟩

theorem col_split (z : Bool ↪ Fin s) (v : Fin d × Bool) (w : Fin 3 → ℂ) :
    ten (colStub (f:=f) z v).x (colStub (f:=f) z v).y w =
      cell (.inl (z false)) (y (.inr v)) w + cell (.inl (z true)) (y (.inr v)) w := by
  funext i
  simp only [colStub,two,cell,ten,Pi.add_apply]
  ring

theorem col_given {a : Fin s} {S : Lab s d f} (H : Owned a S)
    (z : Bool ↪ Fin s) (v : Fin d × Bool) : (colStub z v).Given S := by
  unfold Stub.Given
  rw [col_split]
  exact S.add_mem (H.right _ _) (H.right _ _)

theorem col_paid {a : Fin s} {S : Lab s d f} (H : Owned a S)
    (z : Bool ↪ Fin s) (v : Fin d × Bool) (G : (colStub z v).Paid S) :
    ∀ b, Cross S (z b) v.1 v.2 := by
  unfold Stub.Paid at G
  simp only [col_split] at G
  have ne : (Sum.inl (z false) : Owner s d)≠.inl (z true) :=
    fun e => z.injective.ne Bool.false_ne_true (Sum.inl.inj e)
  have T := triple S ne (show (Sum.inl (z false) : Owner s d)≠.inr v by simp)
    (by simp) (H.oldRow _ _) ((S.add_mem_iff_left (H.oldRow (z true) _)).mp (G _)) (H.right _ _)
  rintro (_|_) w
  · exact T w
  · exact (S.add_mem_iff_right (T w)).mp (G w)

def colProfile (z : Bool ↪ Fin s) (v : Fin h ↪ Fin d × Bool) : Profile s d f h where
  shadow := z
  V := fun k => colStub z (v k)
  inj := fun _ _ e => v.injective (Sum.inr.inj e)
  ne := fun _ _ _ e => by cases e
  span := by
    intro S k j h w
    convert S.add_mem (h false w) (h true w) using 1
    funext i
    simp only [colStub,two,cell,ten,Pi.add_apply]
    ring

theorem col_prepared {z : Bool ↪ Fin s} {v : Fin h ↪ Fin d × Bool}
    {a : Fin s} {S : Lab s d f} (H : Owned a S)
    (hc : ∀ i, (∀ b, i≠z b) → ∀ p b, Cross S i p b)
    (finish : (∀ k b, Cross S (z b) (v k).1 (v k).2) → FullHead a S) :
    (colProfile z v).Prepared a S :=
  fun _ => ⟨fun k => col_given H z (v k),fun _ i ne => hc i ne _ _,
    fun G => finish (fun k => col_paid H z _ (G k))⟩

#print axioms col_prepared
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
