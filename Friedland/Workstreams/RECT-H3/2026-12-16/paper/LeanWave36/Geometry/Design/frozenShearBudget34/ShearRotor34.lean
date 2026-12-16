import ShearBlock32
/-! A two-edge star rotates three independent third directions. The
outer vertices need no cross-term condition with one another. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ}

structure Stub (s d f : ℕ) where
  x : Row s d → ℂ
  y : Col s d f → ℂ
  tag : Owner s d

namespace Stub
def Given (v : Stub s d f) (S : Lab s d f) := ten v.x v.y (dir v.tag) ∈ S
def Paid (v : Stub s d f) (S : Lab s d f) := ∀ w, ten v.x v.y w ∈ S
def Link (v t : Stub s d f) (S : Lab s d f) :=
  (∀ w, ten v.x t.y w ∈ S) ∧ (∀ w, ten t.x v.y w ∈ S)

theorem star (v : Stub s d f) (t : Bool → Stub s d f)
    (hne : ∀ b, v.tag≠(t b).tag) (hpair : (t false).tag≠(t true).tag) :
    Pack 2 (fun S => v.Given S → (∀ b, (t b).Given S) →
      (∀ b, v.Link (t b) S) → v.Paid S ∧ ∀ b, (t b).Paid S) := by
  refine Pack.ofType Fintype.card_bool (fun b => v.x+(t b).x) (fun b => v.y+(t b).y) ?_
  intro S prod cv wt h
  have plus (b w) : ten v.x v.y w + ten (t b).x (t b).y w ∈ S := by
    have cross := S.add_mem ((h b).1 w) ((h b).2 w)
    apply (S.add_mem_iff_left cross).mp
    convert prod b w using 1
    funext q
    simp only [ten,Pi.add_apply]
    ring
  have turn (b) : ten v.x v.y (dir (t b).tag) ∈ S :=
    (S.add_mem_iff_left (wt b)).mp (plus b _)
  have paid : v.Paid S := by
    intro w
    obtain ⟨x,y,z,rfl⟩ := three_dirs (code_inj.ne (hne false)) (code_inj.ne (hne true))
      (code_inj.ne hpair) w
    convert S.add_mem (S.add_mem (S.smul_mem x cv) (S.smul_mem y (turn false)))
      (S.smul_mem z (turn true)) using 1
    funext i
    simp only [dir,ten,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  exact ⟨paid,fun b w => (S.add_mem_iff_right (paid w)).mp (plus b w)⟩

theorem single (v : Stub s d f) : Pack 1 (fun S => v.Paid S) :=
  Pack.one v.x v.y (fun _ h => h)

#print axioms star
end Stub
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
