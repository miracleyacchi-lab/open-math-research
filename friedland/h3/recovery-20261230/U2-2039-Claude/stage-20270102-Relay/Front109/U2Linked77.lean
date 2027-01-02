import U2Address77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 38000
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] {m d r : ℕ}

open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared
variable {a b c n z t : ℕ} {T : Table}

def Linked (E : Plan (Fin n) b c T a z) :=
  ∃ (h : ∀ i : Fin a, (site T z i.val).Ok) (x : Coord → ℂ)
    (Y : Matrix (Fin n) (Fin b) ℂ) (Z : Matrix (Fin n) (Fin c) ℂ),
    Regular Y ∧ Regular Z ∧
    (∃ u : Idx T a ↪ Fin n, SlotsOf T a n u ∧ ∀i, Here T z (blocks u Y) i) ∧
    ∀ i : Fin a, (E i).Projected (h i) ((own T a z i.val).ev x) Y Z

theorem linked (lo : 5≤a) (hi : a≤8) (rt : Rate T a b z)
    (e : ∀i : Fin a, T.M i.val=M a n i.val) (test : LocalGate.High86 T a z) (E : Plan (Fin n) b c T a z) :
    Linked E := by
  obtain ⟨u,hu⟩ := label (by omega : 0<a) e
  have flags := common_open lo hi rt u c
  obtain ⟨h,op⟩ := test
  obtain ⟨x,hx⟩ := op.get
  have all := Often.all (fun i : Fin a => (E i).realize (h i) ((own T a z i.val).ev x)
    (atU (spareY T a z i.val) x) (hx i))
  have goodY := minor (Pair.rawY (Fin n) b c) (by
    intro Y
    refine ⟨Sum.elim (fun j=>Y j.1 j.2) (fun _=>0),?_⟩
    ext;simp [Interpolate.val,Pair.rawY])
  have goodZ := minor (Pair.rawZ (Fin n) b c) (by
    intro Z
    refine ⟨Sum.elim (fun _=>0) (fun j=>Z j.1 j.2),?_⟩
    ext;simp [Interpolate.val,Pair.rawZ])
  obtain ⟨w,wy,wz,joint,hw⟩ := (goodY.both (goodZ.both (flags.both all))).get
  exact ⟨h,x,Interpolate.val w (Pair.rawY (Fin n) b c),Interpolate.val w (Pair.rawZ (Fin n) b c),
    wy,wz,⟨u,hu,joint⟩,fun i => (E i).projected _ _ _ _ (hw i)⟩


def Joint (a b t : ℕ) : Prop :=
  let T := instanceTable a b t
  let c := a+b-2+t
  let n := expected a b c
  ∃ z, z≤120 ∧ z%15=0 ∧ ChecksRep T a z ∧ LocalGate.High86 T a z ∧
    ∃ E : Plan (Fin n) b c T a z,
      (∀ i : Fin a, Prescribed (T:=T) (a:=a) (z:=z) (i:=i.val) (E i)) ∧ Linked E

theorem joint_of_ordinary (lo : 5≤a) (hi : a≤8) (ord : Ordinary86 a b t) :
    Joint a b t := by
  obtain ⟨z,sz,md,ck,gate,E,pri,_⟩ := ord
  refine ⟨z,sz,md,ck,gate,E,pri,linked lo hi (rate lo ck) ?_ gate E⟩
  intro i
  rw [←LowLayout.expect lo]
  rfl

theorem joint (co : Core a b t) (edge : ¬ Edge a b t) (frac : 43*b<100*t) : Joint a b t :=
  joint_of_ordinary co.1 co.2.1 (ordinary86 co edge frac)

theorem joint8 : Joint 8 20000 13337 :=
  joint_of_ordinary (by decide) (by decide) high_example.2

#print axioms joint
#print axioms joint8
end
end RectangularH3.U2Jan.High77
