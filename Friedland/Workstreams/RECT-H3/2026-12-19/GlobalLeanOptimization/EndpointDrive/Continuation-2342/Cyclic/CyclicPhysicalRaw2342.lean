import CyclicHeadAssembly2320
import CyclicNativeCofactors2320
import CyclicCompensatedRaw2320

namespace RectangularH3.G29OneTarget
open MvPolynomial

abbrev NativePoint2342 := Σ i : Fin 25, Fin (M i.val)
abbrev RawCyclic2342 := RawYZ2320 ⊕ Fin 3
local instance : Nonempty NativePoint2342 := ⟨⟨0, ⟨0, by decide⟩⟩⟩

def nativePointLabel2342 (p : NativePoint2342) : Fin 608 := nativeLabel p.1 p.2

theorem native_point_label_injective2342 : Function.Injective nativePointLabel2342 := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have hval : (nativeLabel i u).val = (nativeLabel j v).val := congrArg Fin.val h
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact (ne_of_lt (native_labels_disjoint i j hlt u v) hval).elim
  · have hij : i = j := Fin.ext heq
    subst j
    exact congrArg (Sigma.mk i) (native_label_injective i h)
  · exact (ne_of_lt (native_labels_disjoint j i hgt v u) hval.symm).elim

noncomputable def nativePointRead2342 : Fin 608 → NativePoint2342 :=
  Function.invFun nativePointLabel2342

theorem native_point_read2342 (i : Fin 25) (j : Fin (M i.val)) :
    nativePointRead2342 (nativeLabel i j) = ⟨i,j⟩ :=
  Function.leftInverse_invFun native_point_label_injective2342 ⟨i,j⟩

def theta2342 : RawCyclic2342 := .inr 0
def eps2342 : RawCyclic2342 := .inr 1
def eta2342 : RawCyclic2342 := .inr 2

def yi2342 (p : Fin 608) (i : Fin 47) : RawCyclic2342 := .inl (rawYIndex2320 p i)
def zi2342 (p : Fin 608) (i : Fin 75) : RawCyclic2342 := .inl (rawZIndex2320 p i)
def physicalSeed2342 (t : RawYZ2320 → ℂ) : RawCyclic2342 → ℂ := Sum.elim t (fun _ => 0)

variable {G : Type*}
variable (A : ∀ i : Fin 25, Fin (M i.val) → G)
variable (center : Fin 25 → G → ℂ) (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ)
variable (V : Fin 25 → G → Fin 25 → ℂ)

noncomputable def cyclicTilt2342 (i : Fin 25) (j : Fin (M i.val)) (h : Fin 25) :
    MvPolynomial RawCyclic2342 ℂ :=
  (C (center i (A i j)) + MvPolynomial.X eta2342 * C (speed i j)) * C (rowDirection2320 (ownerNext2320 i) h)
    + MvPolynomial.X theta2342 * ((MvPolynomial.X eta2342 * C (speed i j)) * C (V i (A i j) h))

noncomputable def cyclicRawX2342 (p : Fin 608) (h : Fin 25) :
    MvPolynomial RawCyclic2342 ℂ :=
  let j := nativePointRead2342 p
  C (rowDirection2320 j.1 h) + (MvPolynomial.X theta2342 * MvPolynomial.X eps2342) *
    cyclicTilt2342 A center speed V j.1 j.2 h

noncomputable def cyclicX2342 (t : RawCyclic2342 → ℂ) (p : Fin 608) (h : Fin 25) : ℂ :=
  eval t (cyclicRawX2342 A center speed V p h)

theorem cyclic_x_native2342 (t : RawCyclic2342 → ℂ) (i : Fin 25)
    (j : Fin (M i.val)) (h : Fin 25) :
    cyclicX2342 A center speed V t (nativeLabel i j) h =
      rowDirection2320 i h + (t theta2342 * t eps2342) *
        eval t (cyclicTilt2342 A center speed V i j h) := by
  have he := congrArg (fun n : NativePoint2342 => cyclicTilt2342 A center speed V n.1 n.2 h)
    (native_point_read2342 i j)
  simp only [cyclicX2342, cyclicRawX2342, native_point_read2342, map_add, map_mul, eval_C, eval_X]
  rw [show cyclicTilt2342 A center speed V (nativePointRead2342 (nativeLabel i j)).1
    (nativePointRead2342 (nativeLabel i j)).2 h = _ from he]

theorem cyclic_x_seed2342 (t : RawYZ2320 → ℂ) (i : Fin 25) (j : Fin (M i.val)) :
    cyclicX2342 A center speed V (physicalSeed2342 t) (nativeLabel i j) = rowDirection2320 i := by
  funext h
  rw [cyclic_x_native2342]
  simp [physicalSeed2342, theta2342, eps2342]

theorem cyclic_tilt_eval2342 (t : RawCyclic2342 → ℂ) (i : Fin 25)
    (j : Fin (M i.val)) (h : Fin 25) :
    eval t (cyclicTilt2342 A center speed V i j h) =
      slope2258 (A i) (center i) (speed i) (t eta2342) j * rowDirection2320 (ownerNext2320 i) h
        + t theta2342 * ((t eta2342 * speed i j) * V i (A i j) h) := by
  simp only [cyclicTilt2342, slope2258, map_add, map_mul, eval_C, eval_X]

#print axioms native_point_read2342
#print axioms cyclic_x_native2342
#print axioms cyclic_x_seed2342
#print axioms cyclic_tilt_eval2342
end RectangularH3.G29OneTarget
