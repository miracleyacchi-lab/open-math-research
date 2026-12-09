import ResearchVerification.Friedland.GroupedCollisionGlue

/-! The fixed five-slice border gadget from the odd width-two border
proof (Friedland/Research/2026-12-07/assigned-square-parent-universal-border/PROOF.md,
section 2.3). Scale the five coupled-coordinate columns by t_i^3
to remove their rational denominators. An exact modular left inverse
certifies injectivity of this actual 16 by 15 system over C. -/

namespace ResearchVerification.Friedland.FiveSliceBorderGadget

def xs : Fin 4 → Fin 5 → ℤ :=
  ![![47,51,76,95,3], ![14,83,95,25,31], ![87,42,27,83,25], ![41,65,55,8,2]]
def ys : Fin 4 → Fin 2 → ℤ :=
  ![![87,76], ![84,54], ![82,33], ![45,79]]
def zs : Fin 4 → Fin 2 → ℤ :=
  ![![12,30], ![12,45], ![98,13], ![38,40]]

def slope (i : Fin 5) : ℤ := i.val+1

/-- First five columns are the coupled variables after scaling; the
next five and last five are the independent old covectors. -/
def gadget : Matrix (Fin 16) (Fin 15) ℤ := fun r c =>
  let j : Fin 4 := ⟨r.val/4,by omega⟩
  let i : Fin 5 := ⟨c.val%5,by omega⟩
  let t := slope i
  let x := xs j i
  let k := c.val/5
  match r.val%4 with
  | 0 => if k=0 then x*zs j 0*t^3 else if k=1 then x*zs j 1 else 0
  | 1 => if k=0 then x*zs j 0*t^4 else if k=1 then x*zs j 1*t else 0
  | 2 => if k=0 then x*ys j 0 else if k=2 then x*ys j 1 else 0
  | _ => if k=0 then x*ys j 0*t^2 else if k=2 then x*ys j 1*t^2 else 0

def leftInverseData : Array ℤ := #[
  0, 16, 100, 99, 100, 53, 9, 34, 38, 34, 58, 46, 57, 2, 64, 22,
  0, 19, 1, 37, 94, 20, 43, 81, 71, 53, 1, 85, 98, 75, 38, 53,
  0, 19, 50, 65, 89, 58, 67, 14, 90, 53, 1, 11, 60, 81, 91, 60,
  0, 15, 98, 54, 68, 80, 44, 25, 35, 95, 1, 74, 61, 5, 35, 7,
  0, 51, 92, 49, 38, 92, 67, 23, 29, 20, 57, 18, 44, 63, 13, 70,
  0, 39, 18, 70, 98, 54, 87, 57, 47, 14, 13, 16, 77, 76, 29, 80,
  0, 35, 54, 64, 27, 21, 43, 40, 92, 83, 50, 58, 95, 20, 36, 87,
  0, 65, 84, 4, 25, 50, 80, 99, 96, 25, 60, 35, 27, 10, 69, 10,
  0, 52, 45, 28, 100, 50, 69, 52, 47, 16, 81, 88, 9, 16, 12, 40,
  0, 72, 10, 79, 99, 62, 91, 54, 2, 96, 57, 44, 81, 25, 68, 77,
  0, 83, 17, 0, 76, 96, 65, 54, 54, 88, 60, 59, 58, 19, 56, 65,
  0, 65, 50, 86, 23, 21, 34, 60, 73, 75, 10, 38, 85, 11, 46, 57,
  0, 4, 50, 56, 69, 98, 76, 15, 14, 59, 85, 77, 81, 79, 98, 47,
  0, 99, 56, 8, 77, 53, 32, 10, 44, 21, 35, 78, 9, 59, 35, 67,
  0, 7, 25, 31, 0, 59, 71, 13, 44, 78, 84, 55, 27, 66, 40, 69
]

def leftInverse : Matrix (Fin 15) (Fin 16) ℤ :=
  fun i j => leftInverseData[i.val*16+j.val]?.getD 0

theorem exact_left_inverse_mod :
    leftInverse.map (Int.castRingHom (ZMod 101)) *
      gadget.map (Int.castRingHom (ZMod 101)) = 1 := by
  have h : ∀ i j : Fin 15,
      (leftInverse.map (Int.castRingHom (ZMod 101)) *
        gadget.map (Int.castRingHom (ZMod 101))) i j =
        (1 : Matrix (Fin 15) (Fin 15) (ZMod 101)) i j := by
    decide +kernel
  exact Matrix.ext h

theorem transpose_surjective :
    Function.Surjective (gadget.map (Int.castRingHom ℂ)).transpose.mulVec := by
  letI : Fact (Nat.Prime 101) := ⟨by decide⟩
  have h : gadget.transpose.map (Int.castRingHom (ZMod 101)) *
      leftInverse.transpose.map (Int.castRingHom (ZMod 101)) = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, Matrix.map_transpose] using
      congrArg Matrix.transpose exact_left_inverse_mod
  exact GroupedCollisionGlue.modular_right_inverse_lift 101 gadget.transpose leftInverse.transpose h

theorem injective : Function.Injective (gadget.map (Int.castRingHom ℂ)).mulVec := by
  let M := gadget.map (Int.castRingHom ℂ)
  obtain ⟨A,hA⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp transpose_surjective
  have hL : A.transpose*M=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] using
      congrArg Matrix.transpose hA
  intro f g h
  change M.mulVec f=M.mulVec g at h
  have H := congrArg A.transpose.mulVec h
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hL] at H
  simpa using H

#print axioms exact_left_inverse_mod
#print axioms injective

end ResearchVerification.Friedland.FiveSliceBorderGadget
