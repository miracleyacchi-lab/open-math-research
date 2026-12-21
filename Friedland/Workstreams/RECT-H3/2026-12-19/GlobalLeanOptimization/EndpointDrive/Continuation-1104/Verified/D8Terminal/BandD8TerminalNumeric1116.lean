import ModularLift

namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix
open scoped BigOperators Matrix
abbrev F := ZMod 1009
abbrev J := Fin 11
local instance : Fact (1 < 1009) := ⟨by decide⟩

private def rows : Array ℕ := #[48,0,1,2,3,4,5,6,7,8,9]
private def minorData : Array (Array ℕ) := #[#[392,876,105,303,212,849,944,529,849,730,682],#[727,994,332,976,895,255,387,48,665,618,371],#[700,476,470,600,111,92,331,203,164,721,393],#[652,47,577,366,651,733,331,42,857,669,188],#[991,171,138,335,580,349,760,214,981,756,655],#[661,67,637,470,754,39,833,709,349,135,92],#[976,64,165,859,472,498,151,519,321,497,769],#[748,999,715,767,899,1001,895,920,233,51,520],#[238,151,398,95,603,182,209,37,973,698,792],#[795,958,529,395,992,577,801,823,155,320,739],#[980,669,339,395,560,649,748,200,344,528,773]]
private def inverseData : Array (Array ℕ) := #[#[596,494,462,199,311,859,737,480,175,160,134],#[971,850,662,938,638,253,728,840,734,416,356],#[619,696,251,210,209,557,335,879,856,995,644],#[580,695,786,990,789,551,134,100,725,357,384],#[768,41,994,182,814,678,846,808,370,258,509],#[510,576,109,618,881,746,451,310,21,877,352],#[466,927,758,960,713,917,260,679,179,606,756],#[82,826,837,594,610,248,973,656,415,119,530],#[639,545,467,343,988,564,626,442,286,497,510],#[963,192,534,714,949,930,516,151,220,646,681],#[793,636,624,632,122,470,454,229,652,923,45]]
def readRow (i : J) : Fin 49 := ⟨rows[i.val]! % 49, Nat.mod_lt _ (by decide)⟩
private def raw (i j : J) : ℤ := ((minorData[i.val]!)[j.val]! : ℕ)
private def invNum (i j : J) : ℤ := ((inverseData[i.val]!)[j.val]! : ℕ)
def minor : Matrix J J F := fun i j => (raw i j : F)
private def leftInv : Matrix J J F := fun i j => (invNum i j : F)
private def entry (i j : J) : ℤ := ∑ k, invNum i k * raw k j

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private theorem entry_residue : ∀ i j : J, entry i j % 1009 = if i=j then (1:ℤ) else 0 := by
  decide +kernel

theorem left_inv : leftInv * minor = 1 := by
  apply Matrix.ext
  intro i j
  calc
    _ = (entry i j : F) := by simp [Matrix.mul_apply, entry, leftInv, minor]
    _ = (1 : Matrix J J F) i j := by
      rw [← ZMod.intCast_mod (entry i j) 1009]
      change (((entry i j) % 1009 : ℤ) : F) = _
      rw [entry_residue i j, Matrix.one_apply]
      by_cases hij : i=j <;> simp [hij]

theorem minor_kernel_zero (v : J → F) (h : minor.mulVec v = 0) : v = 0 := by
  calc
    v = (1 : Matrix J J F).mulVec v := (Matrix.one_mulVec v).symm
    _ = (leftInv * minor).mulVec v := by rw [left_inv]
    _ = leftInv.mulVec (minor.mulVec v) := (Matrix.mulVec_mulVec v leftInv minor).symm
    _ = 0 := by rw [h, Matrix.mulVec_zero]

#print axioms left_inv
#print axioms minor_kernel_zero
end RectangularH3.LowDeficit.BAND.D8Terminal
