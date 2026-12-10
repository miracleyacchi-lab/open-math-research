import ResearchVerification.Friedland.SquareH2.NumpyPCG64
import ResearchVerification.Friedland.SquareH2.TransposeMinor1009
import ResearchVerification.Friedland.SquareH2.EvenLiteralCertificate

/-! The original unrestricted GF(1009) certificate for 14 x 14 x 14.
This does not use the failed grouped normalized block. The selected
minor is a submatrix of the literal full three-arm tangent matrix. -/

namespace ResearchVerification.Friedland.SquareH2.FullSeededSquare

open Matrix GroupedCollisionGlue EvenLiteralCertificate
open scoped Nat

structure FullData where
  xx : Array ℤ
  yy : Array ℤ
  zz : Array ℤ

def factors (a m r : ℕ) : FullData :=
  let g := NumpyPCG64.init (2026120921+m+(a-4)*100003)
  let (x,g) := NumpyPCG64.draw g (r*a)
  let (y,g) := NumpyPCG64.draw g (r*m)
  let (z,_) := NumpyPCG64.draw g (r*m)
  ⟨x.map (fun n => (n:ℤ)),y.map (fun n => (n:ℤ)),z.map (fun n => (n:ℤ))⟩

abbrev Row (a m : ℕ) := Fin a × Fin m × Fin m
abbrev Col (a m r : ℕ) := Fin r × (Fin a ⊕ (Fin m ⊕ Fin m))

def rowCode (a m : ℕ) : Row a m ≃ Fin (a*(m*m)) :=
  ((Equiv.refl (Fin a)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def colCode (a m r : ℕ) : Col a m r ≃ Fin (r*(a+(m+m))) :=
  ((Equiv.refl (Fin r)).prodCongr
    (((Equiv.refl (Fin a)).sumCongr finSumFinEquiv).trans finSumFinEquiv)).trans finProdFinEquiv

def entry {a m r : ℕ} (d : FullData) (q : Row a m) (c : Col a m r) : ℤ :=
  let x := valueAt d.xx a c.1.val q.1.val
  let y := valueAt d.yy m c.1.val q.2.1.val
  let z := valueAt d.zz m c.1.val q.2.2.val
  match c.2 with
  | .inl i => if i=q.1 then y*z else 0
  | .inr (.inl j) => if j=q.2.1 then x*z else 0
  | .inr (.inr k) => if k=q.2.2 then x*y else 0

def fromCode (a m r : ℕ) (ha : 0<a) (hr : 0<r) (j : ℕ) : Col a m r :=
  (colCode a m r).symm ⟨j%(r*(a+(m+m))),Nat.mod_lt _ (by positivity)⟩

def equationCodes (a m r : ℕ) : Array ℕ := Id.run do
  let c := a+2*m
  let mut eqs : Array ℕ := #[]
  for t in [:r] do
    for i in [:a] do
      eqs := eqs.push (t*c+i)
  for t in [:r] do
    for j in [:m] do
      eqs := (eqs.push (t*c+a+j)).push (t*c+a+m+j)
  return eqs

def selected (a m r : ℕ) (ha : 0<a) (hm : 0<m) (hr : 0<r)
    (d : FullData) : Array ℕ :=
  let eqs := equationCodes a m r
  let n := a*(m*m)
  let M := eqs.map (fun c => (Array.range n).map (fun i =>
    entry d ((rowCode a m).symm ⟨i%n,Nat.mod_lt _ (by positivity)⟩)
      (fromCode a m r ha hr c)))
  TransposeMinor1009.select M eqs n

def column (a m r : ℕ) (ha : 0<a) (hr : 0<r)
    (cols : Array ℕ) (j : Fin (a*(m*m))) : Col a m r :=
  fromCode a m r ha hr (cols[j.val]?.getD 0)

def minor (a m r : ℕ) (ha : 0<a) (hr : 0<r) (d : FullData)
    (cols : Array ℕ) : Matrix (Fin (a*(m*m))) (Fin (a*(m*m))) ℤ :=
  fun i j => entry d ((rowCode a m).symm i) (column a m r ha hr cols j)

def verified (a m r : ℕ) (ha : 0<a) (hm : 0<m) (hr : 0<r) : Bool :=
  let d := factors a m r
  let cols := selected a m r ha hm hr d
  TransposeMinor1009.check (minor a m r ha hr d cols)

theorem entry_eq {a m r : ℕ} (d : FullData) (q : Row a m) (c : Col a m r) :
    (entry d q c:ℂ)=
      tangent (fun (t : Fin r) (i : Fin a) => (valueAt d.xx a t.val i.val:ℂ))
        (fun (t : Fin r) (j : Fin m) => (valueAt d.yy m t.val j.val:ℂ))
        (fun (t : Fin r) (k : Fin m) => (valueAt d.zz m t.val k.val:ℂ)) q c := by
  classical
  rcases c with ⟨t,i|j|k⟩
  · by_cases h : i=q.1 <;> simp [entry,tangent,h,Int.cast_mul]
  · by_cases h : j=q.2.1 <;> simp [entry,tangent,h,Int.cast_mul]
  · by_cases h : k=q.2.2 <;> simp [entry,tangent,h,Int.cast_mul]

theorem bounded (a m r : ℕ) (ha : 0<a) (hm : 0<m) (hr : 0<r)
    (he : r=SquareWidthAnchors.expected a m)
    (h : verified a m r ha hm hr=true) :
    SquareWidthAnchors.BoundedSquare a m := by
  classical
  let d := factors a m r
  let cols := selected a m r ha hm hr d
  let X (t : Fin r) (i : Fin a) : ℂ := valueAt d.xx a t.val i.val
  let Y (t : Fin r) (j : Fin m) : ℂ := valueAt d.yy m t.val j.val
  let Z (t : Fin r) (k : Fin m) : ℂ := valueAt d.zz m t.val k.val
  have hs : Function.Surjective (tangent X Y Z).mulVec :=
    TransposeMinor1009.surjective (tangent X Y Z) (minor a m r ha hr d cols)
      (rowCode a m).symm (column a m r ha hr cols)
      (fun i j => (entry_eq d ((rowCode a m).symm i) (column a m r ha hr cols j)).symm) h
  have H := GenericSquareGrowth.spans_of_matrix X Y Z hs
  rw [he] at H
  exact GenericSquareGrowth.bounded_of_spans a m H

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked14 : verified 14 14 69 (by decide) (by decide) (by decide)=true := by
  decide +kernel

theorem square14 : SquareWidthAnchors.BoundedSquare 14 14 :=
  bounded 14 14 69 (by decide) (by decide) (by decide) (by decide) checked14

#print axioms bounded
#print axioms square14

end ResearchVerification.Friedland.SquareH2.FullSeededSquare
