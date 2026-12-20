import OuterNearLiteralChartLocal
import OuterNearActualGrouping

namespace RectangularH3.PaperOuter44.Receiver
open Matrix MvPolynomial RectangularH3.Contact
noncomputable section
variable {M K : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- The receiver pivot is a free identity minor at one chart point.
Its polynomial is multiplied with the group determinant polynomials,
so that the final Y is not changed after selecting the collisions. -/
theorem near_common_projection_pivot
    {G : Type} [Fintype G] {I : G → Type}
    [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)]
    (e : ∀ g,I g → Fin M) (q : ∀ g,CollisionIndex (I g) W → Fin K)
    (j₀ : Fin M)
    (hloc : ∀ g,∃ x : NearSourceParam (Fin M) W (Fin K) → ℂ,
      Function.Injective (eval x ∘ nearSourceSlope) ∧
      (nearGroupBlock (e g) (q g) (eval x ∘ nearSourceSlope)
        (eval x ∘ nearSourceSpeed) (fun u => eval x ∘ nearSourceCharge j₀ u)
        (fun k => eval x ∘ nearSourceProjection k)).det≠0) :
    ∃ x : NearSourceParam (Fin M) W (Fin K) → ℂ,
      Function.Injective (eval x ∘ nearSourceSlope) ∧
      (Matrix.of fun i j : Fin (min M K) =>
        eval x (nearSourceProjection
          (Fin.castLEEmb (Nat.min_le_right M K) i)
          (Fin.castLEEmb (Nat.min_le_left M K) j))).det≠0 ∧
      ∀ g, (nearGroupBlock (e g) (q g) (eval x ∘ nearSourceSlope)
        (eval x ∘ nearSourceSpeed) (fun u => eval x ∘ nearSourceCharge j₀ u)
        (fun k => eval x ∘ nearSourceProjection k)).det≠0 := by
  classical
  let s := nearSourceSlope (W:=W) (J:=Fin M) (K:=Fin K)
  let v := nearSourceSpeed (W:=W) (J:=Fin M) (K:=Fin K)
  let w := nearSourceCharge (K:=Fin K) (W:=W) j₀
  let Y := nearSourceProjection (W:=W) (J:=Fin M) (K:=Fin K)
  let T : Matrix (Fin (min M K)) (Fin (min M K)) (MvPolynomial _ ℂ) :=
    Matrix.of fun i j => Y (Fin.castLEEmb (Nat.min_le_right M K) i)
      (Fin.castLEEmb (Nat.min_le_left M K) j)
  let x₀ : NearSourceParam (Fin M) W (Fin K) → ℂ :=
    nearSourceAssignment 0 0 0 (fun i j => if i.val=j.val then 1 else 0)
  have hT : T.map (eval x₀)=1 := by
    apply Matrix.ext
    intro i j
    simp [T,Y,x₀,nearSourceProjection,nearSourceAssignment,Matrix.one_apply,Fin.ext_iff]
  have ht : eval x₀ T.det = 1 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hT,Matrix.det_one]
  let P := fun x => eval x T.det≠0
  have hP : Generic P := ⟨T.det,fun hz => by
    rw [hz,map_zero] at ht
    exact zero_ne_one ht,fun _ h => h⟩
  have hs : Generic (fun x => Function.Injective (eval x ∘ s)) := by
    apply near_generic_source_slopes
    refine ⟨nearSourceAssignment (fun i : Fin M => (i.val:ℂ)) 0 0 0,?_⟩
    intro i j h
    apply Fin.ext
    exact Nat.cast_injective (by simpa [s,nearSourceSlope,nearSourceAssignment] using h)
  have hG (g : G) : Generic (fun x =>
      eval x (nearGroupClear (e g) (q g) s v w Y).det≠0) := by
    obtain ⟨x,hx,hg⟩ := hloc g
    have hn := (near_group_det_clear (e g) (q g) s v w Y x hx).mpr hg
    exact ⟨_,fun hz => hn (by rw [hz,map_zero]),fun _ h => h⟩
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n:ℂ)) Nat.cast_injective
  obtain ⟨x,⟨hxs,hxP⟩,hxG⟩ := ((hs.and hP).and (generic_forall hG)).nonempty
  refine ⟨x,hxs,?_,fun g => (near_group_det_clear (e g) (q g) s v w Y x hxs).mp (hxG g)⟩
  change eval x T.det ≠ 0 at hxP
  rw [RingHom.map_det,RingHom.mapMatrix_apply] at hxP
  exact hxP

#print axioms near_common_projection_pivot
end
end RectangularH3.PaperOuter44.Receiver
