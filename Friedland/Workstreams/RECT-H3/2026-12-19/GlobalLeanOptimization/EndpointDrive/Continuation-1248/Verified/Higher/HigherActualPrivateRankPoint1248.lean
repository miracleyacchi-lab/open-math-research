import HigherActualInitialCoreLabels1226
import HigherRetainedPrivateGauge1159

namespace RectangularH3.LowDeficit
open LinearMap

/-- The simultaneous original two-private-block test point; the same onto
projection P is used in every later private row. These are the rank
witnesses for the four kinds of fixed minors in the HIGHER §3 chart. -/
theorem higher_actual_private_rank_point1248
    {Y D : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup D] [Module ℂ D]
    (P : Y →ₗ[ℂ] D) (hP : Function.Surjective P) :
    let M1 : Y → Y × Y × D := fun x => (x,0,0)
    let M2 : Y → Y × Y × D := fun x => (0,x,0)
    let Mi : Y → Y × Y × D := fun x => (x,x,P x)
    Function.Injective (fun p : Y × Y => M1 p.1 + M2 p.2) ∧
    Function.Injective (fun p : Y × Y => M1 p.1 + Mi p.2) ∧
    Function.Injective (fun p : Y × Y => M2 p.1 + Mi p.2) ∧
    Function.Surjective (fun p : Y × Y × Y => M1 p.1 + M2 p.2.1 + Mi p.2.2) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩ ⟨u,v⟩ h
    apply Prod.ext
    · simpa only [Prod.fst_add,add_zero] using congrArg Prod.fst h
    · simpa only [Prod.snd_add,Prod.fst_add,zero_add] using congrArg (fun z => z.2.1) h
  · rintro ⟨x,y⟩ ⟨u,v⟩ h
    have h2 : y = v := by
      simpa only [Prod.snd_add,Prod.fst_add,zero_add] using congrArg (fun z => z.2.1) h
    have h1 : x + y = u + v := congrArg Prod.fst h
    exact Prod.ext (add_right_cancel (h2 ▸ h1)) h2
  · rintro ⟨x,y⟩ ⟨u,v⟩ h
    have h2 : y = v := by
      simpa only [Prod.fst_add,zero_add] using congrArg Prod.fst h
    have h1 : x + y = u + v := congrArg (fun z => z.2.1) h
    exact Prod.ext (add_right_cancel (h2 ▸ h1)) h2
  · rintro ⟨a,b,d⟩
    obtain ⟨z,hz⟩ := hP d
    exact ⟨(a-z,b-z,z),by simp [sub_add_cancel,hz]⟩

#print axioms higher_actual_private_rank_point1248
end RectangularH3.LowDeficit
