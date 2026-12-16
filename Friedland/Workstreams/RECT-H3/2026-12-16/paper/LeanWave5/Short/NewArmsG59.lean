import ActualGlobalG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {a b c r : ℕ}
theorem left_newQ (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ) (i : Fin a)
    (f : ExtendedB b → ℂ) :
    support i (withoutCore (fun j l => frame i f j * tilted 1 0 (zNew p i) l)) ∈ qSpace e p := by
  convert left_memQ e p (.inr i) f using 1
  funext k
  change support i _ k = rowFrame k (fun j l => xG e (.inr i) k * (f j * zG p (.inr i) l))
  rw [frame_outer]
  by_cases h : k=i
  · subst k
    simp [support,xG,zG,frame_tilt]
  · simp [support,xG,h,Ne.symm h]
theorem right_newQ (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ) (i : Fin a)
    (f : ExtendedC c → ℂ) :
    support i (withoutCore (fun j l => tilted 1 0 (yNew p i) j * frame i f l)) ∈ qSpace e p := by
  convert right_memQ e p (.inr i) f using 1
  funext k
  change support i _ k = rowFrame k (fun j l => xG e (.inr i) k * (yG p (.inr i) j * f l))
  rw [frame_outer]
  by_cases h : k=i
  · subst k
    simp [support,xG,yG,frame_tilt]
  · simp [support,xG,h,Ne.symm h]

theorem ownQ (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ) (i : Fin a)
    (u : Fin b → ℂ) (v : Fin c → ℂ) :
    support i (ownStrip u v) ∈ qSpace e p := by
  have hh := (qSpace e p).add_mem (left_newQ e p i (Sum.elim u (fun _ => 0)))
    (right_newQ e p i (Sum.elim v (fun _ => 0)))
  rw [frame_old,frame_old] at hh
  convert hh using 1
  funext k q
  by_cases hk : k=i
  · have H := congrFun (actual_own 1 (yNew p i) u (zNew p i) v) q
    rcases q with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> simpa [support,hk,withoutCore] using H.symm
  · simp [support,hk]
theorem pivYQ (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ) (i : Fin a) :
    support i (pivotY 1 (zNew p i)) ∈ qSpace e p := by
  have hh := left_newQ (b:=b) e p i cross
  rwa [frame_cross,actual_B] at hh
theorem pivZQ (e : Fin r → Bool → Fin a) (p : Par a b c r → ℂ) (i : Fin a) :
    support i (pivotZ 1 (yNew p i)) ∈ qSpace e p := by
  have hh := right_newQ (c:=c) e p i cross
  rwa [frame_cross,actual_C] at hh
#print axioms ownQ
end
end RectangularH3.G59
