import A4TrimDot

namespace RectangularH3.OneSided.Twin.Trim
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

theorem third (d w : Fin 2) (i : Three T) (f : Three T → ℂ) (s : Option (Full T) → ℂ)
    (hw : (inc i).2.1 = w) :
    markThird (mask group3 d (restrictQ w)) (s ∘ embed) (some i) f =
    markThird (mask Prod.fst d (qParam w)) s (some (inc i)) (extend f) := by
  let v := mask group3 d (restrictQ (T:=T) w)
  let z := mask Prod.fst d (qParam (T:=Option T) w)
  have v0 : sharedV v none = 0 := rfl
  have z0 : sharedV z none = 0 := rfl
  have vx (p : Three T) : sharedV v (some p) = qV w (some (inc p)) := rfl
  have zx (p : Full T) : sharedV z (some p) = qV w (some p) := rfl
  have hz : qV w (some (inc i)) = 0 := if_neg (by rw [hw]; exact Ne.symm (flip_ne w))
  change markThird v (s ∘ embed) (some i) f =
    markThird z s (some (inc i)) (extend f)
  unfold markThird
  rw [Fintype.sum_option,Fintype.sum_option,total]
  have hh : qV w (some (corner (T:=T))) / (s (some corner) - s (some (inc i))) *
      sharedDot (sharedRel z (some corner)) (extend f)=0 := by
    rw [div_mul_eq_mul_div,show qV w (some (corner (T:=T))) *
      sharedDot (sharedRel z (some corner)) (extend f)=0 from corner_zero d w f,
      zero_div]
  simp only [v0,z0,vx,zx,hz,sub_zero,zero_div,zero_mul,hh,zero_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact congrArg (fun x => qV w (some (inc j)) /
      (s (some (inc j)) - s (some (inc i))) * x) (first d w j f)

def assignment (e : Fin 2 × Fin 2 ≃ Fin 4) : Labels (Three T) → Fin 4 :=
  Sum.elim (fun p => e ((inc p).1,(inc p).2.1)) (fun _ => e (1,1))

theorem full_slot (u w : Fin 2) (hne : (u,w) ≠ ((1,1) : Fin 2 × Fin 2))
    (e : Fin 2 × Fin 2 ≃ Fin 4) (s : Option (Full T) → ℂ) (hs : Function.Injective s)
    (lam : Full T → ℂ) (hl : Function.Injective lam) :
    SlotClears group3 (assignment e) (e (u,w)) (s ∘ embed) (lam ∘ inc) (restrictQ w) := by
  intro f h₀ h₁ h₂
  have good (i : Option T) : ∃ p : Three T, inc p = (u,w,i) := by
    obtain ⟨p,hp⟩ := (perm (T:=T)).surjective (u,w,i)
    cases p with
    | none =>
      have hc : corner = (u,w,i) := hp
      exact (hne (congrArg (fun t : Full T => (t.1,t.2.1)) hc.symm)).elim
    | some p => exact ⟨p,hp⟩
  have hm (d : Fin 2) (p : Three T) (i : Option T) (hp : inc p=(u,w,i)) :
      assignment e (pick d (some p)) = e (u,w) := by simp [assignment,pick,hp]
  have hz : extend f=0 := by
    apply receiver u w s hs lam hl
    · intro d i
      obtain ⟨p,hp⟩ := good i
      dsimp only
      rw [← hp]
      exact (first d w p f).symm.trans (h₀ d (some p) (hm d p i hp))
    · intro d i
      obtain ⟨p,hp⟩ := good i
      dsimp only
      rw [← hp]
      exact (second d w p f lam).symm.trans (h₁ d (some p) (hm d p i hp))
    · intro d i
      obtain ⟨p,hp⟩ := good i
      dsimp only
      rw [← hp]
      exact (third d w p f s (by rw [hp])).symm.trans (h₂ d (some p) (hm d p i hp))
  funext p
  exact (ext_inc f p).symm.trans (congrFun hz (inc p))

#print axioms third
#print axioms full_slot
end
end RectangularH3.OneSided.Twin.Trim
