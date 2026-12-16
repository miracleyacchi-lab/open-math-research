import CoupledData27
namespace RectangularH3.OneSided.Many.Fan.Coupled
open scoped BigOperators
noncomputable section
variable {t n : ℕ}

def Regular (C : Chart t n) (u : Fin 2) (f : DF t n) : Prop :=
  ∀ i, markFirst (param C (g C (recv u i))) (some (recv u i)) f=0

theorem outside (C : Chart t n) (u v : Fin 2) (f : DF t n) (h : Regular C u f)
    (i : Fin n) (hi : ¬∃ x, head C.h x=i) : sharedDot (Y C (recv v i)) f=0 := by
  have he := h i
  have hz : spill C i=0 := dif_neg hi
  rw [reg_eq,hz,dz,ite_self,add_zero] at he
  rw [regular,hz,dz,ite_self,add_zero,he]

theorem old_z (C : Chart t n) (u v : Fin 2) (f : DF t n) (h : Regular C u f)
    (i : Fin n) (hg : g C (recv v i)=zed C.f) :
    sharedDot (Y C (recv v i)) f=0 := by
  apply outside C u v f h i
  rintro ⟨x,rfl⟩
  obtain ⟨a,rfl⟩ := opposite.surjective v
  rw [marked] at hg
  exact live_ne C.f _ hg

theorem shared_cross (C : Chart t n) (x y : DF t n) (hx : Regular C 0 x) (hy : Regular C 1 y)
    (hz : ∀ i, x (old (zed C.f) i)+y (old (zed C.f) i)=0)
    (hxy : markFirst (param C (zed C.f)) none (x+y)=0)
    (h₀ : x (rem 0)=0) (h₁ : y (rem 1)=0) : x (rem 1)+y (rem 0)=0 := by
  rw [minus,Finset.sum_eq_single (rem 0)] at hxy
  · change -(if zed C.f=zed C.f then sharedDot (Y C (rem 0)) (x+y) else 0)=0 at hxy
    rw [if_pos rfl,neg_eq_zero] at hxy
    change sharedDot (pAxis (rem 0)+pAxis (rem 1)) (x+y)=0 at hxy
    rw [plus,TailActual.dot_axis,TailActual.dot_axis,Pi.add_apply,Pi.add_apply,h₀,h₁,
      zero_add,add_zero,add_comm] at hxy
    exact hxy
  · intro z _ hne
    split
    · rename_i hg
      rcases z with ⟨u|d,i⟩|v|z|i
      · have e : ∀ a : DF t n, sharedDot a (x+y)=sharedDot a x+sharedDot a y := by
          intro a; simp [sharedDot,mul_add,Finset.sum_add_distrib]
        rw [e,old_z C 0 u x hx i hg,old_z C 1 u y hy i hg,add_zero]
      · change rot i d=zed C.f at hg
        change sharedDot (pAxis (old (rot i d) i)) (x+y)=0
        rw [hg,TailActual.dot_axis,Pi.add_apply,hz]
      · exact (hne (congrArg Sum.inr (Option.some.inj (C.f.injective hg)))).elim
      · exact (live_ne C.f z hg).elim
      · exact dz _
    · rfl
  · simp

theorem cross_other (C : Chart t n) (f : DF t n) (u : Fin 2)
    (h : Regular C u f) (x : X t) (v : Fin 2) (i : Fin n)
    (he : recv (t:=t) v i ≠ recv (opposite u) (head C.h x))
    (hg : g C (recv v i)=live C.f (x,u)) :
    sharedDot (Y C (recv v i)) f=0 := by
  apply outside C u v f h i
  rintro ⟨y,rfl⟩
  obtain ⟨a,rfl⟩ := opposite.surjective v
  rw [marked] at hg
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (live_inj C.f hg)
  exact he rfl

theorem cross_receiver (C : Chart t n) (f : DF t n) (u : Fin 2)
    (h : Regular C u f) (x : X t)
    (hold : ∀ d i, f (old d i)=0) (ht : ∀ z, f (target z)=0)
    (hz : markFirst (param C (live C.f (x,u))) none f=0) :
    sharedDot (Y C (recv (opposite u) (head C.h x))) f=0 := by
  rw [minus,Finset.sum_eq_single (recv (opposite u) (head C.h x))] at hz
  · rw [if_pos (marked _ _ _),neg_eq_zero] at hz
    exact hz
  · intro z _ hne
    split
    · rename_i hg
      rcases z with ⟨v|d,i⟩|v|z|i
      · exact cross_other C f u h x v i hne hg
      · change sharedDot (pAxis (old (rot i d) i)) f=0
        rw [TailActual.dot_axis,hold]
      · have he : some (Sum.inl v)=some (sendQ (x,u)) := C.f.injective hg
        cases Option.some.inj he
      · change sharedDot (pAxis (target z)) f=0
        rw [TailActual.dot_axis,ht]
      · exact dz f
    · rfl
  · simp

theorem pair_end (C : Chart t n) (f : DF t n) (u : Fin 2)
    (h : Regular C u f) (x : X t)
    (hold : ∀ d i, f (old d i)=0) (ht : ∀ z, f (target z)=0)
    (hz : markFirst (param C (live C.f (x,u))) none f=0) :
    f (pair x 0)+f (pair x 1)=0 := by
  have he := cross_receiver C f u h x hold ht hz
  have hf := h (head C.h x)
  rw [regular,spill_at,plus,TailActual.dot_axis,TailActual.dot_axis] at he
  rw [reg_eq,spill_at,plus,TailActual.dot_axis,TailActual.dot_axis] at hf
  rcases (show u=0 ∨ u=1 by omega) with rfl|rfl
  · rw [if_pos (show opposite 0=1 by decide)] at he
    rw [if_neg (by decide : (0:Fin 2)≠1),add_zero] at hf
    rw [hf,zero_add] at he
    exact he
  · rw [if_neg (show opposite 1 ≠ 1 by decide),add_zero] at he
    rw [if_pos rfl,he,zero_add] at hf
    exact hf

#print axioms shared_cross
#print axioms pair_end
end
end RectangularH3.OneSided.Many.Fan.Coupled

namespace RectangularH3.OneSided.Many.Fan.Coupled
noncomputable section
variable {t n : ℕ}

def scale (lam f : DF t n) : DF t n := fun i => lam i*f i

structure Seal (C : Chart t n) (s : Option (P t n) → ℂ) (lam : DF t n) (u : Fin 2) (f : DF t n) : Prop where
  reg : Regular C u f
  diag : Regular C u (scale lam f)
  tests : Tests C s u f
  dedicated : ∀ x, markThird (param C (live C.f (x,u))) s none f=0
  left : ∀ x, markFirst (param C (live C.f (x,u))) none f=0
  right : ∀ x, markFirst (param C (live C.f (x,u))) none (scale lam f)=0

theorem clear_one (C : Chart t n) (s : Option (P t n) → ℂ) (hs : Function.Injective s)
    (lam : DF t n) (hl : Function.Injective lam) (u : Fin 2) (f : DF t n)
    (h : Seal C s lam u f) (hr : ∀ v, f (rem v)=0) : f=0 := by
  have hq (i : Fin t) : f (common i)=0 :=
    solve_dedicated C s hs u f h.tests (some i) (h.dedicated _)
  have ht (z : S t) : f (target z)=0 := by
    rcases z with ⟨_|i,v⟩
    · exact hr v
    · exact hq i
  have ho (d : Col t) (i : Fin n) : f (old d i)=0 :=
    solve_simple C s hs u f h.tests d (fun z _ => ht z) i
  have hpairs (x : X t) : f (pair x 0)=0 ∧ f (pair x 1)=0 := by
    have h0 := pair_end C f u h.reg x ho ht (h.left x)
    have h1 := pair_end C (scale lam f) u h.diag x (fun _ _ => by rw [scale,ho,mul_zero])
      (fun _ => by rw [scale,ht,mul_zero]) (h.right x)
    have hneq : lam (pair x 0) ≠ lam (pair x 1) := by
      intro e
      have he := hl e
      simp [sendQ] at he
    exact pair_kernel hneq h0 h1
  have spill_zero (i : Fin n) : sharedDot (spill C i) f=0 ∧
      sharedDot (spill C i) (scale lam f)=0 := by
    by_cases hi : ∃ x, head C.h x=i
    · obtain ⟨x,rfl⟩ := hi
      obtain ⟨ha,hb⟩ := hpairs x
      simp only [spill_at,plus,TailActual.dot_axis,scale,ha,hb,mul_zero,zero_add,and_self]
    · rw [show spill C i=0 from dif_neg hi]
      exact ⟨dz _,dz _⟩
  have regulars (i : Fin n) : f (recv 0 i)=0 ∧ f (recv 1 i)=0 := by
    have h0 := h.reg i
    have h1 := h.diag i
    rw [reg_eq,(spill_zero i).1,ite_self,add_zero] at h0
    rw [reg_eq,(spill_zero i).2,ite_self,add_zero] at h1
    have hneq : lam (recv 0 i) ≠ lam (recv 1 i) := by
      intro e
      have he := hl e
      simp at he
    exact pair_kernel hneq h0 h1
  funext z
  rcases z with ⟨v|d,i⟩|v|⟨x,v⟩|i
  · fin_cases v
    · exact (regulars i).1
    · exact (regulars i).2
  · exact ho d i
  · exact hr v
  · fin_cases v
    · exact (hpairs x).1
    · exact (hpairs x).2
  · exact hq i

theorem clear_pair (C : Chart t n) (s : Option (P t n) → ℂ) (hs : Function.Injective s)
    (lam : DF t n) (hl : Function.Injective lam) (x y : DF t n)
    (hx : Seal C s lam 0 x) (hy : Seal C s lam 1 y)
    (h0 : markFirst (param C (zed C.f)) none (x+y)=0)
    (h1 : markSecond (param C (zed C.f)) lam none (x+y)=0) : x=0 ∧ y=0 := by
  have hx0 : x (rem 0)=0 := solve_dedicated C s hs 0 x hx.tests none (hx.dedicated _)
  have hy1 : y (rem 1)=0 := solve_dedicated C s hs 1 y hy.tests none (hy.dedicated _)
  have hxz := solve_simple C s hs 0 x hx.tests (zed C.f) (fun z e => (live_ne C.f z e).elim)
  have hyz := solve_simple C s hs 1 y hy.tests (zed C.f) (fun z e => (live_ne C.f z e).elim)
  have hval := shared_cross C x y hx.reg hy.reg (fun i => by rw [hxz,hyz,add_zero]) h0 hx0 hy1
  have hw : markFirst (param C (zed C.f)) none (scale lam x+scale lam y)=0 := by
    rw [weighted] at h1
    simpa [scale,Pi.add_def,mul_add] using h1
  have hwt := shared_cross C (scale lam x) (scale lam y) hx.diag hy.diag
    (fun i => by simp [scale,hxz,hyz]) hw
    (by simp [scale,hx0]) (by simp [scale,hy1])
  have hneq : lam (rem 1) ≠ lam (rem 0) := by
    intro e
    have he := hl e
    simp at he
  obtain ⟨hx1,hy0⟩ := pair_kernel hneq hval hwt
  constructor
  · apply clear_one C s hs lam hl 0 x hx
    intro u;fin_cases u <;> assumption
  · apply clear_one C s hs lam hl 1 y hy
    intro u;fin_cases u <;> assumption

#print axioms clear_pair
end
end RectangularH3.OneSided.Many.Fan.Coupled
