import U2Split214
import U2Split215
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 45000
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}

variable {M:Type} [Fintype M] [DecidableEq M]

def Label216 (v:Λ→ℂ) (x:Λ):Prop:=∃s:ℂ,s≠0 ∧ v=s • atom215 x

def Mixed216 (v:Λ→ℂ) (x z:Λ):Prop:=
  v=atom215 x - atom215 z ∨ v=atom215 x + atom215 z

omit [Fintype Λ] in
theorem Label216.test {v:Λ→ℂ} {x:Λ} (h:Label216 v x):
    v x≠0 ∧ ∀t,t≠x→v t=0:=by
  obtain ⟨s,nz,rfl⟩:=h
  exact ⟨by simp [atom215,nz],fun t e=>by simp [atom215,e]⟩

omit [Fintype Λ] in
theorem Mixed216.test {v:Λ→ℂ} {x z:Λ} (h:Mixed216 v x z) (ne:x≠z):
    v x≠0 ∧ ∀t,t≠x→t≠z→v t=0:=by
  rcases h with rfl|rfl <;>
    exact ⟨by simp [atom215,ne],fun t e f=>by simp [atom215,e,f]⟩

omit [Fintype M] [DecidableEq M] [Fintype Λ] in
theorem pivot216 (rows:M→Λ→ℂ) (r:M↪Λ) (heavy:M→Prop)
    (pure:∀i,¬heavy i→Label216 (rows i) (r i))
    (mixed:∀i,heavy i→∃z,Mixed216 (rows i) (r i) z ∧ ∀j,heavy j→ r j≠z):
    Two214 rows r:=by
  have off:∀i j,i≠j→ rows i (r j)≠0→heavy i ∧ ¬heavy j:=by
    intro i j ne nz
    have d:r j≠r i:=fun e=>ne (r.injective e.symm)
    have h:heavy i:=by
      by_contra hn
      exact nz ((pure i hn).test.2 _ d)
    obtain ⟨z,e,apart⟩:=mixed i h
    exact ⟨h,fun hj=>nz ((e.test (apart i h)).2 _ d (apart j hj))⟩
  constructor
  · intro i
    by_cases h:heavy i
    · obtain ⟨_,e,g⟩:=mixed i h
      exact (e.test (g i h)).1
    exact (pure i h).test.1
  intro i j ne nz k d
  by_contra f
  exact (off k i d f).2 (off i j ne nz).1

#print axioms pivot216
end
end RectangularH3.U2Jan
