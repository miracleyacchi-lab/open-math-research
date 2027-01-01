import U2Fuse83
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
namespace Pack77

theorem nil84 (a:Pack77 P d K l ℂ) (b:Pack77 0 0 K l ℂ):
    dimension a b=finrank ℂ a.space:=by
  have h:b.group 0=∅:=by
    ext t
    simp [group,family69]
  unfold dimension
  rw [h,Set.union_empty]
  rfl

theorem alone84 (hd:d+1≤P) (x l:ℕ):
    Achieved P d 0 0 x l (Abound x l P (d+1)):=by
  obtain ⟨s,v,c,Y,z,W,hs,hw,hr⟩:=abound_realized (x:=x) (l:=l) hd
  obtain ⟨t,ht⟩:=basis_W W hw
  let a:Pack77 P d x l ℂ:=⟨s,v,Y,z,t⟩
  let b:Pack77 0 0 x l ℂ:=⟨0,0,0,0,0⟩
  refine ⟨a,b,hs,fun i=>Fin.elim0 i,?_⟩
  rw [dimension_eq a b c 0,span_union]
  apply hr.trans
  apply Submodule.finrank_mono
  rw [←ht]
  exact le_sup_left

theorem trunc84 (a:Pack77 P d (v+1) l ℂ):
    (a.cut (Nat.le_succ v) (le_refl l)).space=a.space.map (strip82 v l):=by
  let f:(Fin (v+1)→ℂ)→ₗ[ℂ](Fin v→ℂ):=LinearMap.funLeft ℂ ℂ Fin.castSucc
  change (a.by_row f).space = a.space.map (rowMap f)
  exact (row_space a f).symm

theorem both84 (hp:d+1≤P) (v l:ℕ) :
    ∃a:Pack77 P d (v+1) l ℂ,Function.Injective a.s ∧
      Abound (v+1) l P (d+1) ≤ finrank ℂ a.space ∧
      Abound v l P (d+1) ≤ finrank ℂ (a.space.map (strip82 v l)):=by
  obtain ⟨a,b,h⟩:=simultaneous (show d≤P by omega) (show 0≤0 by decide) (v+1) l
  have h1:=h.2.2 le_rfl le_rfl (alone84 hp (v+1) l)
  have h2:=h.2.2 (Nat.le_succ v) le_rfl (alone84 hp v l)
  rw [nil84] at h1
  rw [nil84,trunc84] at h2
  exact ⟨a,h.1.1,h1,h2⟩

def merged84 (P d Q e v w l:ℕ):=
  min (Abound (v+1) l P (d+1)+Abound (w+1) l Q (e+1))
    (Abound v l P (d+1)+Abound w l Q (e+1)+l)

theorem merged (hp:d+1≤P) (hq:e+1≤Q) (v w l:ℕ):
    Achieved P d Q e (v+w+1) l (merged84 P d Q e v w l):=by
  obtain ⟨a,ha,a1,a0⟩:=both84 hp v l
  obtain ⟨b,hb,b1,b0⟩:=both84 hq w l
  obtain ⟨g,hg⟩:=fuse83 a.space b.space
  let i:=insert82 (embL v w)
  let j:=insert82 (embR v w)
  refine ⟨a.by_row i,(b.by_col g).by_row j,ha,hb,?_⟩
  unfold dimension
  rw [span_union]
  change _≤finrank ℂ ↥((a.by_row i).space ⊔ ((b.by_col g).by_row j).space)
  rw [←row_space,←row_space]
  refine (min_le_min (Nat.add_le_add a1 b1)
    (Nat.add_le_add_right (Nat.add_le_add a0 b0) l)).trans (hg.trans ?_)
  exact Submodule.finrank_mono (sup_le_sup le_rfl (Submodule.map_mono (b.col_space g)))

#print axioms both84
#print axioms merged
end Pack77
end
end RectangularH3.U2Jan
