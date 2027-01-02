import U2MainRows78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3600000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Global78
variable {m k l:ℕ} {I:Type} 

open Assembly
variable {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases) (v:Fin n → ℂ)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)

theorem common_rows (ha:3≤a) (adr:Addresses u E i hp)
    (x:Fin (site (instanceTable a b t) z i.val).q) (l:↥((site (instanceTable a b t) z i.val).shared h)) :
    includeAt (instanceTable a b t) z i (gathered D u Y Z E W v i h hp (.inr (.inl (x,l))))∈firstSpan D u Y Z E W v := by
  rcases l with ⟨l,hl⟩
  obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp hl
  obtain ⟨y,ey,hcol⟩:=D.qcol u Y E W i hp adr x
  obtain ⟨y',ey',pos⟩:=adr.2.1 x
  have eq:y=y':=eq_of_heq (Sigma.mk.inj (u.injective (ey.symm.trans ey'))).2
  subst y'
  have f:fast (instanceTable a b t) z (prev59 i) y r=true:=by
    apply decide_eq_true
    exact ⟨by omega,fun h=>by omega⟩
  have q:=arrived_B D u Y Z E W v _ y r i (cycle59 ha i).2.1 f
  change dropAt Z E i (u ⟨prev59 i,y⟩) (D.outcols Y E W i y r)∈_ at q
  rw [hcol,←ey] at q
  change includeAt (instanceTable a b t) z i (tensor (repeatCols (site (instanceTable a b t) z i.val) (D.commonCols Y E W i) (Fin.castLE h.adj r))
    (pz E i Z (.inr (.inl x))))∈_
  rw [repeat_at h]
  exact q

theorem marked_rows (ha:3≤a) (adr:Addresses u E i hp)
    (x:Fin (site (instanceTable a b t) z i.val).f) (l:Fin (site (instanceTable a b t) z i.val).b) :
    includeAt (instanceTable a b t) z i (gathered D u Y Z E W v i h hp (.inr (.inr (.inr (x,l.succ)))))∈firstSpan D u Y Z E W v := by
  obtain ⟨y,ey,hcol⟩:=D.fcol u Y E W i hp adr h x
  obtain ⟨y',ey',pos,_⟩:=adr.2.2 x
  have eq:y=y':=eq_of_heq (Sigma.mk.inj (u.injective (ey.symm.trans ey'))).2
  subst y'
  have f:fast (instanceTable a b t) z (prev59 i) y (lastIndex h.extra.le l)=true:=by
    apply decide_eq_true
    refine ⟨pos.ge,fun u=>Nat.not_lt_of_le ?_ u.2.2⟩
    exact Nat.le_add_right _ _
  have q:=arrived_B D u Y Z E W v _ y _ i (cycle59 ha i).2.1 f
  change dropAt Z E i (u ⟨prev59 i,y⟩) (D.outcols Y E W i y (lastIndex h.extra.le l))∈_ at q
  rw [hcol,←ey] at q
  change includeAt (instanceTable a b t) z i (tensor (rightAt (D.localData u Y E W v i h hp) (py Y E i) (.inr (x,l.succ)))
    (pz E i Z (.inr (.inr (.inl x)))))∈_
  rw [marked_at _ _ (D.lastCols Y E W i h) rfl]
  exact q

#print axioms common_rows
#print axioms marked_rows
end Global78
end
end RectangularH3.U2Jan.High77
