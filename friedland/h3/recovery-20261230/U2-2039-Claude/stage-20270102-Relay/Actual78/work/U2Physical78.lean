import U2Position78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2300000
variable {a b c t n z : ℕ} {T:Table}
variable {U:Fin a → Submodule ℂ (C b)}
namespace Assembly
variable (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n)
    (Y:Matrix (Fin n) (Fin b) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)
    (v:Fin n → ℂ) (i:Fin a)

open RectangularH3.DuetU2
abbrev outcols (y:Fin (((instanceTable a b t)).M (prev59 i).val)) (l:Fin ((site (instanceTable a b t) z i.val)).g) :=
  let j:=prev59 i
  eval54 ((Pic E Y i).comp (D.f j).φ) ((D.S j).vary 0)
    (speed (D.S j).p 1) (W j l) y

theorem qcol (hp:((site (instanceTable a b t) z i.val)).P≤((instanceTable a b t)).M i.val) (h:Addresses u E i hp)
    (x:Fin ((site (instanceTable a b t) z i.val)).q) : ∃ y:Fin (((instanceTable a b t)).M (prev59 i).val),
    (E i).pair.right.keep (.inr (.inl x))=u ⟨prev59 i,y⟩ ∧
    ∀ l:Fin ((site (instanceTable a b t) z i.val)).g, D.outcols Y E W i y l = - D.commonCols Y E W i l := by
  obtain ⟨y,ey,pos⟩:=h.2.1 x
  refine ⟨y,ey,fun l=>?_⟩
  let j:=prev59 i
  have low:(D.S j).p≤y.val := by rw [(D.sites j).1,pos];unfold j;omega
  have ne:¬((D.S j).star=true ∧ y.val=(D.S j).p) := by
    rw [(D.sites j).1,(D.sites j).2,decide_eq_true_eq,pos]
    unfold j;omega
  have e:=(D.evaluate j (Pic E Y i) 1 one_ne_zero y _ (W j l).property).2.2 low ne
  rw [one_smul] at e
  exact e

theorem fcol (hp:((site (instanceTable a b t) z i.val)).P≤((instanceTable a b t)).M i.val) (h:Addresses u E i hp) (ok:((site (instanceTable a b t) z i.val)).Ok)
    (x:Fin ((site (instanceTable a b t) z i.val)).f) : ∃ y:Fin (((instanceTable a b t)).M (prev59 i).val),
    (E i).pair.right.keep (.inr (.inr (.inl x)))=u ⟨prev59 i,y⟩ ∧
    ∀ l:Fin ((site (instanceTable a b t) z i.val)).b, D.outcols Y E W i y (lastIndex ok.extra.le l) = - D.lastCols Y E W i ok l := by
  obtain ⟨y,ey,pos,star⟩:=h.2.2 x
  refine ⟨y,ey,fun l=>?_⟩
  let j:=prev59 i
  have yes:(D.S j).star=true ∧ y.val=(D.S j).p := by
    rw [(D.sites j).1,(D.sites j).2,decide_eq_true_eq]
    exact ⟨star,pos⟩
  have e:=(D.evaluate j (Pic E Y i) 1 one_ne_zero y _
    (W j (lastIndex ok.extra.le l)).property).2.1 yes
  rw [one_smul] at e
  exact e

abbrev py := fun l=>(Pic E Y i) (Y ((E i).pair.right.keep l))
abbrev pz (Z:Matrix (Fin n) (Fin c) ℂ) :=
  fun l=>(E i).pair.right.projection Z (Z ((E i).pair.right.keep l))

theorem main_col (hp:((site (instanceTable a b t) z i.val)).P≤((instanceTable a b t)).M i.val) (h:Addresses u E i hp) (ok:((site (instanceTable a b t) z i.val)).Ok)
    (Z:Matrix (Fin n) (Fin c) ℂ) (x:Fin ((site (instanceTable a b t) z i.val)).P) (l:Fin ((site (instanceTable a b t) z i.val)).d) :
    let R:=D.rebase u Y
    let A:=adapt (replaceY (D.localData u R E W v i ok hp) (py R E i)) (pz E i Z)
    famCols ((site (instanceTable a b t) z i.val)).hp A.M.s A.M.v A.M.y A.M.z A.M.w (.inr (x,l)) =
      tensor (eval54 ((Pic E R i).comp (D.f i).φ) ((D.S i).vary 0) (readGroup u v i)
        (W i l) (Fin.castLE hp x)) (pz E i Z (.inl x)) := by
  let R:=D.rebase u Y
  have eqY (j:Fin ((site (instanceTable a b t) z i.val)).P) : py R E i (.inl j)=
      ((Pic E R i).comp (D.f i).φ) (Pi.single (Fin.castLE hp j) (1:ℂ)) := by
    change Pic E R i (D.rebase u Y ((E i).pair.right.keep (.inl j)))=_
    rw [h.1,D.readAxis]
    rfl
  exact main_eq _ _ _ _ _ _ _ (D.sites i).1 (D.f i).support _ _ _ eqY x l

#print axioms qcol
#print axioms fcol
#print axioms main_col
end Assembly
end
end RectangularH3.U2Jan.High77
