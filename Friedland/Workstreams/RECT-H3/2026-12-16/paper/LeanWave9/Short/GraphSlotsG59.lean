import GraphMarksG59
import ShortHardQuota
namespace RectangularH3.ShortEdges
noncomputable section
open scoped BigOperators

/-- Counting via a genuine occurrence bijection, not abstract quotas. -/
theorem card_inc_of_slots {V : Type*} [DecidableEq V] {r : ℕ} (q : V → ℕ)
    (E : Fin r × Bool ≃ (Σ v, Fin (q v))) (v : V) :
    Fintype.card {t : Fin r × Bool // (E t).1=v} = q v := by
  classical
  let K : {t : Fin r × Bool // (E t).1=v} ≃ {s : (Σ v,Fin (q v)) // s.1=v} :=
    Equiv.subtypeEquiv E (fun _ => Iff.rfl)
  let Q : {s : (Σ v,Fin (q v)) // s.1=v} ≃ Fin (q v) :=
    { toFun := fun s => s.property ▸ s.val.2
      invFun := fun i => ⟨⟨v,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨x,i⟩,hx⟩; dsimp at hx; subst x; rfl
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr (K.trans Q)

abbrev SV (a : ℕ) := Bool ⊕ (Unit ⊕ Fin (a-3))
abbrev SP (a : ℕ) := Unit ⊕ (Unit ⊕ Fin (a-3))
def sPart {a : ℕ} : SV a → SP a := Sum.elim (fun _ => .inl ()) Sum.inr
def sRight (a k : ℕ) : SV a → ℕ := Sum.elim (fun _ => k) (fun t => singleQuota a k (.inr t))
def sTotal (a k : ℕ) : SV a → ℕ := fun v =>
  sRight a k v + if v = .inl false ∨ v = .inr (.inl ()) then 1 else 0

def sExpand (a k : ℕ) : (Σ p, Fin (singleQuota a k p)) ≃ (Σ v, Fin (sRight a k v)) := by
  classical
  let E : Fin (2*k) ≃ Bool × Fin k :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  exact
    { toFun := fun
        | ⟨.inl _,i⟩ => ⟨.inl (E i).1,(E i).2⟩
        | ⟨.inr v,i⟩ => ⟨.inr v,i⟩
      invFun := fun
        | ⟨.inl b,i⟩ => ⟨.inl (),E.symm (b,i)⟩
        | ⟨.inr v,i⟩ => ⟨.inr v,i⟩
      left_inv := by
        rintro ⟨(u|p),i⟩
        · cases u
          change (⟨Sum.inl (), E.symm (E i)⟩ : Σ p, Fin (singleQuota a k p)) = _
          exact congrArg (fun m : Fin (2*k) => (⟨.inl (),m⟩ : Σ p, Fin (singleQuota a k p))) (E.symm_apply_apply i)
        · rfl
      right_inv := by
        rintro ⟨(s|p),i⟩
        · change (fun x : Bool × Fin k => (⟨.inl x.1,x.2⟩ : Σ v,Fin (sRight a k v)))
            (E (E.symm (s,i))) = _
          rw [E.apply_symm_apply]
        · rfl }
theorem sExpand_part (a k : ℕ) (s : Σ p, Fin (singleQuota a k p)) :
    sPart ((sExpand a k s).1) = s.1 := by
  rcases s with ⟨(⟨⟩|x),i⟩ <;> rfl

end
end RectangularH3.ShortEdges

namespace RectangularH3.ShortEdges
noncomputable section

def sExtra {a : ℕ} (v : SV a) : ℕ :=
  if v = .inl false ∨ v = .inr (.inl ()) then 1 else 0

def sVertex {a : ℕ} (b : Bool) : SV a :=
  if b then .inr (.inl ()) else .inl false

def sExtraEquiv (a : ℕ) : Bool ≃ (Σ v : SV a, Fin (sExtra v)) :=
  Equiv.ofBijective (fun b => ⟨sVertex b,⟨0,by cases b <;> simp [sVertex,sExtra]⟩⟩) <| by
    constructor
    · intro x y hh
      have he := congrArg Sigma.fst hh
      cases x <;> cases y <;> simp_all [sVertex]
    · rintro ⟨(b|⟨⟨⟩|i⟩),j⟩
      · cases b
        · refine ⟨false,?_⟩
          change (⟨.inl false,⟨0,_⟩⟩ : Σ v : SV a, Fin (sExtra v)) = ⟨.inl false,j⟩
          congr 1
          apply Fin.ext
          have hj := j.isLt
          simp [sExtra] at hj
          exact hj.symm
        · exact False.elim (by have hh := j.isLt; simp [sExtra] at hh)
      · refine ⟨true,?_⟩
        change (⟨.inr (.inl ()),⟨0,_⟩⟩ : Σ v : SV a, Fin (sExtra v)) = ⟨.inr (.inl ()),j⟩
        congr 1
        apply Fin.ext
        have hj := j.isLt
        simp [sExtra] at hj
        exact hj.symm
      · exact False.elim (by have hh := j.isLt; simp [sExtra] at hh)

def sInflate (a k : ℕ) :
    ((Σ v : SV a, Fin (sRight a k v)) ⊕ Bool) ≃ (Σ v : SV a, Fin (sTotal a k v)) :=
  (Equiv.sumCongr (Equiv.refl _) (sExtraEquiv a)).trans <|
    ((Equiv.sigmaSumDistrib (fun v : SV a => Fin (sRight a k v)) (fun v => Fin (sExtra v))).symm.trans
      (Equiv.sigmaCongrRight (fun _ => finSumFinEquiv)))

theorem sInflate_base (a k : ℕ) (x : Σ v : SV a, Fin (sRight a k v)) :
    (sInflate a k (.inl x)).1 = x.1 := by cases x; rfl
theorem sInflate_reserve (a k : ℕ) (b : Bool) :
    (sInflate a k (.inr b)).1 = sVertex b := rfl

def edgeEndEquiv (n : ℕ) : Fin n × Bool ≃ Fin n ⊕ Fin n where
  toFun p := if p.2 then .inr p.1 else .inl p.1
  invFun := Sum.elim (fun t => (t,false)) (fun t => (t,true))
  left_inv := by rintro ⟨t,e⟩; cases e <;> rfl
  right_inv := by intro t; cases t <;> rfl

def optionEnds (n : ℕ) : Option (Fin n) × Bool ≃ (Fin n × Bool) ⊕ Bool where
  toFun p := p.1.elim (.inr p.2) (fun x => .inl (x,p.2))
  invFun := Sum.elim (fun p => (some p.1,p.2)) (fun e => (none,e))
  left_inv := by rintro ⟨t,e⟩; cases t <;> rfl
  right_inv := by rintro (⟨t,e⟩|e) <;> rfl

#print axioms card_inc_of_slots
#print axioms sInflate_base
#print axioms sInflate_reserve
end
end RectangularH3.ShortEdges
