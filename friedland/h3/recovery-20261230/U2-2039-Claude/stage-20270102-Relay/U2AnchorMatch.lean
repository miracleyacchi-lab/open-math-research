import U2Matched
namespace RectangularH3.U2Jan.Relay.Plan
open Interpolate Compact Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 21000
variable {a k : ℕ} (u : Relay.Plan a) (g i : Fin a)

def orig (h : u.Link) : u.Point := ⟨h.1,.inl h.2⟩
theorem orig_inj : Function.Injective u.orig := by
  rintro ⟨i,z⟩ ⟨j,y⟩ e
  have h : i=j := congrArg u.blk e
  subst j
  simpa [orig] using e

def basis (x : u.Point) : u.Point → ℂ :=
  Sum.elim (fun z => signVec (u.L x.1 z.1) (u.R x.1 z.1) z.2) (fun _ => unit x) x.2
def dual (x : u.Point) : u.Point → ℂ :=
  Sum.elim (fun z i => signVec (u.L x.1 z.1) (u.R x.1 z.1) z.2 i / 2) (fun _ => unit x) x.2

theorem block_zero (x y : u.Point) (n : u.blk x≠u.blk y) : u.basis x y=0 ∧ u.dual x y=0 := by
  rcases x with ⟨j,⟨l,t⟩|l⟩
  · change j≠u.blk y at n
    have z : signVec (u.L j l) (u.R j l) t y=0 :=
      signVan _ (fun e => n (congrArg u.blk e)) (fun e => n (congrArg u.blk e))
    exact ⟨z,by change signVec _ _ _ y/2=0;rw [z,zero_div]⟩
  have ne : y≠(⟨j,.inr l⟩ : u.Point) := fun e => n (congrArg u.blk e.symm)
  simp [basis,dual,unit,ne]

theorem basis_pair (x y : u.Point) : ∑ t,u.basis x t*u.dual y t=if x=y then 1 else 0 := by
  by_cases same : u.blk x=u.blk y
  · rcases x with ⟨j,l⟩
    rcases y with ⟨j',r⟩
    change j=j' at same
    subst j'
    rcases l with ⟨s,t⟩|s <;> rcases r with ⟨p,q⟩|p
    · change ∑ i,signVec (u.L j s) (u.R j s) t i * (signVec (u.L j p) (u.R j p) q i/2) = _
      by_cases h : s=p
      · subst p
        rw [signPair (by simp [L,R])]
        simp
      rw [otherPair (by simp [L,h]) (by simp [L,R]) (by simp [L,R]) (by simp [R,h])]
      simp [h]
    · cases t <;> simp [basis,dual,signVec,positive,negative,unit,Pi.single_apply,mul_ite,L,R]
    · cases q <;> simp [basis,dual,signVec,positive,negative,unit,Pi.single_apply,ite_mul,L,R]
    simp [basis,dual,unit,Pi.single_apply,eq_comm]
  rw [if_neg (fun h => same (congrArg u.blk h))]
  apply sum_eq_zero
  intro t _
  by_cases e : u.blk x=u.blk t
  · rw [(u.block_zero y t (fun r => same (e.trans r.symm))).2,mul_zero]
  rw [(u.block_zero x t e).1,zero_mul]

abbrev Jobs (k : ℕ) := u.Link ⊕ Fin k
def goal : u.Jobs k → Fin a := Sum.elim u.target (fun _ => i)
def pattern : Matrix (u.Jobs k) u.Point ℂ := Matrix.of (Sum.elim u.sources (fun _ => 0))

def permits (t : u.Jobs k) : Finset u.Point :=
  univ.filter fun x => u.blk x≠g ∧ (u.blk x=u.goal i t ∨
    ∃ h : u.Link,t=.inl h ∧ x=u.orig h)

theorem matching (h : ∀ s : Finset (u.Jobs k),s.card≤(s.biUnion (u.permits g i)).card) :
    u.cell g i k := by
  obtain ⟨f,hf,allowed⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp h
  let R : Matrix (u.Jobs k) u.Point ℂ := Matrix.of fun j => u.basis (f j)
  let V : Matrix u.Point (u.Jobs k) ℂ := Matrix.of fun x j => u.dual (f j) x
  have inv : R*V=1 := by
    ext j l
    simp only [Matrix.mul_apply,R,V,Matrix.of_apply,u.basis_pair,Matrix.one_apply,hf.eq_iff]
  have off (x : u.Point) (e : u.blk x=g) (j : u.Jobs k) : V x j=0 :=
    (u.block_zero (f j) x (fun r => (mem_filter.mp (allowed j)).2.1 (r.trans e))).2
  have fit (j : u.Jobs k) : (∀ x,R j x=u.pattern j x) ∨ (∀ x,u.blk x≠u.goal i j → R j x=0) := by
    rcases (mem_filter.mp (allowed j)).2.2 with t|⟨l,rfl,z⟩
    · exact .inr (fun x e => (u.block_zero (f j) x (fun r => e (r.symm.trans t))).1)
    left
    intro x
    change u.basis (f (.inl l)) x=_
    rw [z]
    rfl
  obtain ⟨P,W,orig,right,away⟩ := RowMove.matched u.blk g (u.goal i) u.pattern R V inv off fit
  let L : Matrix u.Link u.Point ℂ := Matrix.of fun h => P (.inl h)
  let Q : Matrix u.Point u.Link ℂ := Matrix.of fun x h => W x (.inl h)
  let S : Matrix (Fin k) u.Point ℂ := Matrix.of fun j => P (.inr j)
  let Y : Matrix u.Point (Fin k) ℂ := Matrix.of fun x j => W x (.inr j)
  have e (s t : u.Jobs k) : ∑ x,P s x*W x t=if s=t then 1 else 0 := by
    rw [←Matrix.mul_apply,right,Matrix.one_apply]
  refine ⟨L,Q,Y,S,fun h x => orig (.inl h) x,?_,fun x q h => away x q (.inl h),?_,
    fun x q j => away x q (.inr j),?_,fun x q j => orig (.inr j) x q⟩
  · ext l m
    simp [L,Q,Matrix.mul_apply,e,Matrix.one_apply]
  · ext l j
    simp [L,Y,Matrix.mul_apply,e]
  intro _
  ext j l
  simp [S,Y,Matrix.mul_apply,e,Matrix.one_apply]

#print axioms matching
end
end RectangularH3.U2Jan.Relay.Plan
