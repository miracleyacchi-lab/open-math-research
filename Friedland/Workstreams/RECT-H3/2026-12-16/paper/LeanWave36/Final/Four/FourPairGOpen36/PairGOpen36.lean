import PairGActual36

/-! The G projection need not be guessed in generic position. One
witness suffices, even if its two projections have small rank or zeros.
All the marked third coefficients are held fixed during the intersection. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins Bins.Shape Bins.Shape.Opposite
open scoped BigOperators
variable {E S K : Type*} [Fintype S] {p l : ℕ}

abbrev Leftovers (S : Type*) (l : ℕ) := (S → Fin l → ℂ) × (S → ℂ)
abbrev RegularData (E S : Type*) (l : ℕ) := Double E (Fin l → ℂ) × Leftovers S l
abbrev FreeData (S : Type*) (p l : ℕ) := (Cell p l → ℂ) × Leftovers S l
abbrev Answers (K : Type*) := (K → ℂ) × (K → ℂ) × (K × K → ℂ)

def firstEval (w : E ⊕ S → ℂ) (z : Fin l → ℂ) : RegularData E S l →ₗ[ℂ] ℂ where
  toFun a := a.1.1 (w ∘ Sum.inl) z
  map_add' := by intro a b; rfl
  map_smul' := by intro a b; rfl

def secondEval (w : E ⊕ S → ℂ) (z : Fin l → ℂ) (u : S → ℂ) :
    RegularData E S l →ₗ[ℂ] ℂ where
  toFun a := a.1.2 (w ∘ Sum.inl) z +
    (∑ s,w (.inr s) * ∑ i,z i * a.2.1 s i) + ∑ s,u s * (w (.inr s) * a.2.2 s)
  map_add' := by
    intro a b
    simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply,Pi.add_apply,mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro a b
    simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul,mul_add,Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    · exact Finset.sum_congr rfl (fun _ _ => by ring)

variable (T : K → ℂ) (W : K → E ⊕ S → ℂ) (z : K → Fin l → ℂ)
    (u : K → S → ℂ) (r : ℕ)

def readAll : RegularData E S l →ₗ[ℂ] Answers K :=
  (LinearMap.pi (fun i => firstEval (W i) (z i))).prod
    ((LinearMap.pi (fun i => secondEval (W i) (z i) (u i))).prod
      (LinearMap.pi fun q : K × K =>
        diff r (T q.2) (T q.1) • secondEval (W q.2) (z q.1) (u q.1)))

def auxiliary : (K → Trial (E ⊕ S)) →ₗ[ℂ] Answers K where
  toFun L := (0,0,fun q => L q.1 (W q.2))
  map_add' := by intro a b; simp [Prod.mk_add_mk];rfl
  map_smul' := by intro a b; simp [Prod.smul_mk];rfl

variable [Fintype E]

def fullG (Q : Projection E p) :=
  ((LinearMap.range (auxiliary W)).mkQ.comp (readAll T W z u r)).comp
    ((pairSheet Q).prodMap (LinearMap.id (R:=ℂ) (M:=Leftovers S l)))

theorem fullG_iff (Q : Projection E p) (a : FreeData S p l) :
    fullG T W z u r Q a=0 ↔
    (∀ i,freeA Q a.1 (W i) (z i)=0) ∧
    (∀ i,freeB Q a.1 a.2.1 a.2.2 (W i) (z i) (u i)=0) ∧
    (∃ L : K → Trial (E ⊕ S), ∀ i j, diff r (T j) (T i) *
      freeB Q a.1 a.2.1 a.2.2 (W j) (z i) (u i)=L i (W j)) := by
  rw [fullG,LinearMap.comp_apply,LinearMap.comp_apply,←LinearMap.mem_ker,
    Submodule.ker_mkQ,LinearMap.mem_range]
  constructor
  · rintro ⟨L,hL⟩
    exact ⟨fun i => congrFun (congrArg Prod.fst hL.symm) i,
      fun i => congrFun (congrArg (fun x => x.2.1) hL.symm) i,L,
      fun i j => congrFun (congrArg (fun x => x.2.2) hL.symm) (i,j)⟩
  · rintro ⟨ha,hb,L,hL⟩
    refine ⟨L,Prod.ext (funext (fun i => (ha i).symm)) (Prod.ext (funext (fun i => (hb i).symm)) ?_)⟩
    exact funext (fun q => (hL q.1 q.2).symm)

theorem roomG_iff (Q : Projection E p) :
    RoomG Q T W z u r ↔ ∀ a : FreeData S p l,fullG T W z u r Q a=0 → a=0 := by
  constructor
  · intro h a ha
    obtain ⟨h₁,h₂,h₃⟩ := (fullG_iff T W z u r Q a).mp ha
    obtain ⟨hx,hy,hz⟩ := h _ _ _ h₁ h₂ h₃
    exact Prod.ext hx (Prod.ext hy hz)
  · intro h x y a hx hy ha
    have he := h (x,y,a) ((fullG_iff T W z u r Q _).mpr ⟨hx,hy,ha⟩)
    exact ⟨congrArg Prod.fst he,congrArg (fun x => x.2.1) he,congrArg (fun x => x.2.2) he⟩

theorem free_G (Q : Projection E p) (h : RoomG Q T W z u r) :
    Contact.Generic (fun q : Vars E p → ℂ => RoomG (project q) T W z u r) := by
  have cov (a : FreeData S p l) :
      Vary (fun q : Vars E p → ℂ => fullG T W z u r (project q) a) := by
    have hv := slopes_vary (id : Vars E p → Vars E p)
    have hf := hv.comp (factorSheet (P:=E) a.1 0)
    have hg := hv.comp (factorSheet (P:=E) a.1 1)
    exact (((hf.prod hg).prod (Vary.fixed a.2)).comp (readAll T W z u r)).comp
      (LinearMap.range (auxiliary W)).mkQ
  exact (Vary.universal (fun q => fullG T W z u r (project q)) cov (encode Q)
    ((roomG_iff T W z u r Q).mp h)).mono
      (fun q hq => (roomG_iff T W z u r (project q)).mpr hq)

theorem oneG {k m D δ : ℕ} (H : PairData k l m D δ)
    (τ : Fin δ → Fin (m-δ)) (hτ : Function.Injective τ)
    (Q : Projection H.Seat (k+1-δ)) (h : suppliesG H Q) : GoalG H τ (m+1+l) := by
  obtain ⟨T,W,z,u,r,hi,hw,h⟩ := h
  exact gateG H τ hτ ((free_G T W z u r Q h).mono
    (fun _ hx => ⟨T,W,z,u,r,hi,hw,hx⟩))

#print axioms fullG_iff
#print axioms roomG_iff
#print axioms free_G
#print axioms oneG
end
end RectangularH3.Four.Jet
