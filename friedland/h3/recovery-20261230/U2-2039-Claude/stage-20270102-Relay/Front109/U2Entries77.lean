import U2Choice77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000
variable {m b d h : ℕ} {I J G : Type}

structure Flag54 (H : Submodule ℂ (C b)) (S : Slope54 m) where
  W : Submodule ℂ (C m)
  E : Submodule ℂ (C m)
  φ : C m →ₗ[ℂ] C b
  support : ∀w∈W,Supp S.p w
  kernel : ∀ w∈W, project54 H φ S.s S.y w=0 ↔ w∈E

def Made (U V H : Submodule ℂ (C b)) (S : Slope54 m) (d h : ℕ) :=
  ∃ f : Flag54 H S, f.E≤f.W ∧ finrank ℂ ↥f.W=d ∧ finrank ℂ ↥f.E=h ∧
    (∀ i : Fin m, Pi.single i (1:ℂ)∉f.W) ∧
    Function.Injective f.φ ∧ f.φ.range=U ∧ f.W.map f.φ=U ⊓ V ∧
    finrank ℂ ↥(f.W.map (project54 H f.φ S.s S.x))=d ∧
    finrank ℂ ↥(f.W.map (project54 H f.φ S.s S.y))=d-h

theorem made {U V H : Submodule ℂ (C b)} {S : Slope54 m}
    (hi : Incidence U V H S.p d h S.s S.x S.y) : Made U V H S d h := by
  obtain ⟨W,E,φ,e,dw,de,sup0,ax,inj0,ran,we,rx,ry,kn,_⟩ := motion S.sl hi
  exact ⟨⟨W,E,φ,sup0,kn⟩,e,dw,de,ax,inj0,ran,we,rx,ry⟩

structure Entry (J : Type) where
  m : ℕ
  b : ℕ
  H : Submodule ℂ (C b)
  S : Slope54 m
  f : Flag54 H S
  u : Fin m
  w : C m
  mem : w∈f.W
  v : C m
  A : C b →ₗ[ℂ] (J → ℂ)
  B : (C b ⧸ H) →ₗ[ℂ] (J → ℂ)
  fixed : J → ℂ

namespace Entry
variable (e : Entry J)

def slow := e.u.val<e.S.p ∨ (e.S.star=true ∧ e.u.val=e.S.p) ∧ e.w∈e.f.E

def flag : Bool := by classical exact decide (¬e.slow)

def row : Row54 Unit J :=
  ⟨e.m,e.S.p,e.S.vary,e.v,e.w,e.u,e.A.comp e.f.φ,
    e.B.comp (e.H.mkQ.comp e.f.φ),e.fixed,e.flag,e.f.support _ e.mem⟩

theorem zero (h : e.flag=false) (z : Unit → ℂ) : e.row.partB z=0 := by
  have slow : e.slow := by
    classical
    simpa [flag] using h
  change eval54 (e.B.comp (e.H.mkQ.comp e.f.φ)) (e.S.vary z) (speed e.S.p 1) e.w e.u=0
  rw [send54]
  rcases slow with b|⟨mark,ew⟩
  · rw [basic54 _ _ _ _ _ (e.f.support _ e.mem) b,map_zero]
  have eq := move54 (e.H.mkQ.comp e.f.φ) e.S.s (e.S.vary z) e.w e.u 1
    (e.f.support _ e.mem) (Nat.le_of_eq mark.2.symm) one_ne_zero (e.S.base z)
  rw [e.S.marked z e.u mark,one_smul] at eq
  have k := (e.f.kernel _ e.mem).mpr ew
  rw [eq]
  change e.B (-project54 e.H e.f.φ e.S.s e.S.y e.w)=0
  rw [k,neg_zero,map_zero]

theorem valid : e.row.Valid 0 :=
  ⟨e.S.reg,e.S.sep e.w (e.f.support _ e.mem) e.u,e.zero⟩

theorem fast_value (h : e.flag=true) :
    e.row.initial 0 =
      -e.B (project54 e.H e.f.φ e.S.s (e.S.vary 0 e.u) e.w) := by
  have far : e.S.p≤e.u.val := by
    by_contra! b
    have slow : e.slow := .inl b
    simp [flag,slow] at h
  have eq := move54 (e.H.mkQ.comp e.f.φ) e.S.s (e.S.vary 0) e.w e.u 1
    (e.f.support _ e.mem) far one_ne_zero (e.S.base 0)
  have k : e.row.fast=true := h
  rw [Row54.initial,if_pos k]
  change eval54 (e.B.comp (e.H.mkQ.comp e.f.φ)) (e.S.vary 0) (speed e.S.p 1) e.w e.u=_
  rw [one_smul] at eq
  rw [send54,eq,map_neg];rfl

end Entry

theorem return_all [Fintype I] [Fintype J] [Fintype G] (R : G → I → Entry J) :
    ∃ (z : Unit → ℂ) (η : ℂ), (∀ g i, Function.Injective ((R g i).S.vary z)) ∧
      η≠0 ∧ ∀ g,dim54 (fun i => (R g i).row.initial 0) ≤
        dim54 (fun i => (R g i).row.actual z η) :=
  restore54 (fun g i => (R g i).row) 0 (fun g i => (R g i).valid)
    (Often.all fun g => Often.all fun i => (R g i).S.distinct)

#print axioms made
#print axioms Entry.fast_value
#print axioms return_all
end
end RectangularH3.U2Jan.High77
