import U2Speed77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 30000
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {m p d h : ℕ}

def project54 (H : Submodule ℂ Y) (φ : C m →ₗ[ℂ] Y) (s : C m) (x : ℂ) :=
  (H.mkQ.comp φ).comp (diagonal (weight s x))

theorem projected_dim (H : Submodule ℂ Y) (φ : C m →ₗ[ℂ] Y) (s : C m) (x : ℂ)
    (W : Submodule ℂ (C m)) :
    finrank ℂ ↥(W.map (project54 H φ s x)) =
      rankAt H ((W.map (diagonal (weight s x))).map φ) := by
  unfold rankAt project54
  have e : W.map ((H.mkQ.comp φ).comp (diagonal (weight s x))) =
      ((W.map (diagonal (weight s x))).map φ).map H.mkQ := by
    ext t
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨_,⟨_,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
    rintro ⟨_,⟨_,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
    exact ⟨w,hw,rfl⟩
  rw [e]

def Motion (U V H : Submodule ℂ Y) (p d h : ℕ) (s : C m) (x y : ℂ) :=
  ∃ (W E : Submodule ℂ (C m)) (φ : C m →ₗ[ℂ] Y),
    E≤W ∧ finrank ℂ ↥W=d ∧ finrank ℂ ↥E=h ∧ (∀w∈W,Supp p w) ∧
    (∀ i : Fin m, Pi.single i (1:ℂ)∉W) ∧
    Function.Injective φ ∧ φ.range=U ∧ W.map φ=U ⊓ V ∧
    finrank ℂ ↥(W.map (project54 H φ s x))=d ∧
    finrank ℂ ↥(W.map (project54 H φ s y))=d-h ∧
    (∀ w∈W, project54 H φ s y w=0 ↔ w∈E) ∧
    ∀ (s' : C m), (∀ i : Fin m,i.val<p → s' i=s i) →
      ∀ (η : ℂ), η≠0 → ∀ w∈W, ∀ u : Fin m,
       (u.val<p → eval54 (H.mkQ.comp φ) s' (speed p η) w u=0) ∧
       (p≤u.val → η • eval54 (H.mkQ.comp φ) s' (speed p η) w u =
          -project54 H φ s (s' u) w) ∧
       (p≤u.val → s' u=y → (eval54 (H.mkQ.comp φ) s' (speed p η) w u=0 ↔ w∈E))

theorem motion {U V H : Submodule ℂ Y} {s : C m} {x y : ℂ} (sl : Slopes s x y)
    (g : Incidence U V H p d h s x y) : Motion U V H p d h s x y := by
  obtain ⟨W,E,sub,dw,de,su,ax,_,_,φ,hi,hu,hv,em,meet,r0,rs⟩ := g
  have kn (w : C m) (w0 : w∈W) : project54 H φ s y w=0 ↔ w∈E := by
    let D := diagonal (weight s y)
    have hd : Function.Injective D := inj _ (fun i => inv_ne_zero (sub_ne_zero.mpr (sl.2.2.1 i)))
    change H.mkQ (φ (D w))=0 ↔ _
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    constructor
    · intro h0
      have m0 : φ (D w) ∈ (W.map D).map φ ⊓ H := ⟨⟨_,⟨w,w0,rfl⟩,rfl⟩,h0⟩
      rw [meet] at m0
      obtain ⟨_,⟨v,hv,rfl⟩,eq⟩ := m0
      exact hd (hi eq) ▸ hv
    intro ew
    exact (em (show φ (D w) ∈ (E.map D).map φ from ⟨_,⟨w,ew,rfl⟩,rfl⟩)).2
  refine ⟨W,E,φ,sub,dw,de,su,ax,hi,hu,hv,(projected_dim H φ s x W).trans r0,
    (projected_dim H φ s y W).trans rs,kn,?_⟩
  intro s' es η ne w hw u
  have mov (b : p≤u.val) : η • eval54 (H.mkQ.comp φ) s' (speed p η) w u =
          -project54 H φ s (s' u) w := move54 _ s _ _ _ _ (su w hw) b ne es
  refine ⟨basic54 _ _ _ _ _ (su w hw),mov,?_⟩
  intro b ey
  have k := mov b
  rw [ey] at k
  rw [←kn w hw]
  have t := congrArg (fun x => x=0) k
  simp only [smul_eq_zero,or_iff_right ne,neg_eq_zero] at t
  exact Iff.of_eq t

#print axioms motion
end
end RectangularH3.U2Jan.High77
