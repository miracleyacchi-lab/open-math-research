import BilCore28

/-! A matrix of genuine opposed radial, direct and completion rows whose
coefficients are linear in the two middle families. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open scoped BigOperators
variable {l m : ℕ} {P : Type*} [Fintype P]

abbrev Address (l m : ℕ) (P : Type*) := (Fin l ⊕ Fin l ⊕ Fin m) × P
abbrev Output (l m : ℕ) := (Fin l × Fin m) ⊕ Fin m ⊕ Fin m ⊕ (Fin m × Fin m)
abbrev Input (l m : ℕ) (P : Type*) := Address l m P → ℂ
abbrev part0 (v : Input l m P) (r : Fin l) : P → ℂ := fun p => v (.inl r,p)
abbrev part1 (v : Input l m P) (r : Fin l) : P → ℂ := fun p => v (.inr (.inl r),p)
abbrev part2 (v : Input l m P) (i : Fin m) : P → ℂ := fun p => v (.inr (.inr i),p)
def join (f g : Fin l → P → ℂ) (A : Fin m → P → ℂ) : Input l m P :=
  fun a => (a.1.elim f (Sum.elim g A)) a.2

def coord (y : P → ℂ) (a : Fin l ⊕ Fin l ⊕ Fin m) : Input l m P →ₗ[ℂ] ℂ :=
  ∑ p, y p • LinearMap.proj (a,p)
def row0 (z : Fin l → ℂ) (y : P → ℂ) : Input l m P →ₗ[ℂ] ℂ :=
  ∑ r, z r • coord y (.inl r)
def row1 (z : Fin l → ℂ) (y : P → ℂ) : Input l m P →ₗ[ℂ] ℂ :=
  ∑ r, z r • coord y (.inr (.inl r))

theorem coord_eval (y : P → ℂ) (a : Fin l ⊕ Fin l ⊕ Fin m) (v : Input l m P) :
    coord y a v = read y (fun p => v (a,p)) := by
  simp only [coord,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply,read]
theorem row0_eval (z : Fin l → ℂ) (y : P → ℂ) (v : Input l m P) :
    row0 z y v=sample z y (part0 v) := by
  simp only [row0,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,coord_eval,sample]
theorem row1_eval (z : Fin l → ℂ) (y : P → ℂ) (v : Input l m P) :
    row1 z y v=sample z y (part1 v) := by
  simp only [row1,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,coord_eval,sample]

variable (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ) (u : ℕ) (y Y : Fin m → P → ℂ)
def system : Input l m P →ₗ[ℂ] (Output l m → ℂ) :=
  LinearMap.pi fun a => a.elim
    (fun r => coord (Y r.2) (.inl r.1) + t r.2 • coord (Y r.2) (.inr (.inl r.1)))
    (fun b => b.elim (fun i => row0 (z i) (y i)) (fun c =>
      c.elim (fun i => row1 (z i) (y i))
        (fun e => diff u (t e.2) (t e.1) • row0 (z e.1) (y e.2) - coord (y e.2) (.inr (.inr e.1)))))

theorem equations (v : Input l m P) :
    system t z u y Y v=0 ↔
    (∀ r i, read (Y i) (part0 v r)+t i*read (Y i) (part1 v r)=0) ∧
    (∀ i, sample (z i) (y i) (part0 v)=0) ∧
    (∀ i, sample (z i) (y i) (part1 v)=0) ∧
    (∀ i j, diff u (t j) (t i) * sample (z i) (y j) (part0 v) = read (y j) (part2 v i)) := by
  constructor
  · intro h
    refine ⟨fun r i => ?_,fun i => ?_,fun i => ?_,fun i j => ?_⟩
    · simpa [system,coord_eval] using congrFun h (.inl (r,i))
    · simpa [system,row0_eval] using congrFun h (.inr (.inl i))
    · simpa [system,row1_eval] using congrFun h (.inr (.inr (.inl i)))
    · simpa [system,coord_eval,row0_eval,sub_eq_zero] using congrFun h (.inr (.inr (.inr (i,j))))
  · rintro ⟨hr,hf,hg,ha⟩
    funext a
    rcases a with ⟨r,i⟩|i|i|⟨i,j⟩
    · simpa [system,coord_eval] using hr r i
    · simpa [system,row0_eval] using hf i
    · simpa [system,row1_eval] using hg i
    · simpa [system,coord_eval,row0_eval,sub_eq_zero] using ha i j

theorem bilateral_iff : Bilateral t z u y Y ↔ ∀ v, system t z u y Y v=0 → v=0 := by
  constructor
  · intro h v hv
    obtain ⟨hr,hf,hg,ha⟩ := (equations _ _ _ _ _ _).mp hv
    obtain ⟨h₀,h₁,h₂⟩ := h _ _ _ hr hf hg ha
    funext a
    rcases a with ⟨r|r|i,p⟩
    · exact congrFun (congrFun h₀ r) p
    · exact congrFun (congrFun h₁ r) p
    · exact congrFun (congrFun h₂ i) p
  · intro h f g A hr hf hg ha
    have hv := h (join f g A) ((equations _ _ _ _ _ _).mpr ⟨hr,hf,hg,ha⟩)
    exact ⟨funext fun r => funext fun p => congrFun hv (.inl r,p),
      funext fun r => funext fun p => congrFun hv (.inr (.inl r),p),
      funext fun i => funext fun p => congrFun hv (.inr (.inr i),p)⟩

#print axioms bilateral_iff
end
end RectangularH3.Four.Bins.Shape.Opposite
