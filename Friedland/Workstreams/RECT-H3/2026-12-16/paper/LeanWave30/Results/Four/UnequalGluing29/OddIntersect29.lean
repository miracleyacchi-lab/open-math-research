import OddFrame29
import OddAgree29

/-! Actual ambient third labels can be chosen simultaneously.
Holding the two middle families fixed, use the two independent
ambient layout choices as endpoints of the same affine line. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym
noncomputable section
open scoped BigOperators
variable {l l' m n c : ℕ} {P : Type*} [Fintype P]
variable (t : Fin m → ℂ) (T : Fin n → ℂ) (Z : Fin m → Fin c → ℂ)
    (W : Fin n → Fin c → ℂ) (u : ℕ) (y : Fin m → P → ℂ) (Y : Fin n → P → ℂ)

def gate : Input c m P →ₗ[ℂ]
    ((Rows c m n → ℂ) × ((Fin n × (P → ℂ)) → ℂ × ℂ)) :=
  (matrix t T Z u y Y).prod (LinearMap.pi fun ip =>
    (row0 (W ip.1) ip.2).prod (row1 (W ip.1) ip.2))

theorem gate_zero (v : Input c m P) :
    gate t T Z W u y Y v=0 ↔ matrix t T Z u y Y v=0 ∧
      ∀ i p, sample (W i) p (part0 v)=0 ∧ sample (W i) p (part1 v)=0 := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h,fun i p => ?_⟩
    have hv := congrFun (congrArg Prod.snd h) (i,p)
    exact ⟨(row0_eval _ _ _).symm.trans (congrArg Prod.fst hv),
      (row1_eval _ _ _).symm.trans (congrArg Prod.snd hv)⟩
  · rintro ⟨h₀,h₁⟩
    apply Prod.ext h₀
    funext ⟨i,p⟩
    exact Prod.ext ((row0_eval _ _ _).trans (h₁ i p).1) ((row1_eval _ _ _).trans (h₁ i p).2)

theorem gate_iff : Complete t T Z W u y Y ↔ ∀ v, gate t T Z W u y Y v=0 → v=0 := by
  constructor
  · intro h v hv
    obtain ⟨hM,hw⟩ := (gate_zero _ _ _ _ _ _ _ _).mp hv
    obtain ⟨hr,hf,hg,ha⟩ := (equations _ _ _ _ _ _ _).mp hM
    obtain ⟨h₀,h₁,h₂⟩ := h _ _ _ hr hf hg ha hw
    funext a
    rcases a with ⟨r|r|i,p⟩
    · exact congrFun (congrFun h₀ r) p
    · exact congrFun (congrFun h₁ r) p
    · exact congrFun (congrFun h₂ i) p
  · intro h f g A hr hf hg ha hw
    have hv := h (join f g A) ((gate_zero _ _ _ _ _ _ _ _).mpr
      ⟨(equations _ _ _ _ _ _ _).mpr ⟨hr,hf,hg,ha⟩,hw⟩)
    exact ⟨funext fun r => funext fun p => congrFun hv (.inl r,p),
      funext fun r => funext fun p => congrFun hv (.inr (.inl r),p),
      funext fun i => funext fun p => congrFun hv (.inr (.inr i),p)⟩

theorem third_line (e : ℂ) (z w : Fin c → ℂ) (p : P → ℂ) (f : Fin c → P → ℂ) :
    sample (line e z w) p f=sample z p f+e*(sample w p f-sample z p f) := by
  simp only [sample,line,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    add_mul,sub_mul,mul_assoc,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.mul_sum]

theorem gate_line (e : ℂ) (Z' : Fin m → Fin c → ℂ) (W' : Fin n → Fin c → ℂ)
    (v : Input c m P) :
    gate t T (line e Z Z') (line e W W') u y Y v =
      gate t T Z W u y Y v + e • ((gate t T Z' W' u y Y - gate t T Z W u y Y) v) := by
  apply Prod.ext
  · funext a
    rcases a with ⟨r,i⟩|i|i|⟨i,j⟩ <;>
      simp [gate,matrix,coord_eval,row0_eval,row1_eval,line_app,third_line]
    ring
  · funext ⟨i,p⟩
    simp [gate,row0_eval,row1_eval,line_app,third_line]

theorem intersect (z : Fin m → Fin l → ℂ) (z' : Fin n → Fin l' → ℂ) (u' : ℕ)
    (h : Dual t T z u y Y) (h' : Dual T t z' u' Y y)
    (hc : c=n+l) (hc' : c=m+l') :
    ∃ (Z : Fin m → Fin c → ℂ) (W : Fin n → Fin c → ℂ),
      Complete t T Z W u y Y ∧ Complete T t W Z u' Y y := by
  classical
  obtain ⟨V,U,ha⟩ := ambient t T u y Y z h hc
  obtain ⟨R,S,hb⟩ := ambient T t u' Y y z' h' hc'
  obtain ⟨e,he,he'⟩ := two (gate t T V U u y Y) (gate t T S R u y Y)
    (gate T t U V u' Y y) (gate T t R S u' Y y)
    ((gate_iff _ _ _ _ _ _ _).mp ha) ((gate_iff _ _ _ _ _ _ _).mp hb)
  exact ⟨line e V S,line e U R,(gate_iff _ _ _ _ _ _ _).mpr
    (fun v hv => he v ((gate_line t T V U u y Y e S R v).symm.trans hv)),
    (gate_iff _ _ _ _ _ _ _).mpr
    (fun v hv => he' v ((gate_line T t U V u' Y y e R S v).symm.trans hv))⟩

#print axioms gate_iff
#print axioms gate_line
#print axioms intersect
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym
