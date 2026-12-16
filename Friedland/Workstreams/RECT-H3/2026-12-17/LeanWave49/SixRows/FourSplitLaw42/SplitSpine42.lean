import SplitBody42
import OddIntersect29

/-! Move the donor head across the whole quotient without losing rank,
and make the unmarked ordinary H labels span the middle factor. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split
noncomputable section
open scoped BigOperators
variable {d s n h m l b r c i j : ℕ}

def synth (x : Fin m → Vec l) : Vec m →ₗ[ℂ] Vec l where
  toFun a := ∑ j,a j • x j
  map_add' := by intros;simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros;simp [Finset.smul_sum,smul_smul]

theorem synth_line (x x' : Fin m → Vec l) (e : ℂ) (a : Vec m) :
    synth (line e x x') a=synth x a + e • ((synth x'-synth x) a) := by
  simp only [synth,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sub_apply,
    ←Finset.sum_sub_distrib,Finset.smul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [line_app,line,smul_add,smul_comm (a _) e,smul_sub]

theorem synth_exists (hl : l≤m) :
    ∃ x : Fin m → Vec l, Function.Surjective (synth x) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hl
  refine ⟨Fin.append axis 0,fun a => ⟨Fin.append a 0,?_⟩⟩
  change (∑ j : Fin (l+r),Fin.append a 0 j • Fin.append axis 0 j)=a
  rw [Fin.sum_univ_add]
  funext i
  simp [Finset.sum_apply,axis]

theorem synth_span (x : Fin m → Vec l) (h : Function.Surjective (synth x)) :
    Submodule.span ℂ (Set.range x)=⊤ := by
  apply top_unique
  intro v _
  obtain ⟨a,rfl⟩ := h v
  change (∑ i : Fin m, a i • x i) ∈ Submodule.span ℂ (Set.range x)
  apply Submodule.sum_mem
  intro i _
  apply (Submodule.span ℂ (Set.range x)).smul_mem (a i)
  exact Submodule.subset_span (Set.mem_range_self i)

variable (ρ : Fin d ⊕ Fin s ⊕ Fin n ≃ Fin h)
variable (T : Fin r → ℂ) (V : Rate m) (z : Fin m → Vec l)
    (y : Fin m → Vec b) (Y : Fin r → Vec b) (B : Fin h → Vec b) (Z : Fin h → Vec l)

def withBody : Input l m (Fin b) →ₗ[ℂ]
    ((Rows l m r → ℂ) × (Fin h → ℂ × ℂ) × (Fin s × Fin d → ℂ)) :=
  (primary T V y Y z).prod ((LinearMap.pi fun i =>
    (row0 (Z i) (B i)).prod (row1 (Z i) (B i))).prod
    (LinearMap.pi fun a => row0 (Z (ρ (.inr (.inl a.1)))) (B (ρ (.inl a.2)))))

theorem withBody_eq : Body ρ T V z y Y B Z ↔
    ∀ v,withBody ρ T V z y Y B Z v=0 → v=0 := by
  constructor
  · intro h v hv
    obtain ⟨hr,hf,hg,ha⟩ := (primary_eq _ _ _ _ _ _).mp (congrArg Prod.fst hv)
    have hx := congrArg Prod.fst (congrArg Prod.snd hv)
    have hz := congrArg Prod.snd (congrArg Prod.snd hv)
    obtain ⟨h₀,h₁,h₂⟩ := h _ _ _ hr hf hg ha
      (fun i => ⟨(row0_eval _ _ _).symm.trans (congrArg Prod.fst (congrFun hx i)),
        (row1_eval _ _ _).symm.trans (congrArg Prod.snd (congrFun hx i))⟩)
      (fun i j => (row0_eval _ _ _).symm.trans (congrFun hz (i,j)))
    funext a
    rcases a with ⟨r|r|i,p⟩
    · exact congrFun (congrFun h₀ r) p
    · exact congrFun (congrFun h₁ r) p
    · exact congrFun (congrFun h₂ i) p
  · intro h f g A hr hf hg ha he hc
    have hv : withBody ρ T V z y Y B Z (join f g A)=0 := by
      refine Prod.ext ((primary_eq _ _ _ _ _ _).mpr ⟨hr,hf,hg,ha⟩) (Prod.ext ?_ ?_)
      · funext i
        exact Prod.ext ((row0_eval _ _ _).trans (he i).1) ((row1_eval _ _ _).trans (he i).2)
      funext a
      exact (row0_eval _ _ _).trans (hc a.1 a.2)
    have e := h _ hv
    exact ⟨funext fun r => funext fun p => congrFun e (.inl r,p),
      funext fun r => funext fun p => congrFun e (.inr (.inl r),p),
      funext fun i => funext fun p => congrFun e (.inr (.inr i),p)⟩

def baseLabel (e : Fin b ≃ Fin s ⊕ Fin n) (j : Fin b) := ρ (.inr (e j))

theorem reinforce (e : Fin b ≃ Fin s ⊕ Fin n) (hl : l≤m)
    (h : Body ρ T V z y Y B Z) :
    ∃ z' B', Body ρ T V z' y Y B' Z ∧
      Function.Surjective (synth z') ∧
      Submodule.span ℂ (Set.range (fun i => B' (baseLabel ρ e i)))=⊤ := by
  have H : Regular (fun x =>
      ∀ v,withBody ρ T V x y Y B Z v=0 → v=0) := by
    apply incl_open
    intro a a' f v
    apply Prod.ext
    · funext i
      rcases i with ⟨i,j⟩|i|i|⟨i,j⟩ <;>
        simp [withBody,primary,coord_eval,row0_eval,row1_eval,line_app,third_line]
      ring
    simp [withBody]
  obtain ⟨z',hz,hz'⟩ := force_all H ⟨z,(withBody_eq _ _ _ _ _ _ _ _).mp h⟩
    (fun _ : Unit => synth) (fun _ => synth_line) (fun _ => synth_exists hl)
  have G : Regular (fun x =>
      ∀ v,withBody ρ T V z' y Y x Z v=0 → v=0) := by
    apply incl_open
    intro a a' f v
    apply Prod.ext
    · simp [withBody]
    apply Prod.ext
    · funext i
      simp [withBody,row0_eval,row1_eval,line_app,sample_line]
    funext p
    simp [withBody,row0_eval,line_app,sample_line]
  obtain ⟨B',hB,hB'⟩ := force_all G ⟨B,hz⟩
    (fun (_ : Unit) X => synth (fun i => X (baseLabel ρ e i)))
    (fun _ _ _ => synth_line _ _) (fun _ => by
      obtain ⟨x,hx⟩ := synth_exists (le_refl b)
      refine ⟨assembly ρ 0 (fun i => x (e.symm (.inl i))) (fun j => x (e.symm (.inr j))),?_⟩
      have he : (fun i => assembly ρ (0 : Fin d → Vec b) (fun p => x (e.symm (.inl p)))
          (fun p => x (e.symm (.inr p))) (baseLabel ρ e i))=x := by
        funext i
        obtain ⟨i|i,rfl⟩ := e.symm.surjective i <;> simp [assembly,baseLabel]
      rw [he]
      exact hx)
  exact ⟨z',B',(withBody_eq _ _ _ _ _ _ _ _).mpr hB,hz' (),synth_span _ (hB' ())⟩

#print axioms synth_exists
#print axioms withBody_eq
#print axioms reinforce
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split
