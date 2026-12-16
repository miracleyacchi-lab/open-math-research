import GenuinePairs37
import FluxAffine39

/-! Partial matched probes. A roomier-than-necessary residual need not be
completed: retain an explicit arbitrary-dimensional head for later probes.
A line bound on the output suffices for each two-row drop. -/
namespace RectangularH3.TwoProbe
open Module Submodule
variable {K V W I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem retract_space (Y : Submodule K V) :
    ∃ R : V →ₗ[K] Y, ∀ y : Y, R y.val = y := by
  obtain ⟨R,hR⟩ := Y.subtype.exists_leftInverse_of_injective Y.ker_subtype
  exact ⟨R,fun y => DFunLike.congr_fun hR y⟩

theorem Sieve.leftover {F : I → Submodule K V} {M : J → V →ₗ[K] W}
    (A : Sieve F M) [Nonempty J] [FiniteDimensional K V] (X : Submodule K V)
    {d t : ℕ} (h₀ : ∀ i,finrank K (F i)≤t) (h : finrank K X≤t+2*d) :
    ∃ (τ : Fin d → J) (Y : Submodule K V),Y≤X ∧ finrank K Y≤t ∧
      ∀ x∈X, (∀ i,M (τ i) x=0) → x∈Y := by
  classical
  induction d generalizing X with
  | zero => exact ⟨Fin.elim0,X,le_rfl,by omega,fun _ hx _ => hx⟩
  | succ d ih =>
    by_cases l : finrank K X≤t
    · exact ⟨fun _ => Classical.arbitrary J,X,le_rfl,l,fun _ hx _ => hx⟩
    have ne : X≠⊥ := by
      intro hx
      rw [hx,finrank_bot] at l
      omega
    obtain ⟨x,hx,hx'⟩ := pick ne
    obtain ⟨i,hi⟩ := A.cover x hx'
    obtain ⟨j,hj,hj'⟩ := A.choose_probe hi hx' X
    rcases hj' with hsmall | ⟨y,hy,hy'⟩
    · exact False.elim (l ((Submodule.finrank_mono hsmall).trans (h₀ i)))
    have ht := twice (M j) hx hy hj hy'
    obtain ⟨τ,Y,hY,hY',hτ⟩ := ih (X⊓LinearMap.ker (M j)) (by omega)
    refine ⟨Fin.cons j τ,Y,hY.trans inf_le_left,hY',fun v hv h' => hτ v ⟨hv,?_⟩ ?_⟩
    · exact LinearMap.mem_ker.mpr (by simpa using h' 0)
    · intro r
      simpa using h' r.succ

variable {B Z : Type*} [AddCommGroup B] [Module K B] [AddCommGroup Z] [Module K Z]
  [Nonempty I] [FiniteDimensional K B] [FiniteDimensional K V] [FiniteDimensional K Z]
  {U V' : V →ₗ[K] Module.Dual K B} {t : I → K} {y : I → B}

theorem Contact.retain (H : Contact U V' t y) (X : Submodule K (Z →ₗ[K] V))
    {d n : ℕ} (hn : 0<n) (hz : finrank K Z≤n) (h : finrank K X≤n+2*d) :
    ∃ (b : Fin d → B) (z : Fin d → Z) (Y : Submodule K (Z →ₗ[K] V)),
      Y≤X ∧ finrank K Y≤n ∧
      ∀ f∈X, (∀ i,U (f (z i)) (b i)=0 ∧ V' (f (z i)) (b i)=0) → f∈Y := by
  have ha (i : Label K Z V) : finrank K (Label.cell i)≤n := by
    cases i with
    | pure u hu => exact (rank_fiber u hu).trans hz
    | rich f hf =>
      rw [Label.cell,finrank_span_singleton (rich_nonzero hf)]
      exact hn
  obtain ⟨τ,Y,hY,hY',hp⟩ := H.directions.sieve.leftover X ha h
  refine ⟨fun i => (Module.evalEquiv K B).symm (τ i).1,fun i => (τ i).2,
    Y,hY,hY',fun f hf hm => hp f hf ?_⟩
  intro i
  have hmi := hm i
  simp only [Module.apply_evalEquiv_symm_apply] at hmi
  exact Prod.ext hmi.1 hmi.2

#print axioms Sieve.leftover
#print axioms Contact.retain
end RectangularH3.TwoProbe

/-! Force d provisional H pivots in general position on U while reducing
the head. The same d middle vectors then control each of the s tail
columns; one and the same final middle vector suffices on all of them. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split
noncomputable section
open Module Submodule
variable {K d n : ℕ} {I B Z : Type*}
  [AddCommGroup B] [Module ℂ B] [AddCommGroup Z] [Module ℂ Z]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ Z]
abbrev Vec (K : ℕ) := Fin K → ℂ
variable (U W : Vec K →ₗ[ℂ] Module.Dual ℂ B)

def mark (x : Fin d → B) : Vec K →ₗ[ℂ] (Fin d → ℂ) where
  toFun v i := U v (x i)
  map_add' := by intro a b; funext i; simp
  map_smul' := by intro a b; funext i; simp

def point (b : B) : Vec K →ₗ[ℂ] ℂ × ℂ where
  toFun v := (U v b,W v b)
  map_add' := by intro a b; simp
  map_smul' := by intro a b; ext <;> simp

def pack (x : Fin d → B) (z : Fin d → Z) :
    (Z →ₗ[ℂ] Vec K) →ₗ[ℂ] (Fin d → ℂ × ℂ) where
  toFun f i := point U W (x i) (f (z i))
  map_add' := by intro a b;funext i; exact map_add _ _ _
  map_smul' := by intro a b;funext i; exact map_smul (point U W (x i)) a (b (z i))

variable {U W} {t : I → ℂ} {y : I → B} [Nonempty I]

theorem mark_exists (H : TwoProbe.Contact U W t y) (hd : d≤K) :
    ∃ x : Fin d → B,Function.Surjective (mark U x) := by
  obtain ⟨R,hR⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr H.injective)
  let x : Fin d → B := fun i => (Module.evalEquiv ℂ B).symm
    ((LinearMap.proj (Fin.castLE hd i)).comp R)
  refine ⟨x,fun v => ?_⟩
  let w : Vec K := fun i => if h : i.val<d then v ⟨i.val,h⟩ else 0
  refine ⟨w,?_⟩
  funext i
  change U w (x i)=v i
  unfold x
  rw [Module.apply_evalEquiv_symm_apply]
  have hr : R (U w)=w := DFunLike.congr_fun hR w
  simp [hr,w]

theorem keep_onto (H : TwoProbe.Contact U W t y) (hd : d≤K)
    (X : Submodule ℂ (Z →ₗ[ℂ] Vec K)) (hn : 0<n) (hz : finrank ℂ Z≤n)
    (h : finrank ℂ X≤n+2*d) :
    ∃ (x : Fin d → B) (z : Fin d → Z),Function.Surjective (mark U x) ∧
      finrank ℂ (X⊓LinearMap.ker (pack U W x z) : Submodule ℂ (Z →ₗ[ℂ] Vec K))≤n := by
  obtain ⟨b,z,Y,_,hy,hY⟩ := H.retain X hn hz h
  obtain ⟨R,hR⟩ := TwoProbe.retract_space (K:=ℂ) (V:=Z →ₗ[ℂ] Vec K) Y
  let M := fun x : Fin d → B => ((pack U W x z).prod R).comp X.subtype
  have hP : Regular (fun x => ∀ f,M x f=0 → f=0) := by
    apply incl_open (V:=↥X) (W:=(Fin d → ℂ × ℂ) × ↥Y) (U:=Fin d → B) M
    intro x x' e v
    change M (line e x x') v=M x v+e • (M x' v-M x v)
    apply Prod.ext
    · funext i
      apply Prod.ext <;> simp [M,pack,point,line]
    · simp [M]
      exact Or.inr (sub_self (R v.val))
  have hp : ∃ x,∀ f,M x f=0 → f=0 := by
    refine ⟨b,fun f hf => ?_⟩
    have hy' : f.val∈Y := by
      apply hY f.val f.property
      intro i
      have he : point U W (b i) (f.val (z i))=0 := congrFun (congrArg Prod.fst hf) i
      exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    have hr : R f.val=⟨f.val,hy'⟩ := hR ⟨f.val,hy'⟩
    apply Subtype.ext
    exact congrArg (fun p : Y => p.val) (hr.symm.trans (congrArg Prod.snd hf))
  obtain ⟨x,hx,hx'⟩ := force_all hP hp (fun _ : Unit => mark (d:=d) U)
    (fun _ x y e v => by funext i; simp [mark,line]) (fun _ => mark_exists H hd)
  refine ⟨x,z,hx' (),?_⟩
  let T := X⊓LinearMap.ker (pack U W x z)
  have hi : Function.Injective (R.comp T.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have he := hx ⟨f.val,f.property.1⟩ (Prod.ext (LinearMap.mem_ker.mp f.property.2) hf)
    exact Subtype.ext (congrArg (fun p : X => p.val) he)
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans hy

theorem tail (H : TwoProbe.Contact U W t y) (hd : d+2≤K)
    (x : Fin d → B) (hx : Function.Surjective (mark U x)) :
    ∃ b : B,finrank ℂ (LinearMap.ker (mark U x) ⊓ LinearMap.ker (point U W b) :
      Submodule ℂ (Vec K))≤K-d-2 := by
  let T := LinearMap.ker (mark U x)
  have ht : d+finrank ℂ T=K := by
    have e := (mark U x).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hx,finrank_top,finrank_pi,Fintype.card_fin] at e
    simpa [T,Vec] using e
  obtain ⟨v,hv,hv'⟩ := TwoProbe.pick (Y:=T) (by intro he;rw [he,finrank_bot] at ht;omega)
  obtain ⟨w,hw,hw'⟩ : ∃ w∈T,w∉ℂ ∙ v := by
    by_contra! h
    have he := Submodule.finrank_mono (show T≤ℂ ∙ v from fun _ hi => h _ hi)
    rw [finrank_span_singleton hv'] at he
    omega
  obtain ⟨p,hp,hp'⟩ := H.directions.pair hv' hw'
  let b := (Module.evalEquiv ℂ B).symm p
  have h (z : Vec K) : point U W b z=TwoProbe.dualPair U W z p := by
    simp [point,TwoProbe.dualPair,b,Module.apply_evalEquiv_symm_apply]
  have he := TwoProbe.twice (point U W b) hv hw (by rw [h];exact hp) (by rw [h,h];exact hp')
  unfold T at he ht
  exact ⟨b,by omega⟩

#print axioms mark_exists
#print axioms keep_onto
#print axioms tail
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split
