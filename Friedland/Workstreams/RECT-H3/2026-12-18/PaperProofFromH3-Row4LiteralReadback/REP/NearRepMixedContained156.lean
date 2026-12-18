import NearRepForegroundActualPaired155
namespace RectangularH3.SmallWide.RepMixed156
open Matrix LinearMap Submodule
open scoped Matrix BigOperators
open RepForeground155
open RepChart153
noncomputable section
variable {P A J X : Type*} [Fintype P] [DecidableEq P] [Fintype A]
  [Fintype J] [Fintype X] [DecidableEq A] [DecidableEq X]

/-- The protected column occupies exactly its fixed pair of core labels. -/
def markCore : Matrix ((P×Bool)⊕A) P ℂ := pairedCore

/-- Extra derivative coordinates can be paired, single, or independently
placed in the remaining core rows. No 2d room is required. -/
def extraCore (C : Matrix A J ℂ) : Matrix ((P×Bool)⊕A) J ℂ :=
  Matrix.fromRows 0 C

def mixedCore (C : Matrix A J ℂ) : Matrix ((P×Bool)⊕A) (P⊕J) ℂ :=
  Matrix.fromCols markCore (extraCore C)

def rowScale {I D : Type*} (a : I→ℂ) (C : Matrix I D ℂ) : Matrix I D ℂ :=
  Matrix.of fun i j => a i*C i j

theorem rowScale_mulVec {I D : Type*} [Fintype D] (a : I→ℂ)
    (C : Matrix I D ℂ) (x : D→ℂ) (i : I) :
    (rowScale a C).mulVec x i=a i*C.mulVec x i := by
  change (∑ j,(a i*C i j)*x j)=_
  simpa [mul_assoc,Matrix.mulVec, dotProduct] using
    (Finset.mul_sum Finset.univ (fun j => C i j*x j) (a i)).symm

omit [Fintype A] [DecidableEq A] in
theorem mark_pair (u : P→ℂ) (p : P) (b : Bool) :
    (markCore : Matrix ((P×Bool)⊕A) P ℂ).mulVec u (.inl (p,b))=u p :=
  pairedCore_at u p b

omit [Fintype A] [DecidableEq A] in
theorem mark_tail (u : P→ℂ) (a : A) :
    (markCore : Matrix ((P×Bool)⊕A) P ℂ).mulVec u (.inr a)=0 :=
  pairedCore_spare u a

omit [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] in
theorem extra_pair (C : Matrix A J ℂ) (v : J→ℂ) (p : P) (b : Bool) :
    (extraCore C : Matrix ((P×Bool)⊕A) J ℂ).mulVec v (.inl (p,b))=0 := by
  simp [extraCore,Matrix.fromRows_mulVec]

omit [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] in
theorem extra_tail (C : Matrix A J ℂ) (v : J→ℂ) (a : A) :
    (extraCore C : Matrix ((P×Bool)⊕A) J ℂ).mulVec v (.inr a)=C.mulVec v a := by
  simp [extraCore,Matrix.fromRows_mulVec]

omit [Fintype A] [DecidableEq A] in
theorem mixed_pair (C : Matrix A J ℂ) (v : P⊕J→ℂ) (p : P) (b : Bool) :
    (mixedCore C).mulVec v (.inl (p,b))=v (.inl p) := by
  rw [mixedCore,Matrix.fromCols_mulVec,Pi.add_apply,mark_pair,extra_pair,add_zero]
  rfl

omit [Fintype A] [DecidableEq A] in
theorem mixed_tail (C : Matrix A J ℂ) (v : P⊕J→ℂ) (a : A) :
    (mixedCore (P:=P) C).mulVec v (.inr a)=C.mulVec (v ∘ Sum.inr) a := by
  rw [mixedCore,Matrix.fromCols_mulVec,Pi.add_apply,mark_tail,extra_tail,zero_add]

/- Exact actual two-label pole transversality. Each pair is used only
for the marked W' column; the complement stays on the leftover seats. -/
omit [Fintype A] [DecidableEq A] in
theorem whole_core_eq_mark {C : Matrix A J ℂ}
    {α β : ((P×Bool)⊕A)→ℂ}
    (hC : Function.Injective C.mulVec)
    (hα : ∀ i,α i≠0)
    (hdet : ∀ p : P,
      α (.inl (p,false))*β (.inl (p,true)) -
      α (.inl (p,true))*β (.inl (p,false)) ≠ 0)
    (x : P⊕J→ℂ) (u : P→ℂ)
    (e : (rowScale α (mixedCore C)).mulVec x=(rowScale β markCore).mulVec u) :
    x=0 := by
  have htail : C.mulVec (x ∘ Sum.inr)=C.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext a
    have h := congrFun e (.inr a)
    rw [rowScale_mulVec,rowScale_mulVec,mixed_tail,mark_tail,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (hα _)
  have hv := hC htail
  funext i
  rcases i with p|j
  · have e0 := congrFun e (.inl (p,false))
    have e1 := congrFun e (.inl (p,true))
    rw [rowScale_mulVec,rowScale_mulVec,mixed_pair,mark_pair] at e0 e1
    change x (.inl p)=0
    apply (mul_eq_zero.mp _).resolve_left (hdet p)
    linear_combination β (.inl (p,true))*e0-β (.inl (p,false))*e1
  · exact congrFun hv j

omit [Fintype A] [DecidableEq A] in
theorem mixed_core_eq_mark (C : Matrix A J ℂ)
    {β : ((P×Bool)⊕A)→ℂ} (hC : Function.Injective C.mulVec)
    (hβ : ∀ i,β i≠0) (v : J→ℂ) (u : P→ℂ)
    (e : (rowScale β (extraCore C)).mulVec v=(rowScale β markCore).mulVec u) :
    v=0 := by
  apply hC
  rw [Matrix.mulVec_zero]
  funext a
  have h := congrFun e (.inr a)
  rw [rowScale_mulVec,rowScale_mulVec,extra_tail,mark_tail,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (hβ _)

omit [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] in
theorem cauchy_pair_det (s₀ s₁ t₀ t₁ : ℂ)
    (h00 : s₀≠t₀) (h01 : s₀≠t₁) (h10 : s₁≠t₀) (h11 : s₁≠t₁)
    (hs : s₀≠s₁) (ht : t₀≠t₁) :
    (s₀-t₀)⁻¹*(s₁-t₁)⁻¹-(s₁-t₀)⁻¹*(s₀-t₁)⁻¹≠0 := by
  intro h
  field_simp [sub_ne_zero.mpr h00,sub_ne_zero.mpr h01,sub_ne_zero.mpr h10,
    sub_ne_zero.mpr h11] at h
  have e : (s₀-s₁)*(t₀-t₁)=0 := by linear_combination -h
  exact (mul_ne_zero (sub_ne_zero.mpr hs) (sub_ne_zero.mpr ht)) e

/- Literal extension by zero to the real exceptional label block. -/
omit [Fintype X] [DecidableEq X] in
theorem sourceCoreOnly_mulVec {I C : Type*} [Fintype C] (W : Matrix I C ℂ) (x : C→ℂ) :
    (sourceCoreOnly W : Matrix (I⊕X) C ℂ).mulVec x =
      Sum.elim (W.mulVec x) (fun _ => 0) := by
  change (Matrix.fromRows W (0 : Matrix X C ℂ)).mulVec x=_
  rw [Matrix.fromRows_mulVec,Matrix.zero_mulVec]
  rfl

def fixedExternalBank {I C : Type*} [DecidableEq I]
    (W : Matrix I C ℂ) (j : X) : Matrix (I⊕X) (Unit⊕C) ℂ :=
  Matrix.fromCols (oneLabel (Sum.inr j)) (sourceCoreOnly W)

/- A literal exceptional ordinary column and a true core list survive
modulo the fixed actual mark, not just modulo an unspecified defect plane. -/
omit [Fintype X] in
theorem fixed_external_bank_eq_mark
    {I C D : Type*} [DecidableEq I] [Fintype C] [Fintype D]
    (W : Matrix I C ℂ) (Z : Matrix I D ℂ) (j : X)
    (hW : ∀ x z, W.mulVec x=Z.mulVec z → x=0)
    (x : Unit⊕C→ℂ) (z : D→ℂ)
    (e : (fixedExternalBank W j).mulVec x=
      (sourceCoreOnly Z : Matrix (I⊕X) D ℂ).mulVec z) : x=0 := by
  rw [fixedExternalBank,Matrix.fromCols_mulVec,sourceCoreOnly_mulVec,
    sourceCoreOnly_mulVec] at e
  have hx := congrFun e (Sum.inr j)
  change (oneLabel (Sum.inr j)).mulVec (x ∘ Sum.inl) (Sum.inr j)+0=0 at hx
  rw [oneLabel_mulVec,if_pos rfl,add_zero] at hx
  have hc : W.mulVec (x ∘ Sum.inr)=Z.mulVec z := by
    funext i
    have hi := congrFun e (Sum.inl i)
    change (oneLabel (Sum.inr j)).mulVec (x ∘ Sum.inl) (Sum.inl i)+
      W.mulVec (x ∘ Sum.inr) i=Z.mulVec z i at hi
    rw [oneLabel_mulVec,if_neg (by simp),zero_add] at hi
    exact hi
  funext i
  rcases i with ⟨⟩|i
  · exact hx
  · exact congrFun (hW _ z hc) i

/-- The physical restriction of a saturated mark quotient is injective on
each bank, provided its *literal* source columns miss that given mark. -/
theorem physical_marked_bank_injective
    {B I K C D : Type*} [Fintype B] [Fintype I] [Fintype C] [Fintype D]
    (R : Matrix K B ℂ) (Y : Matrix B I ℂ)
    (A : Matrix I C ℂ) (Z : Matrix I D ℂ)
    (hY : Function.Injective Y.mulVec)
    (hR : LinearMap.ker R.mulVecLin=LinearMap.range (Y*Z).mulVecLin)
    (hA : ∀ x z,A.mulVec x=Z.mulVec z → x=0) :
    Function.Injective ((R*Y)*A).mulVec := by
  change Function.Injective ((R*Y)*A).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have h := LinearMap.mem_ker.mp hx
  change ((R*Y)*A).mulVec x=0 at h
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at h
  have he : Y.mulVec (A.mulVec x)∈LinearMap.range (Y*Z).mulVecLin := by
    rw [← hR]
    exact LinearMap.mem_ker.mpr h
  obtain ⟨z,hz⟩ := LinearMap.mem_range.mp he
  change (Y*Z).mulVec z=Y.mulVec (A.mulVec x) at hz
  rw [← Matrix.mulVec_mulVec] at hz
  exact hA _ z (hY hz).symm

def wholeCauchyBank {I : Type*} [DecidableEq I]
    (W : Matrix I J ℂ) (s : I→ℂ) (t : ℂ) (j : X) :
    Matrix (I⊕X) (Unit⊕J) ℂ :=
  fixedExternalBank (sourceCauchy s t W) j

/-- For one fixed real donor owner, the actual whole bank at t0 and
the actual mixed bank at t* both survive the same marked quotient.
The killed columns are exactly the actual D(t*)W' columns. -/
theorem actual_mixed_secondary_banks {B K : Type*} [Fintype B]
    (R : Matrix K B ℂ) (Y : Matrix B (((P×Bool)⊕A)⊕X) ℂ)
    (C : Matrix A J ℂ) (s : ((P×Bool)⊕A)→ℂ) (t₀ t₁ : ℂ)
    (hC : Function.Injective C.mulVec) (hs : Function.Injective s)
    (ht : t₀≠t₁) (h₀ : ∀ i,s i≠t₀) (h₁ : ∀ i,s i≠t₁)
    (hY : Function.Injective Y.mulVec)
    (hR : LinearMap.ker R.mulVecLin=LinearMap.range
      (Y*(sourceCoreOnly (sourceCauchy s t₁ markCore) :
        Matrix (((P×Bool)⊕A)⊕X) P ℂ)).mulVecLin) :
    (∀ j,Function.Injective ((R*Y)*wholeCauchyBank (mixedCore C) s t₀ j).mulVec) ∧
    (∀ j,Function.Injective ((R*Y)*wholeCauchyBank (extraCore C) s t₁ j).mulVec) := by
  have he (p : P) :
      (s (.inl (p,false))-t₀)⁻¹*(s (.inl (p,true))-t₁)⁻¹ -
      (s (.inl (p,true))-t₀)⁻¹*(s (.inl (p,false))-t₁)⁻¹ ≠ 0 :=
    cauchy_pair_det _ _ _ _ (h₀ _) (h₁ _) (h₀ _) (h₁ _)
      (fun e => by simpa using hs e) ht
  constructor <;> intro j <;> apply physical_marked_bank_injective R Y _ _ hY hR
  · intro x z hx
    apply fixed_external_bank_eq_mark _ _ j _ x z hx
    intro u v e
    exact whole_core_eq_mark hC
      (fun i => inv_ne_zero (sub_ne_zero.mpr (h₀ i))) he u v e
  · intro x z hx
    apply fixed_external_bank_eq_mark _ _ j _ x z hx
    intro u v e
    exact mixed_core_eq_mark C hC (fun i => inv_ne_zero (sub_ne_zero.mpr (h₁ i))) u v e

#print axioms actual_mixed_secondary_banks

/- The physical mark really has all d-r protected columns. -/
omit [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] in
theorem literal_mark_independent
    (s : ((P×Bool)⊕A)→ℂ) (t : ℂ) (h : ∀ i,s i≠t) :
    Function.Injective (sourceCoreOnly (sourceCauchy s t markCore) :
      Matrix (((P×Bool)⊕A)⊕X) P ℂ).mulVec := by
  intro u v e
  rw [sourceCoreOnly_mulVec,sourceCoreOnly_mulVec] at e
  funext p
  have he := congrFun e (.inl (.inl (p,false)))
  change (rowScale (fun i => (s i-t)⁻¹) markCore).mulVec u (.inl (p,false))=
    (rowScale (fun i => (s i-t)⁻¹) markCore).mulVec v (.inl (p,false)) at he
  rw [rowScale_mulVec,rowScale_mulVec,mark_pair,mark_pair] at he
  exact mul_left_cancel₀ (inv_ne_zero (sub_ne_zero.mpr (h _))) he

omit [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] in
theorem full_mark_misses_exception (C : Matrix A J ℂ)
    (hC : Function.Injective C.mulVec)
    (s : ((P×Bool)⊕A)→ℂ) (t : ℂ) (hs : Function.Injective s) (h : ∀ i,s i≠t) :
    Disjoint (LinearMap.range (sourceCoreOnly (mixedCore C) :
      Matrix (((P×Bool)⊕A)⊕X) (P⊕J) ℂ).mulVecLin)
      (LinearMap.range (sourceCoreOnly (sourceCauchy s t markCore) :
        Matrix (((P×Bool)⊕A)⊕X) P ℂ).mulVecLin) := by
  apply Submodule.disjoint_def.mpr
  intro u hu hz
  obtain ⟨x,hx⟩ := LinearMap.mem_range.mp hu
  obtain ⟨z,hz⟩ := LinearMap.mem_range.mp hz
  have he : (rowScale (fun _ => 1) (mixedCore C)).mulVec x=
      (rowScale (fun i => (s i-t)⁻¹) markCore).mulVec z := by
    funext i
    have e := congrFun (hx.trans hz.symm) (.inl i)
    change (sourceCoreOnly (mixedCore C) : Matrix (((P×Bool)⊕A)⊕X) (P⊕J) ℂ).mulVec x
        (.inl i)=(sourceCoreOnly (sourceCauchy s t markCore) :
          Matrix (((P×Bool)⊕A)⊕X) P ℂ).mulVec z (.inl i) at e
    rw [sourceCoreOnly_mulVec,sourceCoreOnly_mulVec] at e
    rw [rowScale_mulVec,one_mul]
    exact e
  have hd (p : P) :
      1*(s (.inl (p,true))-t)⁻¹ - 1*(s (.inl (p,false))-t)⁻¹ ≠ 0 := by
    simp only [one_mul,sub_ne_zero]
    intro e
    have hq : s (.inl (p,true))=s (.inl (p,false)) := by
      field_simp [sub_ne_zero.mpr (h (.inl (p,true))),
        sub_ne_zero.mpr (h (.inl (p,false)))] at e
      linear_combination -e
    simpa using hs hq
  have hx0 := whole_core_eq_mark hC (fun _ => one_ne_zero) hd x z he
  rw [← hx,hx0,map_zero]

#print axioms literal_mark_independent
#print axioms full_mark_misses_exception

/-- The primary projected test only uses the primary core, not the
whole primary owner. Its intersection is only required to lie in the
physical full intersection; equality for the core would be too strong. -/
theorem primary_core_misses_fixed_mark {B I H K D U : Type*}
    [Fintype B] [Fintype I] [Fintype H] [Fintype D] [Fintype U]
    (R : Matrix K B ℂ) (Yp : Matrix B I ℂ) (Ys : Matrix B H ℂ)
    (W : Matrix H D ℂ) (Z : Matrix H U ℂ)
    (hYp : Function.Injective Yp.mulVec) (hYs : Function.Injective Ys.mulVec)
    (hR : LinearMap.ker R.mulVecLin=LinearMap.range (Ys*Z).mulVecLin)
    (hinter : LinearMap.range Yp.mulVecLin ⊓ LinearMap.range Ys.mulVecLin ≤
      LinearMap.range (Ys*W).mulVecLin)
    (hmarks : Disjoint (LinearMap.range W.mulVecLin) (LinearMap.range Z.mulVecLin)) :
    Function.Injective (R*Yp).mulVec := by
  change Function.Injective (R*Yp).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have h : (R*Yp).mulVec x=0 := LinearMap.mem_ker.mp hx
  rw [← Matrix.mulVec_mulVec] at h
  have hm : Yp.mulVec x∈LinearMap.range (Ys*Z).mulVecLin := by
    rw [← hR]
    exact LinearMap.mem_ker.mpr h
  obtain ⟨z,hz⟩ := LinearMap.mem_range.mp hm
  change (Ys*Z).mulVec z=Yp.mulVec x at hz
  rw [← Matrix.mulVec_mulVec] at hz
  have hw : Yp.mulVec x ∈ LinearMap.range (Ys*W).mulVecLin :=
    hinter ⟨LinearMap.mem_range.mpr ⟨x,rfl⟩,LinearMap.mem_range.mpr ⟨Z.mulVec z,hz⟩⟩
  obtain ⟨v,hv⟩ := LinearMap.mem_range.mp hw
  change (Ys*W).mulVec v=Yp.mulVec x at hv
  rw [← Matrix.mulVec_mulVec] at hv
  have he : W.mulVec v=Z.mulVec z := hYs (hv.trans hz.symm)
  have hzero : Z.mulVec z=0 :=
    Submodule.disjoint_def.mp hmarks _ (LinearMap.mem_range.mpr ⟨v,he⟩)
      (LinearMap.mem_range.mpr ⟨z,rfl⟩)
  rw [hzero,Matrix.mulVec_zero] at hz
  change x=0
  exact hYp (hz.symm.trans (Matrix.mulVec_zero Yp).symm)

#print axioms primary_core_misses_fixed_mark


def MixedFgCols {Gp Gs : Type} (D J : Type) (w : ℕ) (g : Gp⊕(Gs⊕Unit)) : Type :=
  match g with
  | .inl _ => Unit⊕D
  | .inr (.inl _) => Unit⊕(Fin w⊕J)
  | .inr (.inr _) => Unit⊕J

instance {Gp Gs D J : Type} {w : ℕ} [Fintype D] [Fintype J]
    (g : Gp⊕(Gs⊕Unit)) : Fintype (MixedFgCols D J w g) := by
  rcases g with i|j|u <;> simp only [MixedFgCols] <;> infer_instance

/-- A local mixed foreground with actual coefficients and one receiving
projection. The primary core need only lie in its whole owner, and
its intersection with the secondary need only lie in the full mark.
The mixed spill label is exterior and all listed third
coordinates are independent. The marked secondary quotient is prescribed. -/
theorem actual_mixed_projected_foreground
    {m w n k : ℕ} {Dp : Type} {Ep A J X Gp Gs T : Type}
    [Fintype Dp] [DecidableEq Dp] [Fintype Ep] [DecidableEq Ep]
    [Fintype A] [DecidableEq A] [Fintype J] [Fintype X] [DecidableEq X]
    [Fintype Gp] [Fintype Gs] [DecidableEq T]
    (Yp : Matrix (Fin m) ((Dp×Bool)⊕Ep) ℂ)
    (Ys : Matrix (Fin m) (((Fin w×Bool)⊕A)⊕X) ℂ)
    (C : Matrix A J ℂ) (hC : Function.Injective C.mulVec)
    (sp : (Dp×Bool)⊕Ep→ℂ) (ss : (Fin w×Bool)⊕A→ℂ) (t₀ t₁ : ℂ)
    (hsp : Function.Injective sp) (hss : Function.Injective ss)
    (ht : t₀≠t₁) (h₀ : ∀ i,ss i≠t₀) (h₁ : ∀ i,ss i≠t₁)
    (hYp : Function.Injective Yp.mulVec) (hYs : Function.Injective Ys.mulVec)
    (hinter : LinearMap.range Yp.mulVecLin ⊓ LinearMap.range Ys.mulVecLin ≤
      LinearMap.range (Ys*(sourceCoreOnly (mixedCore C) :
        Matrix (((Fin w×Bool)⊕A)⊕X) (Fin w⊕J) ℂ)).mulVecLin)
    (ep : Gp→(Dp×Bool)⊕Ep) (es : Gs→X) (em : X) (τ : Gp⊕(Gs⊕Unit)↪T)
    (hdim : n+w=m) (hk : k≤n)
    (hkp : 1+Fintype.card Dp≤k) (hks : 1+(w+Fintype.card J)≤k) :
    ∃ Q : Matrix (Fin k) (Fin m) ℂ, Function.Surjective Q.mulVec ∧
      Q*(Ys*(sourceCoreOnly (sourceCauchy ss t₁ markCore) :
        Matrix (((Fin w×Bool)⊕A)⊕X) (Fin w) ℂ))=0 ∧
      let B : ∀ g : Gp⊕(Gs⊕Unit), Matrix (Fin k) (MixedFgCols Dp J w g) ℂ := fun g =>
        match g with
        | .inl i => primaryLiteral (Q*Yp) pairedCore sp (ep i)
        | .inr (.inl j) => (Q*Ys)*wholeCauchyBank (mixedCore C) ss t₀ (es j)
        | .inr (.inr _) => (Q*Ys)*wholeCauchyBank (extraCore C) ss t₁ em
      Function.Injective (literalThirdSlots τ B).mulVec := by
  let Z := (sourceCoreOnly (sourceCauchy ss t₁ markCore) :
    Matrix (((Fin w×Bool)⊕A)⊕X) (Fin w) ℂ)
  have hZi : Function.Injective (Ys*Z).mulVec := by
    intro x y e
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at e
    exact literal_mark_independent ss t₁ h₁ (hYs e)
  obtain ⟨R,hR,hker,hkill⟩ := quotient_of_literal_mark (n:=n) (Ys*Z) hZi hdim
  have hprim := primary_core_misses_fixed_mark R Yp Ys
    (sourceCoreOnly (mixedCore C)) Z hYp hYs hker hinter
    (full_mark_misses_exception C hC ss t₁ hss h₁)
  have hsec := actual_mixed_secondary_banks R Ys C ss t₀ t₁ hC hss ht h₀ h₁ hYs hker
  let B : ∀ g : Gp⊕(Gs⊕Unit), Matrix (Fin n) (MixedFgCols Dp J w g) ℂ := fun g =>
    match g with
    | .inl i => primaryEnlarged (R*Yp) pairedCore (ep i)
    | .inr (.inl j) => (R*Ys)*wholeCauchyBank (mixedCore C) ss t₀ (es j)
    | .inr (.inr _) => (R*Ys)*wholeCauchyBank (extraCore C) ss t₁ em
  have hi (g : Gp⊕(Gs⊕Unit)) : Function.Injective (B g).mulVec := by
    rcases g with i|j|u
    · change Function.Injective (primaryEnlarged (R*Yp) pairedCore (ep i)).mulVec
      unfold primaryEnlarged
      rw [← Matrix.mul_fromCols]
      intro x y e
      rw [← Matrix.mulVec_mulVec x (R*Yp) _,← Matrix.mulVec_mulVec y (R*Yp) _] at e
      exact paired_primary_coefficient_injective (ep i) (hprim e)
    · exact hsec.1 (es j)
    · exact hsec.2 em
  have hc (g : Gp⊕(Gs⊕Unit)) : Fintype.card (MixedFgCols Dp J w g)≤k := by
    rcases g with i|j|u
    · simpa [MixedFgCols] using hkp
    · simpa [MixedFgCols] using hks
    · have h : 1+Fintype.card J≤k := by omega
      simpa [MixedFgCols] using h
  obtain ⟨P',hR',hB⟩ := preserve_heterogeneous_projected_lists_onto B hi hc hk
  let Q := P'*R
  have hQ : Function.Surjective Q.mulVec := by
    intro y
    obtain ⟨x,hx⟩ := hR' y
    obtain ⟨z,hz⟩ := hR x
    refine ⟨z,?_⟩
    change (P'*R).mulVec z=y
    rw [← Matrix.mulVec_mulVec,hz,hx]
  refine ⟨Q,hQ,?_,?_⟩
  · change (P'*R)*(Ys*Z)=0
    rw [Matrix.mul_assoc,hkill,Matrix.mul_zero]
  · apply literalThirdSlots_injective
    intro g
    rcases g with i|j|u
    · apply primary_literal_injective (Q*Yp) pairedCore sp hsp (ep i)
      have h := hB (.inl i)
      change Function.Injective (P'*primaryEnlarged (R*Yp) pairedCore (ep i)).mulVec at h
      unfold primaryEnlarged at h ⊢
      rw [Matrix.mul_fromCols] at h
      simpa only [← Matrix.mul_assoc,Q] using h
    · have h := hB (.inr (.inl j))
      change Function.Injective
        (P'*((R*Ys)*wholeCauchyBank (mixedCore C) ss t₀ (es j))).mulVec at h
      change Function.Injective ((Q*Ys)*wholeCauchyBank (mixedCore C) ss t₀ (es j)).mulVec
      simpa only [← Matrix.mul_assoc,Q] using h
    · have h := hB (.inr (.inr u))
      change Function.Injective
        (P'*((R*Ys)*wholeCauchyBank (extraCore C) ss t₁ em)).mulVec at h
      change Function.Injective ((Q*Ys)*wholeCauchyBank (extraCore C) ss t₁ em).mulVec
      simpa only [← Matrix.mul_assoc,Q] using h

#print axioms actual_mixed_projected_foreground

end
end RectangularH3.SmallWide.RepMixed156
