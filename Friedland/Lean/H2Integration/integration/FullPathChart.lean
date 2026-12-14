import PathsToChart

/- ProjectedColumns -/

/-! A criterion for realizing the projected table, tested only on the
coordinate directions of the physical map. The chosen rows or columns
need not be known in advance to exhaust either index type. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 6500
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {s : I → ℕ} {l : K → ℕ} {t n h k w d : ℕ}

theorem table_upper (l : K → ℕ) (s : I → ℕ) (t : ℕ)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ) (hv : ∀ i j u,s j<u → V i j u=0) :
    (antiTable l s t C V).rank ≤
      min (∑ a : K,∑ i : I, (s i-l a)) (∑ a : K,∑ i : I, (l a-s i)) := by
  let A := (pathBase l s).mulVecLin
  let B := (changeMatrix l s t C V).mulVecLin
  let U := ((projectAll l s).comp B).comp (ker A).subtype
  have hu : (antiTable l s t C V).rank ≤ finrank ℂ (range U) := by
    rw [Matrix.rank,table_eq _ _ _ _ _ hv]
    apply Submodule.finrank_mono
    rintro _ ⟨v,rfl⟩
    exact ⟨feedAll l s t v,rfl⟩
  rw [← base_nullity,← base_deficit]
  apply le_trans hu
  apply le_min U.finrank_range_le
  obtain ⟨θ,_,_,hr⟩ := projected_rank A B (projectAll l s) (killAll l s) ∅ Set.finite_empty
  have hh := hr.trans (Submodule.finrank_le (range (A+θ • B)))
  change finrank ℂ (range A) + finrank ℂ (range U) ≤ _ at hh
  change _ ≤ _ - finrank ℂ (range A)
  omega

abbrev Tags (h k : ℕ) := Fin h ⊕ Fin k

def unitSource (i : Fin n) (r : Tags h k) : Source n h k :=
  (fun u => if i=u.1 ∧ r=.inl u.2 then 1 else 0,
   fun u => if i=u.1 ∧ r=.inr u.2 then 1 else 0)

def inputAt (x : Source n h k) (i : Fin n) : Tags h k → ℂ :=
  Sum.elim (atRow x.1 i) (atRow x.2 i)

theorem source_sum (x : Source n h k) :
    (∑ i : Fin n,∑ r : Tags h k,inputAt x i r • unitSource i r)=x := by
  apply Prod.ext
  · funext u
    simp [Prod.fst_sum,Finset.sum_apply,unitSource,ite_and,
      inputAt,atRow]
  · funext u
    simp [Prod.snd_sum,Finset.sum_apply,unitSource,ite_and,
      inputAt,atRow]

structure ReadRows (l : K → ℕ) (s : I → ℕ) (n h w d : ℕ) where
  short : Fin (2*w) × Fin h → Gets l s
  long : Fin n × Fin h → Gets l s
  middle : Fin d → Gets l s

def ReadRows.pick (J : ReadRows l s n h w d) :
    (Gets l s → ℂ) →ₗ[ℂ] Rows n h w d :=
  ((LinearMap.funLeft ℂ ℂ J.short).prod (LinearMap.funLeft ℂ ℂ J.long)).prod
    (LinearMap.funLeft ℂ ℂ J.middle)

theorem columns_le (M : Matrix (Gets l s) (Gives l s t) ℂ)
    (J : ReadRows l s n h w d) (g : Fin n → Tags h k → Gives l s t)
    (R : Source n h k →ₗ[ℂ] Rows n h w d)
    (he : ∀ i r, R (unitSource i r)=J.pick (fun u => M u (g i r))) :
    finrank ℂ (range R) ≤ M.rank := by
  have h : range R ≤ (range M.mulVecLin).map J.pick := by
    rintro _ ⟨x,rfl⟩
    rw [← source_sum x,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_sum]
    apply Submodule.sum_mem
    intro r _
    rw [map_smul,he]
    apply Submodule.smul_mem
    refine ⟨_,?_,rfl⟩
    refine ⟨Pi.single (g i r) 1,?_⟩
    funext u
    change (M *ᵥ Pi.single (g i r) 1) u=M u (g i r)
    rw [Matrix.mulVec_single_one]
    rfl
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)
#print axioms columns_le
#print axioms table_upper
end
end ResearchVerification.Friedland.RectH2.Chain

/- PathShapes -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching WeightedMoments
noncomputable section
set_option maxHeartbeats 3800000
variable {h k n w e t : ℕ}

abbrev Wide (h k e : ℕ) := (Fin h ⊕ Fin k) ⊕ (Fin e ⊕ Fin h)
abbrev Narrow (n w : ℕ) := Fin n ⊕ Fin w

def highL (h k e t : ℕ) : Wide h k e → ℕ :=
  Sum.elim (fun _ => t) (Sum.elim (fun _ => t+1) (fun _ => t+2))
def highS (n w t : ℕ) : Narrow n w → ℕ :=
  Sum.elim (fun _ => t+1) (fun _ => t)
def lowL (n w t : ℕ) : Narrow n w → ℕ :=
  Sum.elim (fun _ => t) (fun _ => t+1)
def lowS (h k e t : ℕ) : Wide h k e → ℕ :=
  Sum.elim (fun _ => t+1) (Sum.elim (fun _ => t) (fun _ => t-1))

theorem high_shape (h k n w e t : ℕ) :
    (∑ a : Wide h k e,∑ i : Narrow n w, (highS n w t i-highL h k e t a))=(h+k)*n ∧
    (∑ a : Wide h k e,∑ i : Narrow n w, (highL h k e t a-highS n w t i))=h*n+2*h*w+e*w := by
  simp [Fintype.sum_sum_type,highS,highL,Wide,Narrow]
  ring1

theorem low_shape (h k n w e t : ℕ) (ht : 3≤t) :
    (∑ a : Narrow n w,∑ i : Wide h k e, (lowS h k e t i-lowL n w t a))=(h+k)*n ∧
    (∑ a : Narrow n w,∑ i : Wide h k e, (lowL n w t a-lowS h k e t i))=h*n+2*h*w+e*w := by
  have h0 : t-1-t=0 := by omega
  have h1 : t-(t-1)=1 := by omega
  have h2 : t+1-(t-1)=2 := by omega
  have h3 : t-1-(t+1)=0 := by omega
  simp [Fintype.sum_sum_type,lowS,lowL,Wide,Narrow,h0,h1,h2,h3]
  all_goals first | ring1 | constructor <;> ring1

theorem slots_auto {K : Type} [Fintype K] [DecidableEq K] (l : K → ℕ)
    (hl : ∀ k,2≤l k) (t : ℕ) :
    Fintype.card (Output l)+(endpointSet l t).card ≤ Fintype.card (Input l)*2 := by
  have hh : 2 * Fintype.card K ≤ ∑ k,l k := by
    simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hl k)
  have hc := endpoint_count l t
  simp only [Input,Output,Fintype.card_sigma,Fintype.card_fin,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
  omega

#print axioms high_shape
#print axioms low_shape
#print axioms slots_auto
end
end ResearchVerification.Friedland.RectH2.Chain

/- SampleBasis -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 7000
variable {n N F H k w d : ℕ}

def row₀ (p : Params n N F (H+1)) (E : BasisMap F k (H+1)) (r : Tags (H+1) k) :=
  E (top p 0 (fun j => if r=.inl j then 1 else 0),fun j => if r=.inr j then 1 else 0)
def row₁ (p : Params n N F (H+1)) (E : BasisMap F k (H+1)) (r : Tags (H+1) k) :=
  coeff₁ p E (fun j => if r=.inl j then 1 else 0)
def row₂ (r : Tags (H+1) k) (j : Fin (H+1)) : ℂ := if r=.inl j then 1 else 0

def firstFamily (low : Bool) (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (r : Tags (H+1) k) (j : Fin (H+1)) :=
  if low then lowV (row₀ p E r j) (row₁ p E r j) (row₂ r j)
  else highC (row₀ p E r j) (row₁ p E r j) (row₂ r j)

def secondFamily (low : Bool) (t : ℕ) (z : ℂ) :=
  if low then lowC t z else highV t z

def tailFamily (t : ℕ) (M : Matrix (Fin (2*w)) (Fin n) ℂ)
    (D : Matrix (Fin d) (Fin n) ℂ) (ε : ℂ) (i : Fin n) (u : Fin w) :=
  tailV t (M (leftId u) i) (M (rightId u) i)
    (if h : u.val<d then D ⟨u.val,h⟩ i else 0) ε

variable (low : Bool) (t : ℕ) (ht : 3≤t)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin d) (Fin n) ℂ) (ε : ℂ)
    (i : Fin n) (r : Tags (H+1) k)

theorem on_row :
    coeff₀ p E (unitSource i r) i=row₀ p E r ∧
    coeff₁ p E (atRow (unitSource i r).1 i)=row₁ p E r ∧
    ∀ j,(unitSource i r).1 (i,j)=row₂ r j := by
  unfold coeff₀ row₀ row₁ atRow
  simp [unitSource,row₂]

theorem other_row (b : Fin n) (he : i≠b) :
    coeff₀ p E (unitSource i r) b=0 ∧
    coeff₁ p E (atRow (unitSource i r).1 b)=0 ∧
    ∀ j,(unitSource i r).1 (b,j)=0 := by
  have h (u : Fin 3) : top p u 0=0 := by funext j;simp [top]
  unfold coeff₀ coeff₁ atRow
  simp [unitSource,he,show (fun _ : Fin (H+1) => (0:ℂ))=0 from rfl,
    show (fun _ : Fin k => (0:ℂ))=0 from rfl,h]

theorem anti_first_zero (a : ℕ) (z : ℕ → ℂ) : anti a 0 z=0 := by simp [anti]

include ht in
theorem basis_short (u : Fin (2*w)) (j : Fin (H+1)) :
    (physical low t p E M D ε (unitSource i r)).1.1 (u,j) =
    anti (shortD (shortS low t) (isSecond u))
      (firstFamily low p E r j) (tailFamily t M D ε i (shortId u)) := by
  unfold physical
  dsimp only
  rw [Finset.sum_eq_single i]
  · obtain ⟨h0,h1,h2⟩ := on_row p E i r
    rw [short_sample low _ t ht,h0,h1,h2,mul_one]
    cases low <;> cases he : isSecond u <;>
      simp [firstFamily,tailFamily,shortEntry,shortD,shortS,fill,shortId,leftId,rightId,secondId,
        show t-1+1=t by omega] <;> rfl
  · intro b _ hb
    obtain ⟨h0,h1,h2⟩ := other_row p E i r b (Ne.symm hb)
    rw [short_sample low _ t ht,h0,h1,h2]
    cases low <;> simp [shortEntry,highC,lowV,pulse,anti]
  · simp

include ht in
theorem basis_long (b : Fin n) (j : Fin (H+1)) :
    (physical low t p E M D ε (unitSource i r)).1.2 (b,j) =
    anti (longS low t) (firstFamily low p E r j)
      (if i=b then secondFamily low t (p.l i) else 0) := by
  unfold physical
  dsimp only
  rw [long_sample low t ht,mul_one]
  by_cases he : i=b
  · subst b
    obtain ⟨h0,h1,h2⟩ := on_row p E i r
    rw [h0,h1,h2,if_pos rfl]
    cases low <;> rfl
  · obtain ⟨h0,h1,h2⟩ := other_row p E i r b he
    rw [h0,h1,h2,if_neg he]
    cases low <;> simp [longEntry,highC,lowV,pulse,anti]

theorem basis_middle (u : Fin d) (hu : u.val < w) :
    (physical low t p E M D ε (unitSource i r)).2 u =
      anti t (pulse t (row₂ r (Fin.last H))) (tailFamily t M D ε i ⟨u.val,hu⟩) := by
  unfold physical
  dsimp only
  rw [Finset.sum_eq_single i]
  · obtain ⟨_,_,h2⟩ := on_row p E i r
    rw [middle_sample,h2,mul_one]
    simp [tailFamily,hu,leftId,rightId]
  · intro b _ hb
    obtain ⟨_,_,h2⟩ := other_row p E i r b (Ne.symm hb)
    rw [middle_sample,h2]
    simp [anti,pulse]
  · simp
#print axioms basis_short
#print axioms basis_long
#print axioms basis_middle
end
end ResearchVerification.Friedland.RectH2.Chain

/- PathCoefficients -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500
variable {n N F H k w e : ℕ}

def wideCoeff (low : Bool) (t e : ℕ) (p : Params n N F (H+1)) (E : BasisMap F k (H+1)) :
    Wide (H+1) k e → Wide (H+1) k e → ℕ → ℂ
  | .inl r,.inr (.inr j) => firstFamily low p E r j
  | .inl r,.inr (.inl _) => pulse t (row₂ r (Fin.last H))
  | _,_ => 0

def thinCoeff (low : Bool) (t : ℕ) (p : Params n N F (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ) (ε : ℂ) :
    Narrow n w → Narrow n w → ℕ → ℂ
  | .inl i,.inl b => if i=b then secondFamily low t (p.l i) else 0
  | .inl i,.inr u => tailFamily t M D ε i u
  | _,_ => 0

theorem wide_support (t : ℕ) (ht : 3≤t) (e : ℕ)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (a b : Wide (H+1) k e) (u : ℕ) (hu : lowS (H+1) k e t b<u) :
    wideCoeff true t e p E a b u=0 := by
  rcases a with a|a
  · rcases b with b|b|b
    · rfl
    · change t<u at hu
      simp [wideCoeff,pulse,show u≠t by omega]
    · exact low_support t ht _ _ _ u hu
  · rcases b with b|b|b <;> rfl

theorem thin_support (t : ℕ) (p : Params n N F (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ) (ε : ℂ)
    (a b : Narrow n w) (u : ℕ) (hu : highS n w t b<u) :
    thinCoeff false t p M D ε a b u=0 := by
  rcases a with a|a
  · rcases b with b|b
    · change t+1<u at hu
      by_cases h : a=b
      · simp [thinCoeff,h,secondFamily,highV,pulse,
          show u≠t-2 by omega,show u≠t-3 by omega,show u≠t by omega]
      · simp [thinCoeff,h]
    · exact tail_support t _ _ _ _ u hu
  · rcases b with b|b <;> rfl

def middlePos (he : e≤1) (r : Fin (e*w)) : Fin w :=
  ⟨r.val, lt_of_lt_of_le r.isLt (by simpa using Nat.mul_le_mul_right w he)⟩
def middleTag (r : Fin (e*w)) : Fin e :=
  ⟨0,Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt)⟩

def readingHigh (H k n w e t : ℕ) (he : e≤1) :
    ReadRows (highL (H+1) k e t) (highS n w t) n (H+1) w (e*w) where
  short r := ⟨.inr (.inr r.2),.inr (shortId r.1),
    ⟨if isSecond r.1 then 1 else 0,by change _ < t+2-t;split <;> omega⟩⟩
  long r := ⟨.inr (.inr r.2),.inl r.1,⟨0,by change 0<t+2-(t+1);omega⟩⟩
  middle r := ⟨.inr (.inl (middleTag r)),.inr (middlePos he r),⟨0,by change 0<t+1-t;omega⟩⟩

def readingLow (H k n w e t : ℕ) (he : e≤1) (ht : 3≤t) :
    ReadRows (lowL n w t) (lowS (H+1) k e t) n (H+1) w (e*w) where
  short r := ⟨.inr (shortId r.1),.inr (.inr r.2),
    ⟨if isSecond r.1 then 1 else 0,by change _ < t+1-(t-1);split <;> omega⟩⟩
  long r := ⟨.inl r.1,.inr (.inr r.2),⟨0,by change 0<t-(t-1);omega⟩⟩
  middle r := ⟨.inr (middlePos he r),.inr (.inl (middleTag r)),⟨0,by change 0<t+1-t;omega⟩⟩
#print axioms wide_support
#print axioms thin_support
end
end ResearchVerification.Friedland.RectH2.Chain

/- RankOfPhysical -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 6500
variable {n N F H k w e : ℕ}

def sendHigh (w e t : ℕ) (i : Fin n) (r : Tags (H+1) k) :
    Gives (highL (H+1) k e t) (highS n w t) t :=
  ⟨(.inl r,.inl i),rfl,rfl⟩
def sendLow (w e t : ℕ) (i : Fin n) (r : Tags (H+1) k) :
    Gives (lowL n w t) (lowS (H+1) k e t) t :=
  ⟨(.inl i,.inl r),rfl,rfl⟩

variable (t : ℕ) (ht : 3≤t) (he : e≤1)
    (p : Params n N F (H+1)) (E : BasisMap F k (H+1))
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ) (ε : ℂ)

def tableHigh := antiTable (highL (H+1) k e t) (highS n w t) t
  (wideCoeff false t e p E) (thinCoeff false t p M D ε)
def tableLow := antiTable (lowL n w t) (lowS (H+1) k e t) t
  (thinCoeff true t p M D ε) (wideCoeff true t e p E)

include ht in
theorem high_col (i : Fin n) (r : Tags (H+1) k) :
    physical false t p E M D ε (unitSource i r) =
      (readingHigh H k n w e t he).pick (fun u => tableHigh t p E M D ε u (sendHigh w e t i r)) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext z
    rcases z with ⟨u,j⟩
    rw [basis_short false t ht]
    change anti (shortD t (isSecond u)) _ _ =
      anti (t + (if isSecond u then 1 else 0)) _ _
    cases h : isSecond u <;> rfl
  · funext z
    rcases z with ⟨b,j⟩
    rw [basis_long false t ht]
    rfl
  · funext u
    rw [basis_middle false t p E M D ε i r u (middlePos he u).isLt]
    rfl

theorem low_col (i : Fin n) (r : Tags (H+1) k) :
    physical true t p E M D ε (unitSource i r) =
      (readingLow H k n w e t he ht).pick (fun u => tableLow t p E M D ε u (sendLow w e t i r)) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext z
    rcases z with ⟨u,j⟩
    rw [basis_short true t ht,anti_swap]
    change anti (shortD (t-1) (isSecond u)) _ _ =
      anti (t-1 + (if isSecond u then 1 else 0)) _ _
    cases h : isSecond u <;> rfl
  · funext z
    rcases z with ⟨b,j⟩
    rw [basis_long true t ht,anti_swap]
    rfl
  · funext u
    rw [basis_middle true t p E M D ε i r u (middlePos he u).isLt,anti_swap]
    rfl

include ht he in
theorem high_of_physical (R : Source n (H+1) k →ₗ[ℂ] Rows n (H+1) w (e*w))
    (hR : ∀ x, R x=physical false t p E M D ε x)
    (hr : finrank ℂ (range R)=min (((H+1)+k)*n) ((H+1)*n+2*(H+1)*w+e*w)) :
    (tableHigh t p E M D ε).rank=min (((H+1)+k)*n) ((H+1)*n+2*(H+1)*w+e*w) := by
  obtain ⟨hu,hv⟩ := high_shape (H+1) k n w e t
  refine le_antisymm ?_ ?_
  · rw [← hu,← hv]
    exact table_upper _ _ _ _ _ (thin_support t p M D ε)
  · rw [← hr]
    exact columns_le _ (readingHigh H k n w e t he) (sendHigh w e t) R
      (fun i r => (hR _).trans (high_col t ht he p E M D ε i r))

include ht he in
theorem low_of_physical (R : Source n (H+1) k →ₗ[ℂ] Rows n (H+1) w (e*w))
    (hR : ∀ x, R x=physical true t p E M D ε x)
    (hr : finrank ℂ (range R)=min (((H+1)+k)*n) ((H+1)*n+2*(H+1)*w+e*w)) :
    (tableLow t p E M D ε).rank=min (((H+1)+k)*n) ((H+1)*n+2*(H+1)*w+e*w) := by
  obtain ⟨hu,hv⟩ := low_shape (H+1) k n w e t ht
  refine le_antisymm ?_ ?_
  · rw [← hu,← hv]
    exact table_upper _ _ _ _ _ (wide_support t ht e p E)
  · rw [← hr]
    exact columns_le _ (readingLow H k n w e t he ht) (sendLow w e t) R
      (fun i r => (hR _).trans (low_col t ht he p E M D ε i r))
#print axioms high_of_physical
#print axioms low_of_physical
end
end ResearchVerification.Friedland.RectH2.Chain

/- UnbalancedChart -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module LinearMap FourierMatching WeightedMoments ActualPathBlocks TriangularRightChart
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 6500
variable {I K S : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype S]

def GoodTable (l : K → ℕ) (s : I → ℕ) (t : ℕ) : Prop :=
  ∃ (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ), (∀ i j u,s j<u → V i j u=0) ∧
    (antiTable l s t C V).rank =
      min (∑ a : K,∑ i : I, (s i-l a)) (∑ a : K,∑ i : I, (l a-s i))

def ChartWitness (l : K → ℕ) (s : I → ℕ) (t : ℕ) (r : S ↪ Nodes (Output s) (Input s)) : Prop :=
  let U := endpointSet l t
  ∃ (C : K → K → ℕ → ℂ) (θ : ℂ) (beta : Output s → Input s → ℂ) (x : Output s → Fin 4 → ℂ)
      (z : Input s → ℂ) (A : Matrix (Nodes (Output s) (Input s)) (Nodes (Output s) (Input s)) ℂ)
      (u : Fin 2 ⊕ Sigma (OneAt U) → ℂ), θ≠0 ∧
      Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧ A*chart x z beta=1 ∧
      Function.Injective u ∧ (∀ i,u i≠0) ∧ (∀ n i,nodes x z n≠u i) ∧
      TriangularLeftChart.Fits (L:=Input l) (fun a => chosen U a) r (nodes x z) u ∧
      (selectedSum (leftArrays (leftData (assign U (signedColumns l t C) θ))) beta x z A u).rank =
        min (Fintype.card (Output l × Input s)) (Fintype.card (Input l × Output s))

theorem GoodTable.realize {l : K → ℕ} {s : I → ℕ} {t : ℕ} (g : GoodTable l s t)
    (hl : ∀ a,2≤l a) (r : S ↪ Nodes (Output s) (Input s))
    (cap : (endpointSet l t).card + Fintype.card S ≤
      Fintype.card (Output l)*5 + Fintype.card (Input l)*2) :
    ChartWitness l s t r := by
  obtain ⟨C,V,hv,hr⟩ := g
  obtain ⟨θ,beta,x,z,A,u,hθ,_,h⟩ := chart_of_table l s t C V hv hr r (slots_auto l hl t)
    cap ∅ Set.finite_empty
  exact ⟨C,θ,beta,x,z,A,u,hθ,h⟩

variable (h k n w e t : ℕ) (he : e≤1) (hk : 0<k) (hw : 0<w)
    (hk' : 11*k < 3*(2*h+e)) (hn' : 11*w < 3*n) (ht : 3≤t)
include he hk hw hk' hn' ht

theorem unbalanced_tables :
    GoodTable (highL h k e t) (highS n w t) t ∧ GoodTable (lowL n w t) (lowS h k e t) t := by
  obtain ⟨H,rfl⟩ : ∃ H,h=H+1 := ⟨h-1,by omega⟩
  obtain ⟨p,E,M,D,_,_,_,_,_,ha⟩ := physical_rank (H+1) k n w e he hk hw hk' hn'
  constructor
  · obtain ⟨ε,R,_,_,hR,hr⟩ := ha false t ht ∅ Set.finite_empty
    refine ⟨wideCoeff false t e p E,thinCoeff false t p M D ε,thin_support t p M D ε,?_⟩
    obtain ⟨h1,h2⟩ := high_shape (H+1) k n w e t
    rw [h1,h2]
    exact high_of_physical t ht he p E M D ε R hR hr
  · obtain ⟨ε,R,_,_,hR,hr⟩ := ha true t ht ∅ Set.finite_empty
    refine ⟨thinCoeff true t p M D ε,wideCoeff true t e p E,wide_support t ht e p E,?_⟩
    obtain ⟨h1,h2⟩ := low_shape (H+1) k n w e t ht
    rw [h1,h2]
    exact low_of_physical t ht he p E M D ε R hR hr

theorem high_chart (r : S ↪ Nodes (Output (highS n w t)) (Input (highS n w t)))
    (cap : (endpointSet (highL h k e t) t).card + Fintype.card S ≤
      Fintype.card (Output (highL h k e t))*5 + Fintype.card (Input (highL h k e t))*2) :
    ChartWitness (highL h k e t) (highS n w t) t r := by
  apply (unbalanced_tables h k n w e t he hk hw hk' hn' ht).1.realize _ r cap
  rintro (u|u|u) <;> simp [highL] <;> omega

theorem low_chart (r : S ↪ Nodes (Output (lowS h k e t)) (Input (lowS h k e t)))
    (cap : (endpointSet (lowL n w t) t).card + Fintype.card S ≤
      Fintype.card (Output (lowL n w t))*5 + Fintype.card (Input (lowL n w t))*2) :
    ChartWitness (lowL n w t) (lowS h k e t) t r := by
  apply (unbalanced_tables h k n w e t he hk hw hk' hn' ht).2.realize _ r cap
  rintro (u|u) <;> simp [lowL] <;> omega
#print axioms unbalanced_tables
#print axioms high_chart
#print axioms low_chart
end
end ResearchVerification.Friedland.RectH2.Chain

/- SharedNodes -/
namespace ResearchVerification.Friedland.RectH2.Chain
open WeightedMoments TriangularRightChart
noncomputable section
set_option maxHeartbeats 4000000
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem out_size (l : K → ℕ) :
    Fintype.card (Output l)=Fintype.card (Input l)+Fintype.card K := by
  simp [Input,Output,Fintype.card_sigma,Finset.sum_add_distrib]

theorem nodes_size (B L : Type) [Fintype B] [Fintype L] :
    Fintype.card (Nodes B L)=4*Fintype.card B+Fintype.card L := by
  simp [Nodes,Index,lengths,Fintype.card_sigma,Fintype.sum_sum_type,mul_comm]

def allShared (l : K → ℕ) (s : I → ℕ) (t : ℕ) :=
  ChartWitness l s t (Function.Embedding.refl (Nodes (Output s) (Input s)))

theorem GoodTable.all_shared {l : K → ℕ} {s : I → ℕ} {t : ℕ}
    (g : GoodTable l s t) (hl : ∀ a,2≤l a)
    (A G B D : ℕ) (hA : Fintype.card (Output l)=A) (hG : Fintype.card (Input l)=G)
    (hB : Fintype.card (Output s)=B) (hD : Fintype.card (Input s)=D)
    (hcap : 5*A+2*G-(4*B+D) ≥ A-G) (hpos : G<A) :
    allShared l s t := by
  apply g.realize hl
  have hc := endpoint_count l t
  have hz := out_size l
  rw [nodes_size]
  omega

theorem high_sizes (h k n w e t : ℕ) :
    Fintype.card (Input (highL h k e t))=t*(2*h+e+k)+(2*h+e) ∧
    Fintype.card (Output (highL h k e t))=t*(2*h+e+k)+(2*h+e)+(2*h+e+k) ∧
    Fintype.card (Input (highS n w t))=t*(n+w)+n ∧
    Fintype.card (Output (highS n w t))=t*(n+w)+n+(n+w) := by
  rw [out_size,out_size]
  simp only [Input,Fintype.card_sigma,Fintype.card_fin]
  simp [Wide,Narrow,Fintype.sum_sum_type,highL,highS]
  all_goals repeat' first | constructor | ring1

theorem low_sizes (h k n w e t : ℕ) (ht : 3≤t) :
    Fintype.card (Input (lowL n w t))=t*(n+w)+w ∧
    Fintype.card (Output (lowL n w t))=t*(n+w)+w+(n+w) ∧
    Fintype.card (Input (lowS h k e t))=t*(2*h+e+k)+k ∧
    Fintype.card (Output (lowS h k e t))=t*(2*h+e+k)+k+(2*h+e+k) := by
  rw [out_size,out_size]
  simp only [Input,Fintype.card_sigma,Fintype.card_fin]
  simp [Wide,Narrow,Fintype.sum_sum_type,lowL,lowS]
  have hsub : h*(t-1)+h=h*t := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  all_goals repeat' first | constructor | ring1 | nlinarith
#print axioms GoodTable.all_shared
#print axioms high_sizes
#print axioms low_sizes
end
end ResearchVerification.Friedland.RectH2.Chain

/- AllUnbalanced -/
namespace ResearchVerification.Friedland.RectH2.Chain
open WeightedMoments TriangularRightChart
noncomputable section
set_option maxHeartbeats 4000000
variable (h k n w e t : ℕ) (he : e≤1) (hk : 0<k) (hw : 0<w)
    (hk' : 11*k < 3*(2*h+e)) (hn' : 11*w < 3*n) (ht : 3≤t)
include he hk hw hk' hn' ht

theorem high_all (A G B D : ℕ)
    (ha : A=G+(2*h+e+k)) (hg : G=t*(2*h+e+k)+(2*h+e))
    (hb : B=D+(n+w)) (hd : D=t*(n+w)+n)
    (cap : 5*A+2*G-(4*B+D)≥A-G) :
    allShared (highL h k e t) (highS n w t) t := by
  obtain ⟨hg',ha',hd',hb'⟩ := high_sizes h k n w e t
  apply (unbalanced_tables h k n w e t he hk hw hk' hn' ht).1.all_shared _ A G B D
    (by rw [ha',ha,hg]) (hg'.trans hg.symm) (by rw [hb',hb,hd]) (hd'.trans hd.symm)
    cap (by omega)
  rintro (u|u|u) <;> simp [highL] <;> omega

theorem low_all (A G B D : ℕ)
    (ha : A=G+(n+w)) (hg : G=t*(n+w)+w)
    (hb : B=D+(2*h+e+k)) (hd : D=t*(2*h+e+k)+k)
    (cap : 5*A+2*G-(4*B+D)≥A-G) :
    allShared (lowL n w t) (lowS h k e t) t := by
  obtain ⟨hg',ha',hd',hb'⟩ := low_sizes h k n w e t ht
  apply (unbalanced_tables h k n w e t he hk hw hk' hn' ht).2.all_shared _ A G B D
    (by rw [ha',ha,hg]) (hg'.trans hg.symm) (by rw [hb',hb,hd]) (hd'.trans hd.symm)
    cap (by omega)
  rintro (u|u) <;> simp [lowL] <;> omega
#print axioms high_all
#print axioms low_all
end
end ResearchVerification.Friedland.RectH2.Chain

/- BindLeft -/
namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix Function WeightedMoments TriangularRightChart
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 7000
variable {A G B L S : Type} [Fintype A] [Fintype G] [Fintype B] [Fintype L] [Fintype S]
    [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq L]
    {J : A → Type} [∀ a,Fintype (J a)]

def leftEvaluations (idx : ∀ a,J a → Fin 5) (w : Locations A G → ℂ)
    (γ : A → G → Fin 2 → ℂ)
    (W : Matrix (TriangularLeftChart.Nodes A G) (TriangularLeftChart.Nodes A G) ℂ)
    (u : Fin 2 ⊕ Sigma J → ℂ) (F : Reader A G) (g : G) (a : A) (j : Fin 2 ⊕ J a) :=
  (F.mulVec (jointColumn (xOf w) (zOf w) γ W (fun k => u (.inl k)) idx a j)) ⟨.inr g,0⟩

omit [Fintype S] in
theorem bind_left (idx : ∀ a,J a → Fin 5) (r : S ↪ TriangularRightChart.Nodes B L)
    (u : Fin 2 ⊕ Sigma J → ℂ) (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
    (V : Matrix (TriangularRightChart.Nodes B L) (TriangularRightChart.Nodes B L) ℂ)
    (p : G → ∀ a,Fin 2 ⊕ J a → ℂ)
    (hfit : Fits (L:=G) idx r (TriangularRightChart.nodes x z) u) :
    ∃ (w : Locations A G → ℂ) (share : S ↪ Locations A G)
      (γ : A → G → Fin 2 → ℂ)
      (W : Matrix (TriangularLeftChart.Nodes A G) (TriangularLeftChart.Nodes A G) ℂ)
      (F : Reader A G),
      Injective w ∧ (∀ y,w y≠0) ∧ (∀ y j,w y≠u (.inl j)) ∧
      (∀ a j,xOf w a (idx a j)=u (.inr ⟨a,j⟩)) ∧
      (∀ y n,w y=TriangularRightChart.nodes x z n ↔ ∃ s,share s=y ∧ r s=n) ∧
      W*TriangularLeftChart.chart (xOf w) (zOf w) γ=1 ∧ Fixed F ∧
      leftEvaluations idx w γ W u F=p ∧
      selectedSum (leftArrays (leftEvaluations idx w γ W u F)) beta x z V u =
        selectedSum (leftArrays p) beta x z V u := by
  obtain ⟨w,share,hi,hz,hu,hc,hs,γ,W,hW,hset⟩ := hfit
  obtain ⟨F,h1,h2,h3,h4,hF⟩ := hset p
  have e : leftEvaluations idx w γ W u F=p :=
    funext fun g => funext fun a => funext fun j => hF g a j
  exact ⟨w,share,γ,W,F,hi,hz,hu,hc,hs,hW,⟨h1,h2,h3,h4⟩,e,by rw [e]⟩
#print axioms bind_left
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart

/- ChartReader -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments TriangularRightChart
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 6000
variable {I K S : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {l : K → ℕ} {s : I → ℕ} {t : ℕ} {r : S ↪ Nodes (Output s) (Input s)}

theorem ChartWitness.reader (h : ChartWitness l s t r) :
    let U := endpointSet l t
    let idx := fun a => (chosen U a : OneAt U a → Fin 5)
    ∃ (beta : Output s → Input s → ℂ) (x : Output s → Fin 4 → ℂ) (z : Input s → ℂ)
      (A : Matrix (Nodes (Output s) (Input s)) (Nodes (Output s) (Input s)) ℂ)
      (u : Fin 2 ⊕ Sigma (OneAt U) → ℂ)
      (w : TriangularLeftChart.Locations (Output l) (Input l) → ℂ)
      (share : S ↪ TriangularLeftChart.Locations (Output l) (Input l))
      (γ : Output l → Input l → Fin 2 → ℂ)
      (W : Matrix (TriangularLeftChart.Nodes (Output l) (Input l))
        (TriangularLeftChart.Nodes (Output l) (Input l)) ℂ)
      (F : TriangularLeftChart.Reader (Output l) (Input l)),
      Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧ A*chart x z beta=1 ∧
      Function.Injective u ∧ (∀ i,u i≠0) ∧ (∀ n i,nodes x z n≠u i) ∧
      Function.Injective w ∧ (∀ y,w y≠0) ∧ (∀ y j,w y≠u (.inl j)) ∧
      (∀ a j,TriangularLeftChart.xOf w a (idx a j)=u (.inr ⟨a,j⟩)) ∧
      (∀ y n,w y=nodes x z n ↔ ∃ k,share k=y ∧ r k=n) ∧
      W*TriangularLeftChart.chart (TriangularLeftChart.xOf w) (TriangularLeftChart.zOf w) γ=1 ∧
      TriangularLeftChart.Fixed F ∧
      (selectedSum (leftArrays (TriangularLeftChart.leftEvaluations idx w γ W u F)) beta x z A u).rank =
        min (Fintype.card (Output l × Input s)) (Fintype.card (Input l × Output s)) := by
  intro U idx
  obtain ⟨C,θ,beta,x,z,A,u,_,hx,hn,hA,hu,hz,hdis,hfit,hr⟩ := h
  obtain ⟨w,share,γ,W,F,hw,h0,h1,h2,h3,hW,hF,_,hm⟩ :=
    TriangularLeftChart.bind_left idx r u beta x z A (leftData (assign U (signedColumns l t C) θ)) hfit
  exact ⟨beta,x,z,A,u,w,share,γ,W,F,hx,hn,hA,hu,hz,hdis,hw,h0,h1,h2,h3,hW,hF,by rw [hm];exact hr⟩
#print axioms ChartWitness.reader
end
end ResearchVerification.Friedland.RectH2.Chain
