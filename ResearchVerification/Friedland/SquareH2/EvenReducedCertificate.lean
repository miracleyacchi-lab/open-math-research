import ResearchVerification.Friedland.SquareH2.EvenLiteralCertificate

/-! Reduced normalized own-mark certificate, using the exact cell
normal form from PairOwnConormal. All retained coordinates and selected
equations are computed from the original factors. In particular an
outgoing cross equation is the actual difference of original arms,
not a free matrix entry. -/

namespace ResearchVerification.Friedland.SquareH2.EvenReducedCertificate

open Matrix MvPolynomial GroupedPolynomialAssembly EvenLiteralCertificate
open scoped BigOperators Nat

variable {m r s : ℕ}

def eligible (k : ℕ) (t : Fin m → ℤ) (j l : Fin m) : Prop :=
  ¬(j.val<k ∧ l.val<k) ∨ (j≠l ∧ t j=t l)

def active (k : ℕ) (t : Fin m → ℤ) (q : Row m) : Prop :=
  eligible k t q.2.1 q.2.2 ∧
    (¬(q.2.1.val<k ∨ q.2.2.val<k) ∨ q.1=1)

instance (k : ℕ) (t : Fin m → ℤ) (j l : Fin m) :
    Decidable (eligible k t j l) := by unfold eligible; infer_instance

instance (k : ℕ) (t : Fin m → ℤ) (q : Row m) :
    Decidable (active k t q) := by unfold active; infer_instance

def cellSlope (k : ℕ) (t : Fin m → ℤ) (j l : Fin m) : ℤ :=
  if j.val<k then t j else t l

structure Conditions (k : ℕ) (t : Fin m → ℤ) (F : Row m → ℂ) : Prop where
  diagonal : ∀ j : Fin m,j.val<k → ∀ a : Fin 2,F (a,j,j)=0
  row : ∀ j : Fin m,j.val<k → ∀ l : Fin m,F (0,j,l)+(t j:ℂ)*F (1,j,l)=0
  column : ∀ l : Fin m,l.val<k → ∀ j : Fin m,F (0,j,l)+(t l:ℂ)*F (1,j,l)=0

noncomputable def reducedValue (k : ℕ) (t : Fin m → ℤ)
    (A : Row m → ℂ) (q : Row m) : ℂ :=
  if q.2.1.val<k ∨ q.2.2.val<k then
    A q-(cellSlope k t q.2.1 q.2.2:ℂ)*A (0,q.2.1,q.2.2)
  else A q

/-- The exact two-coordinate identity on a single long-axis cell. -/
theorem cell_sum (k : ℕ) (t : Fin m → ℤ) (F A : Row m → ℂ)
    (h : Conditions k t F) (j l : Fin m) :
    F (0,j,l)*A (0,j,l)+F (1,j,l)*A (1,j,l)=
      (if active k t (0,j,l) then F (0,j,l)*reducedValue k t A (0,j,l) else 0)+
      (if active k t (1,j,l) then F (1,j,l)*reducedValue k t A (1,j,l) else 0) := by
  classical
  have h01 : (0:Fin 2)≠1 := by decide
  by_cases hj : j.val<k
  · have h0 : F (0,j,l)=-(t j:ℂ)*F (1,j,l) := by
      linear_combination h.row j hj l
    by_cases hl : l.val<k
    · by_cases he : j=l
      · subst l
        simp [active,eligible,hj,h.diagonal j hj]
      · by_cases ht : t j=t l
        · simp [active,eligible,reducedValue,cellSlope,hj,hl,he,ht,h01,h0]; ring
        · have H : ((t j:ℂ)-(t l:ℂ))*F (1,j,l)=0 := by
            linear_combination h.row j hj l-h.column l hl j
          have hn : (t j:ℂ)-(t l:ℂ)≠0 := by
            apply sub_ne_zero.mpr
            exact_mod_cast ht
          have hz := (mul_eq_zero.mp H).resolve_left hn
          simp [active,eligible,hj,hl,ht,h0,hz]
    · simp [active,eligible,reducedValue,cellSlope,hj,hl,h01,h0]; ring
  · by_cases hl : l.val<k
    · have h0 : F (0,j,l)=-(t l:ℂ)*F (1,j,l) := by
        linear_combination h.column l hl j
      simp [active,eligible,reducedValue,cellSlope,hj,hl,h01,h0]; ring
    · simp [active,eligible,reducedValue,hj,hl]

/-- Eliminate only coordinates constrained by actual own marks. -/
theorem sum_reduce (k : ℕ) (t : Fin m → ℤ) (F A : Row m → ℂ)
    (h : Conditions k t F) :
    (∑ q,F q*A q)=∑ q,if active k t q then F q*reducedValue k t A q else 0 := by
  classical
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  exact cell_sum k t F A h j l

structure ReducedData where
  factors : Data
  own : Array ℕ
  coords : Array ℕ

def ownAt (D : ReducedData) (hr : 0 < r) (j : Fin m) : Fin r :=
  ⟨(D.own[j.val]?.getD 0)%r,Nat.mod_lt _ hr⟩

def slope (L : Layout) (D : ReducedData) (b : ℕ) (hr : 0 < r) (j : Fin m) : ℤ :=
  xInt L D.factors b (ownAt D hr j) 1

/-- Every claimed marked index must be an original own point with
the stated literal normalized factors. No rank oracle is used. -/
def normalized (L : Layout) (D : ReducedData) (b r m : ℕ) (hr : 0 < r) : Prop :=
  ∀ j : Fin m,j.val<D.own.size →
    owner L (ownAt D hr j)=b ∧ xInt L D.factors b (ownAt D hr j) 0=1 ∧
    ∀ l : Fin m,yInt D.factors (ownAt D hr j) l=(if l=j then 1 else 0) ∧
      zInt D.factors (ownAt D hr j) l=(if l=j then 1 else 0)

instance (L : Layout) (D : ReducedData) (b r m : ℕ) (hr : 0 < r) :
    Decidable (normalized L D b r m hr) := by unfold normalized; infer_instance

/-- A weighted sum of one coordinate unit in each long axis. -/
private theorem sum_units (F : Row m → ℂ) (a : Fin 2) (j l : Fin m) (x : ℂ) :
    (∑ u : Fin m,∑ v : Fin m,F (a,u,v)*(if u=j ∧ v=l then x else 0))=
      F (a,j,l)*x := by
  classical
  rw [Finset.sum_eq_single j]
  · simp [mul_ite]
  · intro u _ hu
    simp [hu]
  · simp

/-- Derive the normal form from the literal integer columns. These
are precisely the two long arms and the first-axis radial arms. -/
theorem conditions_of_annihilator (L : Layout) (D : ReducedData) (b : ℕ)
    (hr : 0 < r) (hN : normalized L D b r m hr) (F : Row m → ℂ)
    (hcol : ∀ c : Col r m,∑ q,F q*(entry L D.factors b q c:ℂ)=0) :
    Conditions D.own.size (slope L D b hr) F := by
  classical
  have hrad (j : Fin m) (hj : j.val<D.own.size) (a : Fin 2) :
      F (a,j,j)=0 := by
    obtain ⟨_,_,h⟩ := hN j hj
    let p := ownAt (r:=r) D hr j
    let c : Col r m := .inl (p,.inl a)
    have he (q : Row m) : (entry L D.factors b q c:ℂ)=
        if q.1=a then (if q.2.1=j ∧ q.2.2=j then 1 else 0) else 0 := by
      rcases q with ⟨u,v,w⟩
      have hy := (h v).1
      have hz := (h w).2
      change yInt D.factors p v=_ at hy
      change zInt D.factors p w=_ at hz
      change ((if a = u then yInt D.factors p v * zInt D.factors p w else 0 : ℤ) : ℂ) =
        if u = a then (if v = j ∧ w = j then 1 else 0) else 0
      rw [hy,hz]
      by_cases ha : a = u
      · subst u
        by_cases hv : v = j <;> by_cases hw : w = j <;> simp [hv,hw]
      · simp only [if_neg ha,if_neg (Ne.symm ha),Int.cast_zero]
    have H := hcol c
    simp_rw [he] at H
    simp only [Fintype.sum_prod_type] at H
    rw [Finset.sum_eq_single a] at H
    · simp only [if_pos rfl] at H
      change (∑ u : Fin m,∑ v : Fin m,F (a,u,v)*
        (if u=j ∧ v=j then (1:ℂ) else 0))=0 at H
      rw [sum_units,mul_one] at H
      exact H
    · intro a' _ ha'
      simp [ha']
    · simp
  have hlong (j : Fin m) (hj : j.val<D.own.size) (l : Fin m) :
      F (0,j,l)+(slope L D b hr j:ℂ)*F (1,j,l)=0 := by
    obtain ⟨ho,hx,h⟩ := hN j hj
    let p := ownAt (r:=r) D hr j
    let c : Col r m := .inl (p,.inr (.inr l))
    have he (q : Row m) : (entry L D.factors b q c:ℂ)=
        if q.2.1=j ∧ q.2.2=l then (xInt L D.factors b p q.1:ℂ) else 0 := by
      rcases q with ⟨a,u,v⟩
      have hy := (h u).1
      change yInt D.factors p u=_ at hy
      change ((if owner L p=b ∧ l=v then xInt L D.factors b p a*yInt D.factors p u
        else 0 : ℤ) : ℂ)=if u=j ∧ v=l then (xInt L D.factors b p a:ℂ) else 0
      rw [hy]
      by_cases hv : v=l
      · subst v
        rw [if_pos (show owner L p=b ∧ l=l from ⟨ho,rfl⟩)]
        by_cases hu : u=j <;> simp [hu]
      · rw [if_neg (fun H : owner L p=b ∧ l=v => hv H.2.symm)]
        simp [hv]
    have H := hcol c
    simp_rw [he] at H
    simp only [Fintype.sum_prod_type] at H
    simp_rw [sum_units] at H
    rw [Fin.sum_univ_two] at H
    change xInt L D.factors b p 0=1 at hx
    simpa [hx,slope,p,mul_comm] using H
  have hother (l : Fin m) (hl : l.val<D.own.size) (j : Fin m) :
      F (0,j,l)+(slope L D b hr l:ℂ)*F (1,j,l)=0 := by
    obtain ⟨ho,hx,h⟩ := hN l hl
    let p := ownAt (r:=r) D hr l
    let c : Col r m := .inl (p,.inr (.inl j))
    have he (q : Row m) : (entry L D.factors b q c:ℂ)=
        if q.2.1=j ∧ q.2.2=l then (xInt L D.factors b p q.1:ℂ) else 0 := by
      rcases q with ⟨a,u,v⟩
      have hz := (h v).2
      change zInt D.factors p v=_ at hz
      change ((if owner L p=b ∧ j=u then xInt L D.factors b p a*zInt D.factors p v
        else 0 : ℤ) : ℂ)=if u=j ∧ v=l then (xInt L D.factors b p a:ℂ) else 0
      rw [hz]
      by_cases hu : u=j
      · subst u
        rw [if_pos (show owner L p=b ∧ j=j from ⟨ho,rfl⟩)]
        by_cases hv : v=l <;> simp [hv]
      · rw [if_neg (fun H : owner L p=b ∧ j=u => hu H.2.symm)]
        simp [hu]
    have H := hcol c
    simp_rw [he] at H
    simp only [Fintype.sum_prod_type] at H
    simp_rw [sum_units] at H
    rw [Fin.sum_univ_two] at H
    change xInt L D.factors b p 0=1 at hx
    simpa [hx,slope,p,mul_comm] using H
  exact ⟨hrad,hlong,hother⟩

def coordAt (D : ReducedData) (hm : 0 < m) (j : Fin D.coords.size) : Row m :=
  (rowCode m).symm ⟨(D.coords[j.val]?.getD 0)%(2*(m*m)),Nat.mod_lt _ (by positivity)⟩

def eqAt (D : ReducedData) (hr : 0 < r) (j : Fin D.coords.size) : Col r m :=
  (colCode r m).symm ⟨(D.factors.columns[j.val]?.getD 0)%(r*(2+(m+m))+r*r),
    Nat.mod_lt _ (by positivity)⟩

/-- An explicit finite enumeration of exactly the active coordinates,
with no missing or duplicated coordinate. -/
def covers (L : Layout) (D : ReducedData) (b : ℕ) (hr : 0 < r) (hm : 0 < m) : Prop :=
  (∀ j,active D.own.size (slope L D b hr) (coordAt D hm j)) ∧
  (∀ i j : Fin D.coords.size,coordAt D hm i=coordAt D hm j → i=j) ∧
  (∀ q : Row m,active D.own.size (slope L D b hr) q →
    ∃ j : Fin D.coords.size,coordAt D hm j=q)

instance (L : Layout) (D : ReducedData) (b : ℕ) (hr : 0 < r) (hm : 0 < m) :
    Decidable (covers L D b hr hm) := by unfold covers; infer_instance

noncomputable def coordEquiv (L : Layout) (D : ReducedData) (b : ℕ)
    (hr : 0 < r) (hm : 0 < m) (h : covers L D b hr hm) :
    Fin D.coords.size ≃ {q : Row m // active D.own.size (slope L D b hr) q} :=
  Equiv.ofBijective (fun j => ⟨coordAt D hm j,h.1 j⟩)
    ⟨fun i j he => h.2.1 i j (congrArg Subtype.val he),fun q => by
      obtain ⟨j,hj⟩ := h.2.2 q.val q.property
      exact ⟨j,Subtype.ext hj⟩⟩

def reducedEntry (L : Layout) (D : ReducedData) (b : ℕ) (hr : 0 < r)
    (q : Row m) (c : Col r m) : ℤ :=
  if q.2.1.val<D.own.size ∨ q.2.2.val<D.own.size then
    entry L D.factors b q c-
      cellSlope D.own.size (slope L D b hr) q.2.1 q.2.2*
        entry L D.factors b (0,q.2.1,q.2.2) c
  else entry L D.factors b q c

theorem cast_reduced (L : Layout) (D : ReducedData) (b : ℕ) (hr : 0 < r)
    (q : Row m) (c : Col r m) :
    (reducedEntry L D b hr q c:ℂ)=
      reducedValue D.own.size (slope L D b hr)
        (fun q => (entry L D.factors b q c:ℂ)) q := by
  unfold reducedEntry reducedValue
  split_ifs <;> simp [Int.cast_sub,Int.cast_mul]

def minor (L : Layout) (D : ReducedData) (b : ℕ) (hr : 0 < r) (hm : 0 < m) :
    Matrix (Fin D.coords.size) (Fin D.coords.size) ℤ :=
  fun i j => reducedEntry L D b hr (coordAt D hm j) (eqAt D hr i)

def verified (L : Layout) (D : ReducedData) (b r m : ℕ)
    (hr : 0 < r) (hm : 0 < m) : Bool :=
  CompactElimination1009.check (CompactElimination1009.ofMatrix (minor L D b hr hm))
    (trace D.factors D.coords.size)

/-- Exact finite coordinate transport for every linear test, not just
the selected minor. -/
theorem transport_sum (L : Layout) (D : ReducedData) (b : ℕ)
    (hr : 0 < r) (hm : 0 < m) (hC : covers L D b hr hm)
    (F A : Row m → ℂ) (h : Conditions D.own.size (slope L D b hr) F) :
    (∑ q,F q*A q)=∑ j : Fin D.coords.size,F (coordAt D hm j)*
      reducedValue D.own.size (slope L D b hr) A (coordAt D hm j) := by
  classical
  let p : Row m → Prop := active D.own.size (slope L D b hr)
  let W (q : Row m) := if p q then F q*reducedValue D.own.size (slope L D b hr) A q else 0
  let e := coordEquiv L D b hr hm hC
  have H := Fintype.sum_subtype_add_sum_subtype p W
  have hz : (∑ q : {q : Row m // ¬p q},W q.val)=0 := by
    apply Finset.sum_eq_zero
    intro q _
    simp [W,q.property]
  rw [hz,add_zero] at H
  calc
    _ = ∑ q,W q := sum_reduce _ _ F A h
    _ = ∑ q : {q : Row m // p q},W q.val := H.symm
    _ = ∑ j : Fin D.coords.size,W (e j).val :=
      (e.sum_comp (fun q => W q.val)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change W (coordAt D hm j)=_
      exact if_pos (hC.1 j)

/-- A checked reduced minor annihilates every actual row relation. -/
theorem annihilator_zero (L : Layout) (D : ReducedData) (b : ℕ)
    (hr : 0 < r) (hm : 0 < m)
    (hN : normalized L D b r m hr) (hC : covers L D b hr hm)
    (hV : verified L D b r m hr hm=true)
    (F : Row m → ℂ)
    (hcol : ∀ c : Col r m,∑ q,F q*(entry L D.factors b q c:ℂ)=0) :
    F=0 := by
  classical
  have hcond := conditions_of_annihilator L D b hr hN F hcol
  let f (j : Fin D.coords.size) := F (coordAt D hm j)
  let M := (minor L D b hr hm).map (Int.castRingHom ℂ)
  have hu : IsUnit M := CompactElimination1009.complex_unit
    (minor L D b hr hm) (trace D.factors D.coords.size) hV
  have hf : M.mulVec f=0 := by
    funext i
    have H := transport_sum L D b hr hm hC F
      (fun q => (entry L D.factors b q (eqAt D hr i):ℂ)) hcond
    rw [hcol] at H
    change (∑ j : Fin D.coords.size,
      (reducedEntry L D b hr (coordAt D hm j) (eqAt D hr i):ℂ) *
        F (coordAt D hm j))=0
    simp_rw [cast_reduced]
    simpa only [mul_comm] using H.symm
  have hz : f=0 := (Matrix.mulVec_injective_iff_isUnit.mpr hu) (hf.trans (Matrix.mulVec_zero _).symm)
  funext q
  have H := transport_sum L D b hr hm hC F (fun p => if p=q then 1 else 0) hcond
  have H0 (i : Fin D.coords.size) : F (coordAt D hm i)=0 := congrFun hz i
  simp only [H0,zero_mul,Finset.sum_const_zero] at H
  simpa [mul_ite] using H

/-- The same complex-valued local matrix in the common polynomial
space is surjective; the finite check was on its smaller conormal. -/
theorem local_surj (L : Layout) (D : ReducedData) (b : Fin s) (hr : 0 < r) (hm : 0 < m)
    (hN : normalized L D b.val r m hr) (hC : covers L D b.val hr hm)
    (hV : verified L D b.val r m hr hm=true) :
    ∃ v : P (Fin (2*s)) (Fin m) (Fin m) (Fin r) ℕ → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m) (block (s:=s))
        (owner L) (group L) (fun t : Fin r => (scale L t:ℂ)) b.val).map (eval v)).mulVec := by
  classical
  let M := (localMatrix (J:=Fin m) (C:=Fin m) (block (s:=s))
    (owner L) (group L) (fun t : Fin r => (scale L t:ℂ)) b.val).map
      (eval (valuation (s:=s) D.factors))
  let e := rowCell (m:=m) b
  have hind : LinearIndependent ℂ M.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    let F : Row m → ℂ := c ∘ e
    have hcol (d : Col r m) : ∑ p,F p*(entry L D.factors b.val p d:ℂ)=0 := by
      have H : (∑ p : LocalCell (block (s:=s)) b.val (Fin m) (Fin m),c p*M p (embedCol b d))=0 := by
        simpa [Matrix.row] using congrFun hc (embedCol b d)
      calc
        _ = ∑ p : Row m,c (e p)*M (e p) (embedCol b d) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [entry_eq L D.factors b p d]
          rfl
        _ = _ := (e.sum_comp (fun p => c p*M p (embedCol b d))).trans H
    have hz := annihilator_zero L D b.val hr hm hN hC hV F hcol
    obtain ⟨p,hp⟩ := e.surjective q
    simpa only [F,Function.comp_apply,hp,Pi.zero_apply] using congrFun hz p
  have hdim : Module.finrank ℂ (LinearMap.range M.mulVecLin)=
      Module.finrank ℂ (LocalCell (block (s:=s)) b.val (Fin m) (Fin m) → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hind.rank_matrix
  exact ⟨valuation D.factors,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)⟩

theorem bounded_of_certificates (s m r : ℕ) (hr : 0 < r) (hm : 0 < m)
    (he : r=SquareWidthAnchors.expected (2*s) m)
    (L : Layout) (D : Fin s → ReducedData)
    (hN : ∀ b,normalized L (D b) b.val r m hr)
    (hC : ∀ b,covers L (D b) b.val hr hm)
    (hV : ∀ b,verified L (D b) b.val r m hr hm=true) :
    SquareWidthAnchors.BoundedSquare (2*s) m := by
  subst r
  apply GenericSquareGrowth.bounded_of_spans
  apply GroupedPolynomialAssembly.assemble s (block (s:=s)) (owner L) (group L)
    (fun t : Fin (SquareWidthAnchors.expected (2*s) m) => (scale L t:ℂ))
  · intro i
    unfold block
    have hi := i.isLt
    omega
  · intro b
    exact local_surj L (D b) b hr hm (hN b) (hC b) (hV b)

#print axioms cell_sum
#print axioms conditions_of_annihilator
#print axioms annihilator_zero
#print axioms local_surj
#print axioms bounded_of_certificates

end ResearchVerification.Friedland.SquareH2.EvenReducedCertificate
