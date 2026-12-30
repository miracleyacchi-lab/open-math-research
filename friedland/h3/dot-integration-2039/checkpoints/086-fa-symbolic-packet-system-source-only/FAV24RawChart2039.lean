import FAV24GeneralPhysicalChart2039
import FAV24LeadingModes2039

namespace RectangularH3.FA2039S
open RectangularH3 Matrix

/-- Raw finite chart data: all owner, rate, sign and coordinate choices
are literal finite arithmetic. The assigned transfer mask is an explicit
finite Boolean, later consumed only in its exact true local recipe. -/
structure RawChart2039 (a b r np ng : ℕ) where
  owner : Fin r→Fin a
  next : Fin a→Fin a
  group : Fin r→Fin ng
  dir : Fin r→Fin a
  alpha : Fin r→ℕ
  beta : Fin r→ℕ
  source : Fin np→Fin r
  ev : Fin np→Fin r
  dest : Fin np→Fin a
  A : Fin np→ℕ
  B : Fin np→ℕ
  sign : Fin np→ℤ
  mask : Fin np→Fin r→Bool
  basis : Fin np→Fin b→Fin r
  src : Fin np→Fin b→Bool
  G : ℕ

namespace RawChart2039
variable {a b r np ng : ℕ} (D : RawChart2039 a b r np ng)
def leadingDir (p : Fin np) (j : Fin r) : Fin a :=
  if D.alpha j<D.alpha (D.ev p) then D.dir j else D.dir (D.ev p)
def leadingVal (p : Fin np) (j : Fin r) : ℤ :=
  if j=D.ev p ∨ D.leadingDir p j=D.owner j ∨
      D.leadingDir p j=D.next (D.owner j) ∨ D.group j≠D.group (D.ev p) then 0
  else if D.A p+min (D.beta j) (D.beta (D.ev p))=
      D.B p+min (D.alpha j) (D.alpha (D.ev p)) then
    if D.alpha j<D.alpha (D.ev p) then
      if D.beta j<D.beta (D.ev p) then 1 else -1
    else if D.beta j<D.beta (D.ev p) then -1 else 1
  else 0
def expectedVal (p : Fin np) (j : Fin r) : ℤ :=
  if D.mask p j=true then D.sign p else 0
def order (p : Fin np) (j : Fin r) : Prop :=
  (j≠D.ev p→D.group j=D.group (D.ev p)→
    D.A p+min (D.beta j) (D.beta (D.ev p))≤D.B p+min (D.alpha j) (D.alpha (D.ev p))) ∧
  (D.group j≠D.group (D.ev p)→D.A p<D.B p+D.G+min (D.alpha j) (D.alpha (D.ev p)))
instance orderDec (p : Fin np) (j : Fin r) : Decidable (D.order p j) := by unfold order;infer_instance
def localRateOK (p : Fin np) (j : Fin r) : Prop :=
  D.order p j ∧ D.leadingVal p j=D.expectedVal p j ∧
    (D.leadingVal p j≠0→D.leadingDir p j=D.dest p)
instance localRateDec (p : Fin np) (j : Fin r) : Decidable (D.localRateOK p j) := by
  unfold localRateOK;infer_instance

/-- All premises are finite arithmetic on the original physical data.
The support check is only at actual selected/cofactor complement marks.
This is a universal exact checker interface, not a rank certificate. -/
structure OK : Prop where
  noFix : ∀i,D.next i≠i
  hG : 0<D.G
  sourceSame : ∀p,D.owner (D.source p)=D.owner (D.ev p)
  complementSame : ∀p i,D.src p i=true→D.owner (D.basis p i)=D.owner (D.ev p)
  complementNext : ∀p i,D.src p i=false→D.owner (D.basis p i)=D.next (D.owner (D.ev p))
  slopeDistinct : ∀j u,j≠u→D.group j=D.group u→D.beta j≠D.beta u
  velocityDistinct : ∀j u,j≠u→D.group j=D.group u→D.alpha j≠D.alpha u
  sourceRate : ∀p,D.localRateOK p (D.source p)
  complementRate : ∀p i,D.src p i=true→D.localRateOK p (D.basis p i)
  signNZ : ∀p,D.sign p≠0

/-- Executable finite conjunction equivalent to the exact raw chart
conditions; both directions are logical, not a native oracle. -/
def check : Prop :=
    (∀i,D.next i≠i) ∧ 0<D.G ∧
    (∀p,D.owner (D.source p)=D.owner (D.ev p)) ∧
    (∀p i,D.src p i=true→D.owner (D.basis p i)=D.owner (D.ev p)) ∧
    (∀p i,D.src p i=false→D.owner (D.basis p i)=D.next (D.owner (D.ev p))) ∧
    (∀j u,j≠u→D.group j=D.group u→D.beta j≠D.beta u) ∧
    (∀j u,j≠u→D.group j=D.group u→D.alpha j≠D.alpha u) ∧
    (∀p,D.localRateOK p (D.source p)) ∧
    (∀p i,D.src p i=true→D.localRateOK p (D.basis p i)) ∧
    (∀p,D.sign p≠0)
instance checkDec : Decidable D.check := by unfold check;infer_instance
theorem check_iff_ok : D.check ↔ D.OK := by
  constructor
  · intro h
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j⟩
  · intro h
    exact ⟨h.noFix,h.hG,h.sourceSame,h.complementSame,h.complementNext,
      h.slopeDistinct,h.velocityDistinct,h.sourceRate,h.complementRate,h.signNZ⟩
instance okDec : Decidable D.OK := decidable_of_iff D.check D.check_iff_ok

abbrev Pair := {q:Fin r×Fin r//D.owner q.1=D.owner q.2}
def l (q : D.Pair) : Fin r := q.val.1
def u (q : D.Pair) : Fin r := q.val.2
def q0 (h : D.OK) (p : Fin np) : D.Pair := ⟨(D.source p,D.ev p),h.sourceSame p⟩
def qs (h : D.OK) (p : Fin np) (i : Fin b) : D.Pair :=
  if hi:D.src p i=true then ⟨(D.basis p i,D.ev p),h.complementSame p i hi⟩ else D.q0 h p
theorem l_q0 (h : D.OK) (p : Fin np) : D.l (D.q0 h p)=D.source p := rfl
theorem u_q0 (h : D.OK) (p : Fin np) : D.u (D.q0 h p)=D.ev p := rfl
theorem l_qs (h : D.OK) (p : Fin np) (i : Fin b) (hi : D.src p i=true) :
    D.l (D.qs h p i)=D.basis p i := by simp [qs,hi,l]
theorem u_qs (h : D.OK) (p : Fin np) (i : Fin b) (hi : D.src p i=true) :
    D.u (D.qs h p i)=D.ev p := by simp [qs,hi,u]

theorem supportEval (h : D.OK) (p : Fin np) (q : D.Pair)
    (hq : cofactorIndexSupport2039 D.src (D.q0 h) (D.qs h) q p) : D.u q=D.ev p := by
  rcases hq with hq|⟨i,hi,hq⟩
  · rw [hq,D.u_q0]
  · rw [hq,D.u_qs h p i hi]

theorem supportRate (h : D.OK) (p : Fin np) (q : D.Pair)
    (hq : cofactorIndexSupport2039 D.src (D.q0 h) (D.qs h) q p) : D.localRateOK p (D.l q) := by
  rcases hq with hq|⟨i,hi,hq⟩
  · rw [hq,D.l_q0];exact h.sourceRate p
  · rw [hq,D.l_qs h p i hi];exact h.complementRate p i hi

noncomputable section
def v (j : Fin r) (i : Fin a) : ℂ := if i=D.dir j then 1 else 0
def center (j : Fin ng) : ℂ := j.val

/-- Direct physical complex limit equals one literal signed coordinate.
Uniform in all dimensions and all native or signed packet plans. -/
theorem lead_eq_delta (h : D.OK) (p : Fin np) (q : D.Pair)
    (he : D.u q=D.ev p) (ho : D.order p (D.l q)) (i : Fin a) :
    packetLeadRow2039 D.owner D.next D.l D.u D.group D.alpha D.beta D.A D.B D.v i q p =
      if i=D.leadingDir p (D.l q) then (D.leadingVal p (D.l q) : ℂ) else 0 := by
  classical
  unfold packetLeadRow2039 leadingVal
  rw [he]
  by_cases hd : i=D.leadingDir p (D.l q)
  · subst i
    by_cases hm : D.l q=D.ev p ∨ D.leadingDir p (D.l q)=D.owner (D.l q) ∨
        D.leadingDir p (D.l q)=D.next (D.owner (D.l q))
    · have hc : D.l q=D.ev p ∨ D.leadingDir p (D.l q)=D.owner (D.l q) ∨
        D.leadingDir p (D.l q)=D.next (D.owner (D.l q)) ∨
        D.group (D.l q)≠D.group (D.ev p) := by
        rcases hm with hm|hm|hm
        · exact .inl hm
        · exact .inr (.inl hm)
        · exact .inr (.inr (.inl hm))
      simp [hm,hc]
    · by_cases hg : D.group (D.l q)=D.group (D.ev p)
      · have hc : ¬(D.l q=D.ev p ∨ D.leadingDir p (D.l q)=D.owner (D.l q) ∨
            D.leadingDir p (D.l q)=D.next (D.owner (D.l q)) ∨
            D.group (D.l q)≠D.group (D.ev p)) := by
          intro z;rcases z with z|z|z|z
          · exact hm (.inl z)
          · exact hm (.inr (.inl z))
          · exact hm (.inr (.inr z))
          · exact z hg
        simp only [if_pos rfl,if_neg hm,if_pos hg,if_neg hc]
        change normLead2039 _ _ _ _ _ _ _ _=_
        have hn : D.l q≠D.ev p := fun z=>hm (.inl z)
        have hle := ho.1 hn hg
        by_cases eq : D.A p+min (D.beta (D.l q)) (D.beta (D.ev p))=
            D.B p+min (D.alpha (D.l q)) (D.alpha (D.ev p))
        · rw [normLead_equal2039 _ _ _ _ _ _ _ _ eq,if_pos eq]
          rcases lt_or_gt_of_ne (h.velocityDistinct _ _ hn hg) with ha|ha <;>
            rcases lt_or_gt_of_ne (h.slopeDistinct _ _ hn hg) with hb|hb
          · rw [normDiff_zero_lt ha,normDiff_zero_lt hb]
            simp [leadingDir,v,ha,hb]
          · rw [normDiff_zero_lt ha,normDiff_zero_gt hb]
            simp [leadingDir,v,ha,not_lt.mpr hb.le]
          · rw [normDiff_zero_gt ha,normDiff_zero_lt hb]
            simp [leadingDir,v,not_lt.mpr ha.le,hb]
          · rw [normDiff_zero_gt ha,normDiff_zero_gt hb]
            simp [leadingDir,v,not_lt.mpr ha.le,not_lt.mpr hb.le]
        · rw [normLead_strict2039 _ _ _ _ _ _ _ _ (lt_of_le_of_ne hle eq),if_neg eq]
          simp
      · have hc : D.l q=D.ev p ∨ D.leadingDir p (D.l q)=D.owner (D.l q) ∨
          D.leadingDir p (D.l q)=D.next (D.owner (D.l q)) ∨
          D.group (D.l q)≠D.group (D.ev p) := .inr (.inr (.inr hg))
        simp [hm,hg,hc]
  · rw [if_neg hd]
    by_cases hm : D.l q=D.ev p ∨ i=D.owner (D.l q) ∨ i=D.next (D.owner (D.l q))
    · simp [hm]
    · by_cases hg : D.group (D.l q)=D.group (D.ev p)
      · simp only [if_neg hm,if_pos hg]
        change normLead2039 _ _ _ _ _ _ _ _=0
        have hn : D.l q≠D.ev p := fun z=>hm (.inl z)
        have hle := ho.1 hn hg
        by_cases eq : D.A p+min (D.beta (D.l q)) (D.beta (D.ev p))=
            D.B p+min (D.alpha (D.l q)) (D.alpha (D.ev p))
        · rw [normLead_equal2039 _ _ _ _ _ _ _ _ eq]
          rcases lt_or_gt_of_ne (h.velocityDistinct _ _ hn hg) with ha|ha <;>
            rcases lt_or_gt_of_ne (h.slopeDistinct _ _ hn hg) with hb|hb
          · rw [normDiff_zero_lt ha,normDiff_zero_lt hb]
            have hd' : i≠D.dir (D.l q) := by simpa [leadingDir,ha] using hd
            simp [v,hd']
          · rw [normDiff_zero_lt ha,normDiff_zero_gt hb]
            have hd' : i≠D.dir (D.l q) := by simpa [leadingDir,ha] using hd
            simp [v,hd']
          · rw [normDiff_zero_gt ha,normDiff_zero_lt hb]
            have hd' : i≠D.dir (D.ev p) := by simpa [leadingDir,not_lt.mpr ha.le] using hd
            simp [v,hd']
          · rw [normDiff_zero_gt ha,normDiff_zero_gt hb]
            have hd' : i≠D.dir (D.ev p) := by simpa [leadingDir,not_lt.mpr ha.le] using hd
            simp [v,hd']
        · exact normLead_strict2039 _ _ _ _ _ _ _ _ (lt_of_le_of_ne hle eq)
      · simp [hm,hg]

theorem lead_eq_expected (h : D.OK) (p : Fin np) (q : D.Pair)
    (hq : cofactorIndexSupport2039 D.src (D.q0 h) (D.qs h) q p) (i : Fin a) :
    packetLeadRow2039 D.owner D.next D.l D.u D.group D.alpha D.beta D.A D.B D.v i q p =
      if i=D.dest p then (D.expectedVal p (D.l q) : ℂ) else 0 := by
  have hw := D.supportRate h p q hq
  rw [D.lead_eq_delta h p q (D.supportEval h p q hq) hw.1 i,←hw.2.1]
  by_cases hz:D.leadingVal p (D.l q)=0
  · simp [hz]
  · rw [hw.2.2 hz]

def physical (c : ℕ) (h : D.OK) : PhysicalChart2039 a b c r D.Pair (Fin np) (Fin ng) where
  owner := D.owner
  next := D.next
  noFix := h.noFix
  l := D.l
  u := D.u
  same := fun q=>q.2
  source := D.source
  evalMark := D.ev
  basis := D.basis
  src := D.src
  q0 := D.q0 h
  qs := D.qs h
  dest := D.dest
  hl0 := D.l_q0 h
  hls := D.l_qs h
  hu0 := D.u_q0 h
  hus := D.u_qs h
  nextOwner := h.complementNext
  G := D.G
  hG := h.hG
  group := D.group
  center := D.center
  centerInj := by
    intro i j eq
    apply Fin.ext
    change (i.val:ℂ)=(j.val:ℂ) at eq
    exact_mod_cast eq
  α := D.alpha
  β := D.beta
  A := D.A
  B := D.B
  v := D.v
  slopeDistinct := fun q hn hg=>h.slopeDistinct _ _ hn hg
  sameOrder := by
    intro q p hs hn hg
    rw [D.supportEval h p q hs] at hn hg ⊢
    exact (D.supportRate h p q hs).1.1 hn hg
  crossOrder := by
    intro q p hs hg
    rw [D.supportEval h p q hs] at hg ⊢
    exact (D.supportRate h p q hs).1.2 hg
  isolation := by
    intro i q p hi hs
    rw [D.lead_eq_expected h p q hs i,if_neg hi]

end
end RawChart2039

#print axioms RawChart2039.check_iff_ok
#print axioms RawChart2039.lead_eq_delta
#print axioms RawChart2039.lead_eq_expected
#print axioms RawChart2039.physical
end RectangularH3.FA2039S
