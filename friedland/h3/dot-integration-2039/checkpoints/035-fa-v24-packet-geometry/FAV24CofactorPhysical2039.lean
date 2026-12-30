import FAV24Cofactor2039

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P : Type*} [Fintype Q] [DecidableEq Q]

/-- One literal selected source mark and the owner part of the true
cofactor basis determine all coefficients on actual same-owner pairs. -/
def cofactorW2039 {R : Type*} [CommRing R]
    (Y : Fin r → Fin b → R) (s : P → Fin r)
    (m : P → Fin b → Fin r) (src : P → Fin b → Bool)
    (q0 : P → Q) (qs : P → Fin b → Q) : Matrix Q P R := fun q p =>
  (if q=q0 p then (packetBasis2039 Y (m p)).det else 0) -
    ∑ i, if src p i=true ∧ q=qs p i
      then packetCofactor2039 Y (m p) (s p) i else 0

def cofactorG2039 {R : Type*} [CommRing R]
    (Y : Fin r → Fin b → R) (s : P → Fin r)
    (m : P → Fin b → Fin r) (src : P → Fin b → Bool) : Matrix (Fin r) P R := fun t p =>
    ∑ i, if src p i=false ∧ t=m p i then packetCofactor2039 Y (m p) (s p) i else 0

omit [Fintype Q] in
lemma cofactorW2039_zero {R : Type*} [CommRing R]
    (Y : Fin r → Fin b → R) (s : P → Fin r)
    (m : P → Fin b → Fin r) (src : P → Fin b → Bool)
    (q0 : P → Q) (qs : P → Fin b → Q) (q : Q) (p : P)
    (hn : q≠q0 p) (ho : ∀i,src p i=true→q≠qs p i) :
    cofactorW2039 Y s m src q0 qs q p=0 := by
  unfold cofactorW2039
  simp only [if_neg hn,zero_sub,neg_eq_zero]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : src p i=true
  · simp [h,ho i h]
  · simp [h]

omit [Fintype Q] in
theorem cofactorW2039_selected {R : Type*} [CommRing R]
    (Y : Fin r → Fin b → R) (s : P → Fin r)
    (m : P → Fin b → Fin r) (src : P → Fin b → Bool)
    (q0 : P → Q) (qs : P → Fin b → Q) (p : P)
    (ho : ∀i,src p i=true→q0 p≠qs p i) :
    cofactorW2039 Y s m src q0 qs (q0 p) p=(packetBasis2039 Y (m p)).det := by
  unfold cofactorW2039
  rw [if_pos rfl]
  have h : (∑ i, if src p i=true ∧ q0 p=qs p i then
      packetCofactor2039 Y (m p) (s p) i else 0)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : src p i=true
    · simp [h,ho i h]
    · simp [h]
  rw [h,sub_zero]

/-- Whole actual owner/next-owner cofactor relation. No genericity premise
is required for this identity. -/
theorem cofactorWGMass2039 {R : Type*} [CommRing R]
    (Y : Fin r → Fin b → R) (s : P → Fin r)
    (m : P → Fin b → Fin r) (src : P → Fin b → Bool)
    (q0 : P → Q) (qs : P → Fin b → Q) (l : Q → Fin r)
    (hl0 : ∀p,l (q0 p)=s p)
    (hls : ∀p i,src p i=true→l (qs p i)=m p i) :
    ∀p k, (∑q, cofactorW2039 Y s m src q0 qs q p*Y (l q) k)=
      ∑t,cofactorG2039 Y s m src t p*Y t k := by
  classical
  intro p k
  have lhs : (∑q, cofactorW2039 Y s m src q0 qs q p*Y (l q) k)=
      (packetBasis2039 Y (m p)).det*Y (s p) k -
        ∑i, if src p i then packetCofactor2039 Y (m p) (s p) i*Y (m p i) k else 0 := by
    unfold cofactorW2039
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
    congr 1
    · simp [ite_mul,hl0]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : src p i=true
      · simp [h,ite_mul,hls p i h]
      · simp [h]
  have rhs : (∑t,cofactorG2039 Y s m src t p*Y t k)=
      ∑i,if src p i then 0 else packetCofactor2039 Y (m p) (s p) i*Y (m p i) k := by
    unfold cofactorG2039
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    cases src p i <;> simp [ite_mul]
  rw [lhs,rhs]
  exact packetCofactorSplit2039 Y (m p) (s p) (src p) k

/-- The actual physical cofactor coefficient columns cancel the true
unperturbed tangent contribution, for arbitrary packet lengths. -/
theorem cofactorCyclicCancel2039
    (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (l u : Q → Fin r) (same : ∀q,owner (l q)=owner (u q))
    (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ)
    (s e : P → Fin r) (m : P → Fin b → Fin r)
    (src : P → Fin b → Bool) (q0 : P → Q) (qs : P → Fin b → Q)
    (hl0 : ∀p,l (q0 p)=s p)
    (hls : ∀p i,src p i=true→l (qs p i)=m p i)
    (hu0 : ∀p,u (q0 p)=e p)
    (hus : ∀p i,src p i=true→u (qs p i)=e p)
    (nextOwner : ∀p i,src p i=false→ owner (m p i)=next (owner (e p)))
    (slope : Fin r → ℂ) (vel : Fin r → Fin a → ℂ) :
    baseTangentFA2039 owner next slope vel Y Z *
      cancelCoeff2039 (a:=a) (b:=b) e (cofactorG2039 Y s m src) Z +
      div0 owner next l u Y Z * cofactorW2039 Y s m src q0 qs=0 := by
  classical
  apply cyclicCancelOfOwner2039 owner next l u same slope vel Y Z e
    (cofactorW2039 Y s m src q0 qs) (cofactorG2039 Y s m src)
  · intro q p h
    by_contra hne
    exact h (cofactorW2039_zero Y s m src q0 qs q p
      (fun h=>hne (h ▸ hu0 p))
      (fun i hi h=>hne (h ▸ hus p i hi)))
  · intro t p h
    by_contra hne
    apply h
    unfold cofactorG2039
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : src p i=false
    · have ht : t≠m p i := fun h' =>hne (h' ▸ nextOwner p i h)
      simp [h,ht]
    · simp [h]
  · exact cofactorWGMass2039 Y s m src q0 qs l hl0 hls

#print axioms cofactorW2039_selected
#print axioms cofactorWGMass2039
#print axioms cofactorCyclicCancel2039
end
end RectangularH3.FA2039S
