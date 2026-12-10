import ResearchVerification.Friedland.SquareH2.SatelliteSquareLayout
import ResearchVerification.Friedland.SquareH2.SatelliteOrderedPrefixAssembly

/-! Literal triangular support of the perturbed square satellite
matrix. The local tile projections are taken from one actual
matrix. A satellite-to-anchor tail can only move a column into
its own or a later sector. No derivative is treated as a free
extra tensor column. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSquareSupport

open Matrix MvPolynomial SatelliteSquareLayout
open scoped Nat BigOperators Classical

/-- Ordered sector indices. Ordinary off-anchor tiles come first,
then the ordinary/anchor crosses, then the full satellite jets,
and finally the anchor/residual joint sector. -/
def early (N i j : ℕ) := i*N+j
def late (N i j : ℕ) := N*N+early N i j
def jet (N i : ℕ) := 2*N*N+i

def home (N k i j : ℕ) : ℕ :=
  if i=0 then
    if j=0 then jet N (N-1)
    else if k < j then jet N j else late N i j
  else if j=0 then
    if k < i then jet N i else late N i j
  else if i=j ∧ k < i then jet N i else early N i j

theorem early_lt (N i j : ℕ) (hi : i < N) (hj : j < N) :
    early N i j < N*N := by
  unfold early
  calc
    i*N+j < (i+1)*N := by rw [Nat.add_mul,one_mul]; omega
    _ ≤ N*N := Nat.mul_le_mul_right N (by omega)

theorem late_lt (N i j : ℕ) (hi : i < N) (hj : j < N) :
    late N i j < jet N 0 := by
  have H := early_lt N i j hi hj
  simp only [late,jet,Nat.mul_assoc,add_zero]
  omega

theorem early_le_jet (N i j z : ℕ) (hi : i < N) (hj : j < N) :
    early N i j ≤ jet N z := by
  have H := early_lt N i j hi hj
  simp only [jet,Nat.mul_assoc]
  omega

theorem home_bound (N k i j : ℕ) (hi : i < N) (hj : j < N) :
    home N k i j ≤ jet N (N-1) := by
  have h₁ := early_lt N i j hi hj
  unfold home
  split_ifs <;> simp only [jet,late,Nat.mul_assoc] at * <;> omega

/-- Moving one satellite factor to the anchor cannot move the
literal tangent column to an earlier sector. -/
theorem move_left (N k i j : ℕ) (hi : i < N) (hj : j < N) (hk : k < i) :
    home N k i j ≤ home N k 0 j := by
  have hi0 : i ≠ 0 := by omega
  by_cases hj0 : j=0
  · subst j
    rw [show home N k i 0 = jet N i by simp [home,hi0,hk],
      show home N k 0 0 = jet N (N-1) by simp [home]]
    unfold jet
    omega
  · by_cases hij : i=j
    · subst j
      simp [home,hi0,hk]
    · have hleft : home N k i j = early N i j := by
        simp [home,hi0,hj0,hij]
      rw [hleft]
      by_cases hjk : k < j
      · rw [show home N k 0 j = jet N j by simp [home,hj0,hjk]]
        exact early_le_jet N i j j hi hj
      · rw [show home N k 0 j = late N 0 j by simp [home,hj0,hjk]]
        have he := early_lt N i j hi hj
        unfold late
        omega

theorem move_right (N k i j : ℕ) (hi : i < N) (hj : j < N) (hk : k < j) :
    home N k i j ≤ home N k i 0 := by
  have hj0 : j ≠ 0 := by omega
  by_cases hi0 : i=0
  · subst i
    rw [show home N k 0 j = jet N j by simp [home,hj0,hk],
      show home N k 0 0 = jet N (N-1) by simp [home]]
    unfold jet
    omega
  · by_cases hij : i=j
    · subst i
      simp [home,hj0,hk]
    · have hleft : home N k i j = early N i j := by
        simp [home,hi0,hj0,hij]
      rw [hleft]
      by_cases hik : k < i
      · rw [show home N k i 0 = jet N i by simp [home,hi0,hik]]
        exact early_le_jet N i j i hi hj
      · rw [show home N k i 0 = late N i 0 by simp [home,hi0,hik]]
        have he := early_lt N i j hi hj
        unfold late
        omega

def sectorCount (L : Layout) : ℕ := jet (blocks L) (blocks L-1)+1

def sector (L : Layout) (i j : Block L) : Fin (sectorCount L) :=
  ⟨home (blocks L) L.ordinary i.val j.val,by
    have H := home_bound (blocks L) L.ordinary i.val j.val i.isLt j.isLt
    unfold sectorCount
    omega⟩

/-- An actual nonzero long coordinate is either on its original
macro block or on the anchor tail of a satellite mark. -/
def Move (L : Layout) (p q : Block L) : Prop :=
  q=p ∨ (isSatellite L p ∧ q=anchorBlock L)

theorem sector_mono (L : Layout) (i j i' j' : Block L)
    (hi : Move L i i') (hj : Move L j j') :
    sector L i j ≤ sector L i' j' := by
  have hleft : sector L i j ≤ sector L i' j := by
    rcases hi with rfl|⟨hs,rfl⟩
    · exact le_rfl
    · exact move_left (blocks L) L.ordinary i.val j.val i.isLt j.isLt hs
  have hright : sector L i' j ≤ sector L i' j' := by
    rcases hj with rfl|⟨hs,rfl⟩
    · exact le_rfl
    · exact move_right (blocks L) L.ordinary i'.val j.val i'.isLt j.isLt hs
  exact hleft.trans hright

/-- In the square case both long axes use the same actual coordinate
partition. The source type records one point per original mark. -/
abbrev Rows (L : Layout) := Fin 3 × Fin (width L) × Fin (width L)
abbrev OwnCol (L : Layout) :=
  Fin (marks L) × (Fin 3 ⊕ (Fin (width L) ⊕ Fin (width L)))

def rowHome (L : Layout) (q : Rows L) : Fin (sectorCount L) :=
  sector L (blockOfCoord L q.2.1) (blockOfCoord L q.2.2)

def ownHome (L : Layout) (c : OwnCol L) : Fin (sectorCount L) :=
  match c with
  | (p,.inl _) => sector L (blockOfMark L p) (blockOfMark L p)
  | (p,.inr (.inl j)) => sector L (blockOfCoord L j) (blockOfMark L p)
  | (p,.inr (.inr j)) => sector L (blockOfMark L p) (blockOfCoord L j)

variable {R : Type*} [CommSemiring R]

/-- This is an actual supported tangent arm over the scalar or
polynomial ring, rather than a matrix of independent entries. -/
def ownEntry (L : Layout) (x : Fin (marks L) → Fin 3 → R)
    (y z : Fin (marks L) → Fin (width L) → R)
    (q : Rows L) (c : OwnCol L) : R :=
  match c with
  | (p,.inl i) => if i=q.1 then y p q.2.1*z p q.2.2 else 0
  | (p,.inr (.inl j)) => if j=q.2.1 then x p q.1*z p q.2.2 else 0
  | (p,.inr (.inr j)) => if j=q.2.2 then x p q.1*y p q.2.1 else 0

def Supported (L : Layout) (y : Fin (marks L) → Fin (width L) → R) : Prop :=
  ∀ p i,¬Move L (blockOfMark L p) (blockOfCoord L i) → y p i=0

theorem own_zero_before (L : Layout) (x : Fin (marks L) → Fin 3 → R)
    (y z : Fin (marks L) → Fin (width L) → R)
    (hy : Supported L y) (hz : Supported L z)
    (q : Rows L) (c : OwnCol L) (h : rowHome L q < ownHome L c) :
    ownEntry L x y z q c=0 := by
  classical
  rcases c with ⟨p,l|j|k⟩
  · by_cases hy' : Move L (blockOfMark L p) (blockOfCoord L q.2.1)
    · by_cases hz' : Move L (blockOfMark L p) (blockOfCoord L q.2.2)
      · exact (not_lt_of_ge (sector_mono L _ _ _ _ hy' hz') h).elim
      · simp [ownEntry,hz p _ hz']
    · simp [ownEntry,hy p _ hy']
  · by_cases he : j=q.2.1
    · subst j
      by_cases hz' : Move L (blockOfMark L p) (blockOfCoord L q.2.2)
      · exact (not_lt_of_ge (sector_mono L _ _ _ _ (Or.inl rfl) hz') h).elim
      · simp [ownEntry,hz p _ hz']
    · simp [ownEntry,he]
  · by_cases he : k=q.2.2
    · subst k
      by_cases hy' : Move L (blockOfMark L p) (blockOfCoord L q.2.1)
      · exact (not_lt_of_ge (sector_mono L _ _ _ _ hy' (Or.inl rfl)) h).elim
      · simp [ownEntry,hy p _ hy']
    · simp [ownEntry,he]

/-- Probe supports for a pure cross, or the anchor-plus-satellite
jet block. Both use the same Move condition. -/
def ProbeAllowed (L : Layout) (i : Block L) (y : Fin (width L) → R) : Prop :=
  ∀ j,¬Move L i (blockOfCoord L j) → y j=0

theorem probe_zero_before (L : Layout) (i j : Block L)
    (y z : Fin (width L) → R)
    (hy : ProbeAllowed L i y) (hz : ProbeAllowed L j z)
    (p q : Fin (width L))
    (h : sector L (blockOfCoord L p) (blockOfCoord L q) < sector L i j) :
    y p*z q=0 := by
  classical
  by_cases h₁ : Move L i (blockOfCoord L p)
  · by_cases h₂ : Move L j (blockOfCoord L q)
    · exact (not_lt_of_ge (sector_mono L _ _ _ _ h₁ h₂) h).elim
    · rw [hz q h₂,mul_zero]
  · rw [hy p h₁,zero_mul]

/-- The actual global matrix with E first-only pairs, each assigned
to a source pair of macro blocks. -/
abbrev Col (L : Layout) (E : ℕ) := OwnCol L ⊕ (Fin E × Fin 3)

def actual (L : Layout) (E : ℕ) (x : Fin (marks L) → Fin 3 → R)
    (y z : Fin (marks L) → Fin (width L) → R)
    (u v : Fin E → Fin (width L) → R) : Matrix (Rows L) (Col L E) R :=
  fun q c => match c with
  | .inl c => ownEntry L x y z q c
  | .inr (p,l) => if l=q.1 then u p q.2.1*v p q.2.2 else 0

def colHome (L : Layout) (E : ℕ) (a b : Fin E → Block L)
    (c : Col L E) : Fin (sectorCount L) :=
  match c with
  | .inl c => ownHome L c
  | .inr (p,_) => sector L (a p) (b p)

theorem actual_zero_before (L : Layout) (E : ℕ)
    (x : Fin (marks L) → Fin 3 → R)
    (y z : Fin (marks L) → Fin (width L) → R)
    (u v : Fin E → Fin (width L) → R)
    (a b : Fin E → Block L)
    (hy : Supported L y) (hz : Supported L z)
    (hu : ∀ p,ProbeAllowed L (a p) (u p))
    (hv : ∀ p,ProbeAllowed L (b p) (v p))
    (q : Rows L) (c : Col L E) (h : rowHome L q < colHome L E a b c) :
    actual L E x y z u v q c=0 := by
  rcases c with c|⟨p,l⟩
  · exact own_zero_before L x y z hy hz q c h
  · have H := probe_zero_before L (a p) (b p) (u p) (v p)
        (hu p) (hv p) q.2.1 q.2.2 h
    simp [actual,H]

section Rank

variable {Q D P : Type} [Fintype Q] [Fintype D]

abbrev Fiber {T : Type} {n : ℕ} (f : T → Fin n) (i : Fin n) := {q : T // f q=i}

noncomputable def tile {n : ℕ}
    (M : Matrix Q D (MvPolynomial P ℂ)) (rh : Q → Fin n) (ch : D → Fin n)
    (i : Fin n) :
    Matrix (Fiber rh i) (Fiber ch i) (MvPolynomial P ℂ) :=
  M.submatrix Subtype.val Subtype.val

/-- Actual indexed row/column sectors, without treating the diagonal
tiles as independently chosen matrices. This consumes any proven
tile ranks on the SAME underlying polynomial matrix. -/
theorem rank_of_homes {n : ℕ}
    (M : Matrix Q D (MvPolynomial P ℂ)) (rh : Q → Fin n) (ch : D → Fin n)
    (k : Fin n → ℕ)
    (hz : ∀ q c,rh q < ch c → M q c=0)
    (hlocal : ∀ i,∃ x : P → ℂ,k i ≤((tile M rh ch i).map (eval x)).rank) :
    ∃ x : P → ℂ,(∑ i,k i) ≤(M.map (eval x)).rank := by
  classical
  let I (i : Fin n) := Fiber rh i
  let U (i : Fin n) := Fiber ch i
  let (i : Fin n) : Fintype (I i) := inferInstanceAs (Fintype (Fiber rh i))
  let (i : Fin n) : Fintype (U i) := inferInstanceAs (Fintype (Fiber ch i))
  let N : Matrix (Σ i,I i) (Σ i,U i) (MvPolynomial P ℂ) :=
    M.submatrix (fun p => p.2.val) (fun p => p.2.val)
  have hzero (b d : Fin n) (hbd : b < d) (i : I b) (j : U d) :
      N ⟨b,i⟩ ⟨d,j⟩=0 := by
    apply hz
    rw [i.property,j.property]
    exact hbd
  obtain ⟨A,hA,hgood⟩ := SatelliteOrderedPrefixAssembly.common_prefix_rank
    (T:=Unit) (fun _ => I) (fun _ => U) (fun _ => N) (fun _ => k)
    (fun _ => hzero) (fun _ i => hlocal i)
  have hex : ∃ x : P → ℂ,eval x A≠0 := by
    by_contra! h
    apply hA
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩ := hex
  have H := hgood x hx ()
  refine ⟨x,H.trans ?_⟩
  exact Matrix.rank_submatrix_le (M.map (eval x))
    (fun p : Σ i,I i => p.2.val) (fun p : Σ i,U i => p.2.val)

end Rank

#print axioms sector_mono
#print axioms own_zero_before
#print axioms actual_zero_before
#print axioms rank_of_homes

end ResearchVerification.Friedland.SquareH2.SatelliteSquareSupport
