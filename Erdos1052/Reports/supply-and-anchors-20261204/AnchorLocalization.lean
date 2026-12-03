import Std

/-! Effective separation from two and localization of large anchor factors.
Everything is expressed with natural-number products; no division or rounding
enters the proofs. For a factor U/V its reciprocal deficit is (U−V)/U. -/
namespace Erdos1052.AnchorLocalization

def prod (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k+1 => prod f k * f k

theorem prod_pos (f : Nat → Nat) (k : Nat) (positive : ∀ i, i < k → 0 < f i) :
    0 < prod f k := by
  induction k with
  | zero => simp [prod]
  | succ k ih =>
    exact Nat.mul_pos (ih (fun i hi => positive i (by omega)))
      (positive k (Nat.lt_succ_self _))

theorem prod_le_power (f : Nat → Nat) (B k : Nat)
    (bounded : ∀ i, i < k → f i ≤ B) : prod f k ≤ B^k := by
  induction k with
  | zero => simp [prod]
  | succ k ih =>
    rw [prod, Nat.pow_succ]
    exact Nat.mul_le_mul (ih fun i hi => bounded i (by omega)) (bounded k (by omega))

/-- G k is a denominator for a uniform gap below 2 among products of k
factors (1+1/n). The version here also covers even positive denominators. -/
def gapDen : Nat → Nat
  | 0 => 1
  | k+1 => 2*gapDen k + (4*gapDen k)^(k+1)

theorem gapDen_pos (k : Nat) : 0 < gapDen k := by
  induction k with
  | zero => decide
  | succ k ih => simp only [gapDen]; omega

theorem gapDen_mono_step (k : Nat) : gapDen k ≤ gapDen (k+1) := by
  simp only [gapDen]
  omega

/-- Input denominators are listed in nondecreasing order. For any strictly
subcritical product P/D of the indicated shape, D ≤ G(k)(2D−P). -/
theorem rationalGap (f : Nat → Nat) (k : Nat)
    (sorted : ∀ i j, i ≤ j → j < k → f i ≤ f j)
    (positive : ∀ i, i < k → 0 < f i) (gap : Nat) (hg : 0 < gap)
    (mass : prod (fun i => f i+1) k + gap = 2*prod f k) :
    prod f k ≤ gapDen k * gap := by
  induction k generalizing gap with
  | zero => simp_all [prod, gapDen]; omega
  | succ k ih =>
    let P := prod (fun i => f i+1) k
    let D := prod f k
    let n := f k
    let G := gapDen k
    change P*(n+1) + gap = 2*(D*n) at mass
    change D*n ≤ (2*G+(4*G)^(k+1))*gap
    have hn : 0 < n := positive k (by omega)
    have smaller : P < 2*D := by
      by_cases h : P < 2*D
      · exact h
      · have h' : 2*D ≤ P := by omega
        have mul := Nat.mul_le_mul_right n h'
        rw [Nat.mul_assoc] at mul
        rw [Nat.mul_add, Nat.mul_one] at mass
        omega
    let g := 2*D-P
    have hg' : 0 < g := by dsimp [g]; omega
    have prefixEq : P+g = 2*D := by dsimp [g]; omega
    have Dbound : D ≤ G*g := ih (fun i j hij hj => sorted i j hij (by omega))
      (fun i hi => positive i (by omega)) _ hg' prefixEq
    by_cases large : 4*G ≤ n
    · have eqn : P+gap = g*n := by
        have h := congrArg (fun z => z*n) prefixEq
        simp only [Nat.add_mul, Nat.mul_assoc] at h
        rw [Nat.mul_add, Nat.mul_one] at mass
        omega
      have four : 2*P ≤ g*n := by
        calc
          2*P ≤ 2*(2*D) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ 2*(2*(G*g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ Dbound)
          _ = g*(4*G) := by change 2*(2*(G*g))=g*((2*2)*G); ac_rfl
          _ ≤ g*n := Nat.mul_le_mul_left g large
      have half : g*n ≤ 2*gap := by omega
      calc
        D*n ≤ (G*g)*n := Nat.mul_le_mul_right _ Dbound
        _ = G*(g*n) := Nat.mul_assoc _ _ _
        _ ≤ G*(2*gap) := Nat.mul_le_mul_left _ half
        _ = (2*G)*gap := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right gap (by omega)
    · have B : ∀ i, i < k+1 → f i ≤ 4*G := by
        intro i hi
        have hl : f i ≤ n := sorted i k (by omega) (by omega)
        omega
      have hd := prod_le_power f (4*G) (k+1) B
      change D*n ≤ (4*G)^(k+1) at hd
      calc
        D*n ≤ (4*G)^(k+1) := hd
        _ ≤ 2*G+(4*G)^(k+1) := by omega
        _ ≤ _ := Nat.le_mul_of_pos_right _ hg


theorem prod_le_prod (u v : Nat → Nat) (k : Nat)
    (le : ∀ i, i < k → v i ≤ u i) : prod v k ≤ prod u k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.mul_le_mul (ih (fun i hi => le i (by omega))) (le k (by omega))

/-- Union bound for reciprocal deficits of positive fractions. Written as an
additive inequality, it also holds when a numerator or denominator vanishes. -/
theorem tailUnionBound (u v : Nat → Nat) (k T : Nat)
    (le : ∀ i, i < k → v i ≤ u i)
    (small : ∀ i, i < k → T*(u i-v i) ≤ u i) :
    T*prod u k ≤ T*prod v k + k*prod u k := by
  induction k with
  | zero => simp [prod]
  | succ k ih =>
    let P := prod u k
    let Q := prod v k
    have old : T*P ≤ T*Q+k*P :=
      ih (fun i hi => le i (by omega)) (fun i hi => small i (by omega))
    have below : Q ≤ P := prod_le_prod u v k (fun i hi => le i (by omega))
    have edge := small k (Nat.lt_succ_self _)
    have split : v k+(u k-v k)=u k := by have h := le k (Nat.lt_succ_self _); omega
    have hu : T*u k ≤ T*v k + u k := by
      calc
        T*u k = T*(v k+(u k-v k)) := congrArg (T*·) split.symm
        _ = T*v k+T*(u k-v k) := Nat.mul_add _ _ _
        _ ≤ _ := Nat.add_le_add_left edge _
    change T*(P*u k) ≤ T*(Q*v k)+(k+1)*(P*u k)
    calc
      T*(P*u k) = (T*P)*u k := by ac_rfl
      _ ≤ (T*Q+k*P)*u k := Nat.mul_le_mul_right _ old
      _ = Q*(T*u k)+(k*P)*u k := by rw [Nat.add_mul]; ac_rfl
      _ ≤ Q*(T*v k+u k)+(k*P)*u k :=
        Nat.add_le_add_right (Nat.mul_le_mul_left Q hu) _
      _ = T*(Q*v k)+(Q*u k+k*(P*u k)) := by rw [Nat.mul_add]; ac_rfl
      _ ≤ T*(Q*v k)+(P*u k+k*(P*u k)) :=
        Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ below) _) _
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl

/-- Prefix ratio P/D and tail ratio U/V have exact product 2. T bounds
all reciprocal deficits as in tailUnionBound. If (2D−P)/D ≥ 1/G then
T cannot exceed twice the number of tail factors times G. -/
theorem tailThreshold (P D g G T U V count : Nat) (hU : 0 < U) (hg : 0 < g)
    (prefixEq : P+g=2*D) (gapBound : D ≤ G*g)
    (exactMass : P*U=(2*D)*V) (tailBound : T*U ≤ T*V+count*U) :
    T ≤ 2*count*G := by
  have key : T*(g*U) ≤ (2*D)*(count*U) := by
    have le := Nat.mul_le_mul_left (2*D) tailBound
    have lhs : (2*D)*(T*U) = T*(P*U)+T*(g*U) := by
      rw [← prefixEq, Nat.add_mul]; ac_rfl
    have rhs : (2*D)*(T*V+count*U) = T*(P*U)+(2*D)*(count*U) := by
      rw [Nat.mul_add, exactMass]; ac_rfl
    rw [lhs,rhs] at le
    omega
  have key' : (T*g)*U ≤ ((2*count)*D)*U := by
    calc
      _ = T*(g*U) := by ac_rfl
      _ ≤ _ := key
      _ = _ := by ac_rfl
  have justGap := Nat.le_of_mul_le_mul_right key' hU
  apply Nat.le_of_mul_le_mul_right (c := g) _ hg
  calc
    _ ≤ _ := justGap
    _ ≤ (2*count)*(G*g) := Nat.mul_le_mul_left _ gapBound
    _ = _ := by ac_rfl

/-- For a ray with original full anchor block X=b^t ≥ b and Z=2^L,
the telescoped ray has unreduced ratio U/V below (b+1)/(b−1).
The following is its reciprocal-deficit version, including zero length. -/
theorem rayDeficit (b X Z : Nat) (hb : 0 < b) (hX : b ≤ X) :
    let U := (X+1)*Z*b
    let V := X*(1+Z*(b-1))
    (b+1)*(U-V) ≤ 2*U := by
  dsimp only
  let U := (X+1)*Z*b
  let V := X*(1+Z*(b-1))
  change (b+1)*(U-V) ≤ 2*U
  have lb : b*(X+1) ≤ (b+1)*X := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    exact Nat.add_le_add_left hX _
  have ratio : (b-1)*U ≤ (b+1)*V := by
    calc
      _ = (Z*(b-1))*(b*(X+1)) := by dsimp [U]; ac_rfl
      _ ≤ (Z*(b-1))*((b+1)*X) := Nat.mul_le_mul_left _ lb
      _ = ((b+1)*X)*(Z*(b-1)) := Nat.mul_comm _ _
      _ ≤ ((b+1)*X)*(1+Z*(b-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by dsimp [V]; ac_rfl
  by_cases order : V ≤ U
  · have split : (b+1)*V+(b+1)*(U-V)=(b+1)*U := by
      rw [← Nat.mul_add]; congr 1; omega
    have decomp : (b+1)*U=(b-1)*U+2*U := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  · have zz : U-V=0 := by omega
    simp [zz]

/-- A positive return of 2 modulo b produces a proper divisor b of the
corresponding dyadic label. For an odd prime b, Fermat gives k=b−1. -/
theorem rayLengthAtReturn (b k L : Nat) (hb : 1<b) (hk : 0<k)
    (period : 2^k % b=1)
    (allPrime : ∀ i, i ≤ L → ∀ p, p ∣ 1+2^i*(b-1) →
      p=1 ∨ p=1+2^i*(b-1)) : L<k := by
  have h1 : 1%b=1 := Nat.mod_eq_of_lt hb
  have hb1 : (b-1)%b=b-1 := Nat.mod_eq_of_lt (by omega)
  have dvd : b ∣ 1+2^k*(b-1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod,period,h1,hb1,Nat.one_mul,hb1]
    have eq : 1+(b-1)=b := by omega
    rw [eq,Nat.mod_self]
  have base : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1 ≤ k)
  have scaled := Nat.mul_le_mul_right (b-1) base
  by_cases small : L<k
  · exact small
  · have hp := allPrime k (by omega) b dvd
    omega

/-- Localization at one prefix. There are m remaining anchors as well as
the binary block at index 0. b i is the base of the i-th remaining anchor.
A=2^a+1 in the application. The cut may already include every anchor. -/
theorem localize (f u v b : Nat → Nat) (k m A : Nat)
    (sorted : ∀ i j, i ≤ j → j < k → f i ≤ f j)
    (pos : ∀ i, i < k → 0 < f i)
    (subcritical : prod (fun i => f i+1) k < 2*prod f k)
    (uPos : ∀ i, i < m+1 → 0 < u i)
    (le : ∀ i, i < m+1 → v i ≤ u i)
    (exactMass : prod (fun i => f i+1) k * prod u (m+1) =
      (2*prod f k)*prod v (m+1))
    (binary : A*(u 0-v 0) ≤ u 0)
    (anchors : ∀ i, i < m → (b i+1)*(u (i+1)-v (i+1)) ≤ 2*u (i+1)) :
    let T := 2*(m+1)*gapDen k+1
    A < T ∨ ∃ i, i < m ∧ b i+1 < 2*T := by
  dsimp only
  let P := prod (fun i => f i+1) k
  let D := prod f k
  let T := 2*(m+1)*gapDen k+1
  let g := 2*D-P
  change P < 2*D at subcritical
  change A < T ∨ ∃ i, i < m ∧ b i+1 < 2*T
  have hg : 0 < g := by dsimp [g]; omega
  have eqg : P+g=2*D := by dsimp [g]; omega
  have hG := rationalGap f k sorted pos g hg eqg
  by_cases smallA : A < T
  · exact Or.inl smallA
  · right
    by_cases found : ∃ i, i < m ∧ b i+1 < 2*T
    · exact found
    · exfalso
      have each : ∀ i, i < m+1 → T*(u i-v i) ≤ u i := by
        intro i hi
        cases i with
        | zero =>
          exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : T ≤ A)) binary
        | succ i =>
          have idx : i < m := by omega
          have big : 2*T ≤ b i+1 := by
            by_cases h : b i+1 < 2*T
            · exact False.elim (found ⟨i,idx,h⟩)
            · omega
          have scaled := Nat.le_trans (Nat.mul_le_mul_right (u (i+1)-v (i+1)) big)
              (anchors i idx)
          rw [Nat.mul_assoc] at scaled
          omega
      have upper := tailThreshold P D g (gapDen k) T (prod u (m+1)) (prod v (m+1)) (m+1)
        (prod_pos _ _ uPos) hg eqg hG exactMass (tailUnionBound u v (m+1) T le each)
      dsimp [T] at upper
      omega

private theorem monoOfStep (F : Nat → Nat) (step : ∀ j, F j ≤ F (j+1))
    (i j : Nat) (le : i ≤ j) : F i ≤ F j := by
  induction j with
  | zero =>
    have z : i=0 := by omega
    simp [z]
  | succ j ih =>
    by_cases e : i=j+1
    · simp [e]
    · exact Nat.le_trans (ih (by omega)) (step j)

def threshold (m k : Nat) := 2*(m+1)*gapDen k+1

def vertexBound (m : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => vertexBound m j + 2*threshold m (vertexBound m j)

theorem vertexBound_mono (m i j : Nat) (le : i ≤ j) :
    vertexBound m i ≤ vertexBound m j :=
  monoOfStep _ (fun t => by simp only [vertexBound]; omega) _ _ le

theorem threshold_mono (m n k l : Nat) (mn : m ≤ n) (kl : k ≤ l) :
    threshold m k ≤ threshold n l := by
  have gg := monoOfStep _ gapDen_mono_step k l kl
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) gg) 1

/-- Iterates localization across m sorted anchors. r i counts odd labels
already covered; the next ray contains at most b i vertices by the
Fermat obstruction for the ray based at b i. The cut premise is supplied
by localize even at the final cut i=m, where the binary factor remains. -/
theorem fixedAnchorBound (m A : Nat) (r b : Nat → Nat)
    (empty : r 0=0)
    (covered : ∀ i, i < m → r (i+1) ≤ r i+b i)
    (cut : ∀ i, i ≤ m →
      A < threshold (m-i) (r i) ∨ i<m ∧ b i+1 < 2*threshold (m-i) (r i)) :
    A < threshold m (vertexBound m m) := by
  by_cases h : A < threshold m (vertexBound m m)
  · exact h
  · exfalso
    have below : ∀ j, j ≤ m → r j ≤ vertexBound m j := by
      intro j
      induction j with
      | zero => simp [empty,vertexBound]
      | succ j ih =>
        intro hj
        have jm : j < m := by omega
        have old := ih (by omega)
        have x := threshold_mono (m-j) m (r j) (vertexBound m j) (by omega) old
        have y := threshold_mono m m (vertexBound m j) (vertexBound m m)
          (Nat.le_refl _) (vertexBound_mono m j m (by omega))
        have cc := cut j (by omega)
        have bound := covered j jm
        simp only [vertexBound]
        omega
    have last := below m (Nat.le_refl _)
    have t := threshold_mono (m-m) m (r m) (vertexBound m m) (by omega) last
    have disj := cut m (Nat.le_refl _)
    omega

/-- Data for a cut of actual anchored paths, allowing a fresh reordering
of the covered primary powers at each cut. u and v may be any positive
representatives of the factors, so cancelling gcds is unnecessary. -/
structure CutData (r left A : Nat) (base : Nat → Nat) where
  den : Nat → Nat
  u : Nat → Nat
  v : Nat → Nat
  sorted : ∀ i j, i ≤ j → j < r → den i ≤ den j
  pos : ∀ i, i < r → 0 < den i
  belowTwo : prod (fun i => den i+1) r < 2*prod den r
  numeratorPos : ∀ i, i < left+1 → 0 < u i
  le : ∀ i, i < left+1 → v i ≤ u i
  exactMass : prod (fun i => den i+1) r * prod u (left+1) =
    (2*prod den r)*prod v (left+1)
  binary : A*(u 0-v 0) ≤ u 0
  anchors : ∀ i, i < left → (base i+1)*(u (i+1)-v (i+1)) ≤ 2*u (i+1)

/-- Effective upper bound on 2^a+1 from a finite natural-number encoding
of the exact factorizations at all cuts. No premise here assumes localization
or a lower bound on an arithmetic gap. -/
theorem effectiveAnchorBound (m a : Nat) (r b : Nat → Nat)
    (empty : r 0=0) (covered : ∀ i, i < m → r (i+1) ≤ r i+b i)
    (order : ∀ i j, i ≤ j → j < m → b i ≤ b j)
    (cuts : ∀ i, i ≤ m → CutData (r i) (m-i) (2^a+1) (fun j => b (i+j))) :
    2^a+1 < threshold m (vertexBound m m) := by
  apply fixedAnchorBound m (2^a+1) r b empty covered
  intro i hi
  let c := cuts i hi
  have loc := localize c.den c.u c.v (fun j => b (i+j)) (r i) (m-i) (2^a+1)
    c.sorted c.pos c.belowTwo c.numeratorPos c.le c.exactMass c.binary c.anchors
  change 2^a+1 < threshold (m-i) (r i) ∨
    ∃ j, j < m-i ∧ b (i+j)+1 < 2*threshold (m-i) (r i) at loc
  rcases loc with small | ⟨j,hj,small⟩
  · exact Or.inl small
  · have base := order i (i+j) (by omega) (by omega)
    exact Or.inr ⟨by omega, by omega⟩

#print axioms rationalGap
#print axioms tailUnionBound
#print axioms tailThreshold
#print axioms rayDeficit
#print axioms rayLengthAtReturn
#print axioms localize
#print axioms fixedAnchorBound
#print axioms effectiveAnchorBound

end Erdos1052.AnchorLocalization
