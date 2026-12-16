import Coverage

/-! FORTYEIGHT §4. Certified comparison routing over all real seams, expressed
as integer products at the input.  Aspect numerators use denominator 32,
ratio numerators denominator 80.  A ratio interval is open on the left.
The three geometric implications are not consequences of this routing lemma. -/
namespace RectangularH3.FortyEight.Route65

structure Box where
  amin : Nat
  amax : Nat
  x : Nat
  z : Nat
  lo : Nat
  hi : Nat

inductive Gate where
  | wide | mixed | submersion | empty

inductive Tree where
  | leaf : Gate → Box → Tree
  | axis : Nat → Tree → Tree → Tree
  | aspect : Nat → Tree → Tree → Tree
  | ratio : Nat → Tree → Tree → Tree

def Box.contains (p : Box) (a b t E : Nat) : Prop :=
  p.amin ≤ a ∧ a ≤ p.amax ∧ p.x*a ≤ 32*b ∧ 32*b ≤ p.z*a ∧
    p.lo*t < 80*E ∧ 80*E ≤ p.hi*t

def Box.covers (p q : Box) : Bool :=
  decide (p.amin ≤ q.amin ∧ q.amax ≤ p.amax ∧ p.x ≤ q.x ∧ q.z ≤ p.z ∧
    p.lo ≤ q.lo ∧ q.hi ≤ p.hi)

def Box.void (p : Box) : Bool :=
  decide ((64 ≤ p.x ∧ p.hi ≤ 160) ∨
    (128 ≤ p.x ∧ 240*p.amax ≤ 7*p.lo))

def Gate.valid : Gate → Box → Bool
  | .empty,p => p.void
  | _,_ => true

def Tree.check : Tree → Box → Bool
  | .leaf k p,q => p.covers q && k.valid p
  | .axis m l r,q => l.check {q with amax := m} && r.check {q with amin := m+1}
  | .aspect m l r,q => l.check {q with z := m} && r.check {q with x := m}
  | .ratio m l r,q => l.check {q with hi := m} && r.check {q with lo := m}

def Tree.has : Tree → Gate → Box → Prop
  | .leaf k p,g,q => g=k ∧ q=p
  | .axis _ l r,g,q => l.has g q ∨ r.has g q
  | .aspect _ l r,g,q => l.has g q ∨ r.has g q
  | .ratio _ l r,g,q => l.has g q ∨ r.has g q

def root (s : Nat) : Box := ⟨48,64,32,12800,80*s,80*(s+1)⟩

variable {a b t E c R : Nat} {p q : Box}

theorem Box.monotone (hp : p.covers q = true) (hq : q.contains a b t E) :
    p.contains a b t E := by
  unfold covers at hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := of_decide_eq_true hp
  obtain ⟨m,n,x,z,l,u⟩ := hq
  exact ⟨Nat.le_trans h₁ m,Nat.le_trans n h₂,
    Nat.le_trans (Nat.mul_le_mul_right a h₃) x,Nat.le_trans z (Nat.mul_le_mul_right a h₄),
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right t h₅) l,Nat.le_trans u (Nat.mul_le_mul_right t h₆)⟩

theorem Box.exclude (hp : p.void = true) (h : p.contains a b t E)
    (ht : t+2=a+b) (he : 3*b<E) (hw : 4*a≤b → 7*E≤3*a*t) : False := by
  obtain ⟨_,ha,hx,_,hl,hu⟩ := h
  unfold void at hp
  rcases of_decide_eq_true hp with ⟨hm,hn⟩|⟨hm,hn⟩
  · have hmx := Nat.mul_le_mul_right a hm
    have hhx := Nat.mul_le_mul_right t hn
    omega
  · have hmx := Nat.mul_le_mul_right a hm
    have h₁ := hw (by omega)
    have h₂ := Nat.mul_le_mul_right t ha
    have h₃ := Nat.mul_le_mul_right t hn
    rw [Nat.mul_assoc] at h₁
    rw [Nat.mul_assoc,Nat.mul_assoc] at h₃
    omega

theorem Tree.route (v : Tree) (hc : v.check q = true) (hq : q.contains a b t E)
    (ht : t+2=a+b) (he : 3*b<E) (hw : 4*a≤b → 7*E≤3*a*t) :
    ∃ k p, v.has k p ∧ p.contains a b t E ∧ k ≠ .empty := by
  induction v generalizing q with
  | leaf g w =>
    rw [check,Bool.and_eq_true] at hc
    have hh := Box.monotone hc.1 hq
    refine ⟨g,w,⟨rfl,rfl⟩,hh,?_⟩
    rintro rfl
    exact w.exclude hc.2 hh ht he hw
  | axis m l r il ir =>
    rw [check,Bool.and_eq_true] at hc
    obtain ⟨u,v,x,z,d,e⟩ := hq
    by_cases h : a≤m
    · obtain ⟨k,p,hh,hp,hk⟩ := il hc.1 ⟨u,h,x,z,d,e⟩
      exact ⟨k,p,Or.inl hh,hp,hk⟩
    · obtain ⟨k,p,hh,hp,hk⟩ := ir hc.2 ⟨Nat.lt_of_not_ge h,v,x,z,d,e⟩
      exact ⟨k,p,Or.inr hh,hp,hk⟩
  | aspect m l r il ir =>
    rw [check,Bool.and_eq_true] at hc
    obtain ⟨u,v,x,z,d,e⟩ := hq
    by_cases h : 32*b≤m*a
    · obtain ⟨k,p,hh,hp,hk⟩ := il hc.1 ⟨u,v,x,h,d,e⟩
      exact ⟨k,p,Or.inl hh,hp,hk⟩
    · obtain ⟨k,p,hh,hp,hk⟩ := ir hc.2 ⟨u,v,Nat.le_of_not_ge h,z,d,e⟩
      exact ⟨k,p,Or.inr hh,hp,hk⟩
  | ratio m l r il ir =>
    rw [check,Bool.and_eq_true] at hc
    obtain ⟨u,v,x,z,d,e⟩ := hq
    by_cases h : 80*E≤m*t
    · obtain ⟨k,p,hh,hp,hk⟩ := il hc.1 ⟨u,v,x,z,d,h⟩
      exact ⟨k,p,Or.inl hh,hp,hk⟩
    · obtain ⟨k,p,hh,hp,hk⟩ := ir hc.2 ⟨u,v,x,z,Nat.lt_of_not_ge h,e⟩
      exact ⟨k,p,Or.inr hh,hp,hk⟩

/-- A residual point only needs the lower critical inequality, not the
second rounding estimate. The exact grid and slab hypotheses are unchanged. -/
theorem point (hs : Strict a b c) (ha : 48≤a) (hu : a≤64) (hb : b<400*a)
    (hc : L a b≤c) (he : 3*b<E) (hr : E+R=a*b) (hR : E*c≤R*L a b)
    (hy : E / L a b * L a b<E)
    (hgap : 4*a≤b → b<3*(c-L a b)) :
    let s := E / L a b
    1≤s ∧ s≤31 ∧ (root s).contains a b (L a b) E ∧ (4*a≤b → 7*E≤3*a*L a b) := by
  let s := E / L a b
  have hab := hs.ordered₁
  have hl : 0<L a b ∧ b≤L a b ∧ L a b≤2*b := by unfold L;omega
  have h₀ : E≤R := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left E hc) hR) hl.1
  have h₁ : 1≤s := (Nat.le_div_iff_mul_le hl.1).mpr (by rw [Nat.one_mul];omega)
  have h₂ : s*b<E := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left s hl.2.1) hy
  have h₃ : 2*s<a := Nat.lt_of_mul_lt_mul_right (show 2*s*b<a*b by rw [Nat.mul_assoc];omega)
  have h₄ : E<(s+1)*L a b := (Nat.div_lt_iff_lt_mul hl.1).mp (Nat.lt_succ_self s)
  refine ⟨h₁,by omega,⟨ha,hu,?_,?_,?_,?_⟩,?_⟩
  · change 32*a≤32*b;omega
  · change 32*b≤12800*a;omega
  · change 80*s*L a b<80*E
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hy (by decide)
  · change 80*(E)≤80*(s+1)*L a b
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 80 (Nat.le_of_lt h₄)
  intro h
  have hd := hgap h
  have h₅ : E*(L a b+c)≤a*b*L a b := by
    rw [Nat.mul_add,←hr,Nat.add_mul]
    exact Nat.add_le_add_left hR _
  apply Nat.le_of_mul_le_mul_right _ (show 0<b by omega)
  calc
    7*E*b = E*(7*b) := by rw [Nat.mul_comm 7 E,Nat.mul_assoc]
    _ ≤ E*(3*(L a b+c)) := Nat.mul_le_mul_left _ (by omega)
    _ = 3*(E*(L a b+c)) := Nat.mul_left_comm _ _ _
    _ ≤ 3*(a*b*L a b) := Nat.mul_le_mul_left 3 h₅
    _ = 3*a*L a b*b := by
      rw [Nat.mul_comm (a*b) (L a b),← Nat.mul_assoc (L a b),Nat.mul_comm (L a b) a,
        ← Nat.mul_assoc,← Nat.mul_assoc]

#print axioms Tree.route
#print axioms point
end RectangularH3.FortyEight.Route65
