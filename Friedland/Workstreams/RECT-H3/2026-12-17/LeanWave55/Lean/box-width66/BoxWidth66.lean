import BoxRows65

/-! FORTYEIGHT §1. All width-tagged leaves imply the *actual* quadratic
inequality, not just a ratio comparison.  Only integer arithmetic is used. -/
namespace RectangularH3.FortyEight.Route65

def W (s : Nat) := s*(s-1)

def quota (s : Nat) :=
  if s≤9 then 3 else if s≤14 then 7 else if s=15 then 13 else if s≤19 then 10 else s-9

def width (s t Y : Nat) : Prop :=
  6≤s ∧ Y*Y+2*W s*Y ≤ quota s*t*W s

def bill (s B D U : Nat) :=
  decide (0<D ∧ U*(U*B+D*(2*W s)) ≤ (D*D)*(quota s*W s))

def Box.upper (p : Box) := p.amax + p.z*p.amax/32 - 2

def Box.fits (p : Box) (s : Nat) : Bool :=
  let B := p.upper
  decide (6≤s) && (
    bill s B 80 (p.hi-80*s) ||
    (bill s B B (B-s*(s+1)) ||
    (decide (128≤p.x) && (
      bill s B 7 (3*p.amax-7*s) ||
      (decide (p.z≤4608) && bill s B 183 (78*p.amax-183*s))))))

def Gate.widthTest (s : Nat) : Gate → Box → Bool
  | .wide,p => p.fits s
  | _,_ => true

def Tree.widths (s : Nat) : Tree → Bool
  | .leaf g p => Gate.widthTest s g p
  | .axis _ l r => l.widths s && r.widths s
  | .aspect _ l r => l.widths s && r.widths s
  | .ratio _ l r => l.widths s && r.widths s

variable {a b E c t R s Y B D U : Nat} {p : Box}

theorem exact_width (hs : 6≤s) (ht : t≤B) (h : bill s B D U = true) (hy : D*Y≤U*t) :
    width s t Y := by
  unfold bill at h
  obtain ⟨hd,hb⟩ := of_decide_eq_true h
  have hv : D*(Y+2*W s) ≤ U*B + D*(2*W s) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add_right (Nat.le_trans hy (Nat.mul_le_mul_left _ ht)) _
  refine ⟨hs,?_⟩
  rw [Nat.mul_comm (2*W s) Y,← Nat.mul_add,Nat.mul_right_comm (quota s) t]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hd hd)
  calc
    D*D*(Y*(Y+2*W s)) = D*Y*(D*(Y+2*W s)) := Nat.mul_mul_mul_comm _ _ _ _
    _ ≤ U*t*(U*B+D*(2*W s)) := Nat.mul_le_mul hy hv
    _ = U*(U*B+D*(2*W s))*t := Nat.mul_right_comm _ _ _
    _ ≤ D*D*(quota s*W s)*t := Nat.mul_le_mul_right _ hb
    _ = D*D*(quota s*W s*t) := Nat.mul_assoc _ _ _

theorem shift (h : E=s*t+Y) (hp : D*E≤U*t) : D*Y≤(U-D*s)*t := by
  rw [Nat.sub_mul,Nat.mul_assoc]
  rw [h,Nat.mul_add] at hp
  omega

theorem price (hb : 0<b) (hr : E+R=a*b) (hp : E*c≤R*t) (hn : D*b≤U*(t+c)) :
    D*E≤U*a*t := by
  have h : E*(t+c)≤a*b*t := by
    rw [Nat.mul_add,←hr,Nat.add_mul]
    exact Nat.add_le_add_left hp _
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    D*E*b = E*(D*b) := by rw [Nat.mul_comm D E,Nat.mul_assoc]
    _ ≤ E*(U*(t+c)) := Nat.mul_le_mul_left _ hn
    _ = U*(E*(t+c)) := Nat.mul_left_comm _ _ _
    _ ≤ U*(a*b*t) := Nat.mul_le_mul_left U h
    _ = U*a*t*b := by rw [Nat.mul_right_comm a b t,← Nat.mul_assoc,← Nat.mul_assoc]

theorem Box.actual (hf : p.fits s = true) (h : p.contains a b t E)
    (ha : 48≤a) (ht : t+2=a+b) (hr : E+R=a*b) (hp : E*c≤R*t)
    (hg : 4*a≤b → b<3*(c-t)) (hy : E=s*t+Y) (hl : Y+s*(s+1)≤t) :
    width s t Y := by
  obtain ⟨_,hu,hx,hz,_,hd⟩ := h
  have hB : t≤p.upper := by
    have h₁ : b ≤ p.z*p.amax/32 := (Nat.le_div_iff_mul_le (by decide : 0<32)).mpr (by
      rw [Nat.mul_comm b 32]
      exact Nat.le_trans hz (Nat.mul_le_mul_left _ hu))
    unfold upper
    omega
  simp only [fits,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hf
  rcases hf with ⟨hs,h₁|h₂|⟨h₃,h₄|⟨h₅,h₆⟩⟩⟩
  · exact exact_width hs hB h₁ (shift hy hd)
  · apply exact_width hs hB h₂
    rw [Nat.sub_mul]
    have h₇ := Nat.mul_le_mul_left p.upper hl
    rw [Nat.mul_add] at h₇
    have h₈ := Nat.mul_le_mul_left (s*(s+1)) hB
    rw [Nat.mul_comm (s*(s+1)) p.upper] at h₈
    omega
  · have h₇ := Nat.mul_le_mul_right a h₃
    have h₈ := hg (by omega)
    apply exact_width hs hB h₄
    apply shift hy
    exact Nat.le_trans (price (by omega) hr hp (by omega : 7*b≤3*(t+c)))
      (Nat.mul_le_mul_right t (Nat.mul_le_mul_left 3 hu))
  · have h₇ := Nat.mul_le_mul_right a h₃
    have h₈ := hg (by omega)
    have h₉ := Nat.mul_le_mul_right a h₅
    apply exact_width hs hB h₆
    apply shift hy
    exact Nat.le_trans (price (by omega) hr hp (by omega : 183*b≤78*(t+c)))
      (Nat.mul_le_mul_right t (Nat.mul_le_mul_left 78 hu))

theorem Tree.paid (T : Tree) (h : T.widths s = true) (hh : T.has .wide p) :
    p.fits s = true := by
  induction T with
  | leaf k B =>
    rw [has] at hh
    rcases hh with ⟨rfl,rfl⟩
    exact h
  | axis m l r il ir | aspect m l r il ir | ratio m l r il ir =>
    rw [widths,Bool.and_eq_true] at h
    rw [has] at hh
    exact Or.elim hh (il h.1) (ir h.2)

theorem width_checked : ∀ i : Nat, 1≤i → i≤31 → (layers i).widths i = true
  | 0,h,_ => by omega
  | 1,_,_ => by decide +kernel
  | 2,_,_ => by decide +kernel
  | 3,_,_ => by decide +kernel
  | 4,_,_ => by decide +kernel
  | 5,_,_ => by decide +kernel
  | 6,_,_ => by decide +kernel
  | 7,_,_ => by decide +kernel
  | 8,_,_ => by decide +kernel
  | 9,_,_ => by decide +kernel
  | 10,_,_ => by decide +kernel
  | 11,_,_ => by decide +kernel
  | 12,_,_ => by decide +kernel
  | 13,_,_ => by decide +kernel
  | 14,_,_ => by decide +kernel
  | 15,_,_ => by decide +kernel
  | 16,_,_ => by decide +kernel
  | 17,_,_ => by decide +kernel
  | 18,_,_ => by decide +kernel
  | 19,_,_ => by decide +kernel
  | 20,_,_ => by decide +kernel
  | 21,_,_ => by decide +kernel
  | 22,_,_ => by decide +kernel
  | 23,_,_ => by decide +kernel
  | 24,_,_ => by decide +kernel
  | 25,_,_ => by decide +kernel
  | 26,_,_ => by decide +kernel
  | 27,_,_ => by decide +kernel
  | 28,_,_ => by decide +kernel
  | 29,_,_ => by decide +kernel
  | 30,_,_ => by decide +kernel
  | 31,_,_ => by decide +kernel
  | _+32,_,h => by omega

/-- The geometric route labelled wide only requires the manuscript's
single width implication.  No extra interval estimate is left. -/
theorem wide_of_leaf (hs : 1≤s) (hu : s≤31)
    (hw : (layers s).has .wide p) (h : p.contains a b t E)
    (ha : 48≤a) (ht : t+2=a+b) (hr : E+R=a*b) (hp : E*c≤R*t)
    (hg : 4*a≤b → b<3*(c-t)) (hy : E=s*t+Y) (hl : Y+s*(s+1)≤t) :
    width s t Y :=
  Box.actual (Tree.paid _ (width_checked s hs hu) hw) h ha ht hr hp hg hy hl

#print axioms exact_width
#print axioms Box.actual
#print axioms width_checked
#print axioms wide_of_leaf
end RectangularH3.FortyEight.Route65
