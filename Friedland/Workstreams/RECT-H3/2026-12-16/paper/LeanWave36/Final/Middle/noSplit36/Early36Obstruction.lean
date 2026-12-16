import Early33Trim18

/-! What the remaining short and early keys cannot be solved by.
A relaxed separate-arm chart must pay its tangent dimension and,
if its width is one, even the relaxed matrix price below. No claim
is made about interacting charts or the truth of H3 here. -/
namespace RectangularH3.Middle36.Obstruction
open Middle29.Early
variable {a b c R t r : ℕ}

def Part (a b R t r : ℕ) : Prop :=
  (a*b-R)*t ≤ r*(a+b-2) ∧ (t=1 → (a-r)*(b-r)≤R)

def Split (a b c R : ℕ) : Prop :=
  ∃ t r, 0<t ∧ t<c ∧ r≤R ∧ Part a b R t r ∧ Part a b R (c-t) (R-r)

def limit (a b c R t : ℕ) :=
  R-((a*b-R)*(c-t)+(a+b-2)-1)/(a+b-2)

def reject (a b c R t : ℕ) :=
  let u := limit a b c R t
  decide (u*(a+b-2)<(a*b-R)*t ∨ (t=1 ∧ R<(a-u)*(b-u)))

def blocked (a b c R : ℕ) :=
  (List.range (c/2)).all (fun i => reject a b c R (i+1))

theorem half (hl : 0<a+b-2) (h : blocked a b c R=true)
    (ht : 0<t) (hu : t≤c/2) (hr : r≤R)
    (left : Part a b R t r) (right : Part a b R (c-t) (R-r)) : False := by
  have p := List.all_eq_true.mp h (t-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ht] at p
  simp only [reject,decide_eq_true_eq] at p
  have hf : ((a*b-R)*(c-t)+(a+b-2)-1)/(a+b-2)<(R-r)+1 := by
    apply (Nat.div_lt_iff_lt_mul hl).mpr
    rw [Nat.succ_mul]
    have := right.1
    omega
  have he : r≤limit a b c R t := by unfold limit;omega
  rcases p with p | ⟨h₁,h₂⟩
  · exact (not_lt_of_ge (left.1.trans (Nat.mul_le_mul_right _ he))) p
  exact (not_lt_of_ge ((Nat.mul_le_mul (Nat.sub_le_sub_left he a)
    (Nat.sub_le_sub_left he b)).trans (left.2 h₁))) h₂

theorem no_split (hl : 0<a+b-2) (h : blocked a b c R=true) : ¬Split a b c R := by
  rintro ⟨t,r,ht,hu,hr,l,g⟩
  by_cases hs : t≤c/2
  · exact half hl h ht hs hr l g
  apply half hl h (by omega : 0<c-t) (by omega) (Nat.sub_le _ r) g
  rwa [Nat.sub_sub_self hu.le,Nat.sub_sub_self hr]

def Stop (a b c R : ℕ) : Prop :=
  R*(a+b-2)<(a*b-R)*(c+1)

instance (a b c R : ℕ) : Decidable (Stop a b c R) := by unfold Stop;infer_instance

theorem no_raise (hl : 2≤a+b) (h : Stop a b c R) (ht : c<t) :
    R*(a+b+t-2)<a*b*t := by
  have g := lt_of_lt_of_le h (Nat.mul_le_mul_left (a*b-R) ht)
  rw [Nat.sub_mul] at g
  rw [show a+b+t-2=a+b-2+t by omega,Nat.mul_add]
  omega

def items := after18 ++ [(10,133,136),(10,154,155),(12,120,124),(12,139,141)]

def Good (a b c : ℕ) : Prop :=
  let r := expected a b c
  let s := r*(a+b+c-2)-a*b*c
  4≤a ∧ a≤b ∧ b<c ∧ c<Upper a b ∧ Nat.gcd r (a*b*c)=1 ∧ 1≤s ∧ s≤8 ∧
  Stop a b c r ∧ Stop a c b r ∧ Stop b c a r ∧
  blocked a b c r=true ∧ blocked a c b r=true ∧ blocked b c a r=true

instance (a b c : ℕ) : Decidable (Good a b c) := by unfold Good;infer_instance

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem checked : items.all (fun x => decide (Good x.1 x.2.1 x.2.2))=true := by
  decide +kernel

theorem sixty : items.length=60 := by decide +kernel

theorem obstruction (hx : (a,b,c)∈items) :
    let r := expected a b c
    let s := r*(a+b+c-2)-a*b*c
    Strict a b c ∧ Nat.gcd r (a*b*c)=1 ∧ 1≤s ∧ s≤8 ∧
    (∀ t>c, r*(a+b+t-2)<a*b*t) ∧ (∀ t>b, r*(a+c+t-2)<a*c*t) ∧
    (∀ t>a, r*(b+c+t-2)<b*c*t) ∧
    ¬Split a b c r ∧ ¬Split a c b r ∧ ¬Split b c a r := by
  have hg : Good a b c := of_decide_eq_true (List.all_eq_true.mp checked _ hx)
  obtain ⟨ha,hb,hc,hu,hg,hs,hs',h₁,h₂,h₃,e₁,e₂,e₃⟩ := hg
  exact ⟨⟨ha,hb,hc,hu⟩,hg,hs,hs',fun _ => no_raise (by omega) h₁,
    fun _ => no_raise (by omega) h₂,fun _ => no_raise (by omega) h₃,
    no_split (by omega) e₁,no_split (by omega) e₂,no_split (by omega) e₃⟩

#print axioms no_split
#print axioms no_raise
#print axioms checked
#print axioms sixty
#print axioms obstruction
end RectangularH3.Middle36.Obstruction
