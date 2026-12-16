import ShearGap34

/-! Quota obstruction for arbitrary finite mixtures, with a variable
Farey separator. No assertion is made about coupled constructions with
shared deficits, or about tangent span outside this routing principle. -/
namespace RectangularH3.PencilBudget31

/-- d is plane width, p is its integer owner count. -/
def Quotas (N L c r : Nat) (P : List (Nat × Nat)) : Prop :=
  (P.map Prod.fst).sum=c ∧ (P.map Prod.snd).sum≤r ∧
    ∀ x ∈ P, x.1*N≤x.1*r+x.2*L

theorem slope_round {N L d p r k v : Nat}
    (pay : d*N≤d*r+p*L)
    (small : d*(k*L+v*r-v*N)<L) : d*k≤v*p := by
  by_cases h : d*k≤v*p
  · exact h
  have low := Nat.mul_le_mul_right L (show v*p+1≤d*k by omega)
  rw [Nat.add_mul,Nat.one_mul] at low
  have high := Nat.mul_le_mul_left v pay
  rw [Nat.mul_add] at high
  have G := Nat.mul_le_mul_left d
    (show k*L+v*r≤v*N+(k*L+v*r-v*N) by omega)
  rw [Nat.mul_add d (k*L) (v*r),Nat.mul_add d (v*N)] at G
  have A : v*(d*N)=d*(v*N) := by ac_rfl
  have B : v*(d*r)=d*(v*r) := by ac_rfl
  have C : v*(p*L)=v*p*L := by ac_rfl
  have D : d*(k*L)=d*k*L := by ac_rfl
  omega

private theorem sum_slope {k v : Nat} (P : List (Nat × Nat))
    (H : ∀ x ∈ P, x.1*k≤v*x.2) :
    (P.map Prod.fst).sum*k ≤ v*(P.map Prod.snd).sum := by
  induction P with
  | nil => simp
  | cons x P ih =>
    have hx := H x (by simp)
    have hp := ih (fun y hy => H y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_add]
    exact Nat.add_le_add hx hp

/-- For every rational separator k/v above the available owner density,
at least one width must clear the indicated integer threshold. -/
theorem quota_width {N L c r k v : Nat} {P : List (Nat × Nat)}
    (H : Quotas N L c r P) (sep : v*r<c*k) :
    ∃ x ∈ P, L≤x.1*(k*L+v*r-v*N) := by
  apply Classical.byContradiction
  intro bad
  have h := sum_slope (k:=k) (v:=v) P (fun x hx =>
    slope_round (H.2.2 x hx) (Nat.lt_of_not_ge (fun e => bad ⟨x,hx,e⟩)))
  rw [H.1] at h
  exact (Nat.not_le_of_gt sep) (Nat.le_trans h (Nat.mul_le_mul_left v H.2.1))

theorem unbounded_width {a b r : Nat} {P : List (Nat × Nat)}
    (ha : 4≤a) (hw : (a-1)*(a-2)≤b)
    (hr : r*((a+b-2)+2*b) < a*b*(2*b)+((a+b-2)+2*b))
    (H : Quotas (a*b) (a+b-2) (2*b) r P) :
    ∃ x ∈ P, b<x.1*(a*(a-2)) := by
  have he := (quota_gap ha hw hr).2.2.2.1
  obtain ⟨x,hx,h⟩ := quota_width (k:=a) (v:=3) H
    (by rw [show 2*b*a=2*(a*b) by ac_rfl];exact he)
  have hL : a*(a+b-2)=a*(a-2)+a*b := by rw [show a+b-2=(a-2)+b by omega,Nat.mul_add]
  have hb := Nat.mul_le_mul_left x.1
    (show a*(a+b-2)+3*r-3*(a*b)≤a*(a-2) by omega)
  exact ⟨x,hx,by omega⟩

/-- Uniformly bounded local widths are impossible for this unbounded family. -/
theorem no_bounded_mixture {a b r w : Nat}
    (ha : 4≤a) (hw : 1≤w) (hb : w*(a*(a-2))≤b)
    (hr : r*((a+b-2)+2*b) < a*b*(2*b)+((a+b-2)+2*b))
    (P : List (Nat × Nat)) (hP : ∀ x ∈ P, x.1≤w) :
    ¬Quotas (a*b) (a+b-2) (2*b) r P := by
  intro H
  have x := Nat.mul_le_mul_right (a-2) (show a-1≤a by omega)
  have y := Nat.mul_le_mul_right (a*(a-2)) hw
  rw [Nat.one_mul] at y
  obtain ⟨k,hk,high⟩ := unbounded_width ha (Nat.le_trans x (Nat.le_trans y hb)) hr H
  exact (Nat.not_le_of_gt high) (Nat.le_trans (Nat.mul_le_mul_right _ (hP k hk)) hb)

#print axioms slope_round
#print axioms quota_width
#print axioms unbounded_width
#print axioms no_bounded_mixture
end RectangularH3.PencilBudget31
