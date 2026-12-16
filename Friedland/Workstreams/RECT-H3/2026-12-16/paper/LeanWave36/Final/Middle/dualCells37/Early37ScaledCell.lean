import Early37RibbonCell
import WideScaledRibbon36

/-! Scaled charts can be used together at different slopes. They
are extended to b itself, not to the maximal pure-tail capacity
of the individual slope. This distinction allows genuine mixing. -/
namespace RectangularH3.Middle37.Cells
open Split26 Wide29 Middle34
variable {a b c R W q p t u v n m Q P U V : ℕ}

theorem scaled_fit (G : Scaled a q p t W) (hq : 0<q)
    (ha : q≤a ∨ p-q+2≤a) (hp : q≤p) (hD : q≤q*a-p)
    (hw : W≤b) (hc : (q*a-p)*b≤p*(a-2)+q*R) : Fits a b R (q*t) (p*t) := by
  intro _
  obtain ⟨y,he,g⟩ := G
  have hl := (Nat.mul_le_mul_left (q*a-p) hw).trans hc
  rw [he] at hl
  have hy : p*t+y≤R := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hl) hq
  let D := q*a-p
  have h₁ : D*(b-W)≤q*(R-(p*t+y)) := by
    unfold D;rw [Nat.mul_sub,Nat.mul_sub];omega
  have h₂ : D+p=a*q := by rw [Nat.mul_comm a q];unfold D;omega
  have h : NatRealized a q (b-W) 0 0 (R-(p*t+y)) p := by
    rcases ha with ha|ha
    · exact Poles.arm_band hq ha hD h₂ hp h₁
    have k := Poles.excess_band hq ha (by rwa [Nat.add_sub_of_le hp]) h₁
    rwa [Nat.add_sub_of_le hp] at k
  have J := realized_nat_split a (q*t) W (b-W) (p*t) 0 0 0 y (R-(p*t+y)) 0 g
    (by rw [Nat.zero_add];exact pure_cross h t)
  rw [Nat.add_sub_of_le hw,show y+(R-(p*t+y))=R-p*t by omega] at J
  exact J

structure Plan where
  W : ℕ
  q : ℕ
  p : ℕ
  t : ℕ
  e : ℕ
  g : ℕ
  m : ℕ
  n : ℕ
  u : ℕ
  v : ℕ
  k : ℕ

def Valid (a b R Q P : ℕ) (z : Plan) : Prop :=
  let ⟨W,q,p,t,e,g,m,n,u,v,k⟩ := z
  0<q ∧ 0<t ∧ 1≤e ∧ 1≤g ∧ 1≤n ∧ a=e*g+2+q*k ∧
  Q=q*t ∧ P=p*t ∧ P=Q+m*g ∧ m*n≤Q ∧ (v=0 ∨ m*(n+1)≤Q) ∧
  Q+e*g≤(e*g+1)*(e*n)+m*n ∧ u*(Q-m*n)+v*(Q-m*(n+1))=P ∧
  W=u*(e*n)+v*(e*(n+1)) ∧
  (k=0 ∨ (q≤W ∧ p≤q*(e*g+2) ∧ q+p≤W*q)) ∧
  (q≤a ∨ p-q+2≤a) ∧ q≤p ∧ q≤q*a-p ∧ W≤b ∧
  (q*a-p)*b≤p*(a-2)+q*R

instance (a b R Q P : ℕ) (z : Plan) : Decidable (Valid a b R Q P z) := by
  cases z
  unfold Valid
  infer_instance

theorem Valid.fit {z : Plan} (hz : Valid a b R Q P z) : Fits a b R Q P := by
  obtain ⟨W,q,p,t,e,g,m,n,u,v,k⟩ := z
  obtain ⟨hq,ht,he,hg,hn,ha,hQ,hP,hp,hr,hr',hc,hm,hw,hk,ha',hp',hD,hb,hc'⟩ := hz
  subst Q P
  have G := tiled_scale (a:=e*g+2) ht he hg hn rfl hp hr hr' hc hm hw
  have H : Scaled a q p t W := by
    rw [ha]
    rcases hk with hk|⟨hW,hL,hd⟩
    · rw [hk,Nat.mul_zero,Nat.add_zero];exact G
    exact G.lift (by omega) hq hW hp' hL hd k
  exact scaled_fit H hq ha' hp' hD hb hc'

inductive Route where
  | simple
  | direct (z : Plan)
  | flipped (z : Plan)

def Permitted (a b R Q P : ℕ) : Route → Prop
  | .simple => Accept a b R Q P
  | .direct z => Valid a b R Q P z
  | .flipped z => Valid b a R Q P z

instance (a b R Q P : ℕ) (z : Route) : Decidable (Permitted a b R Q P z) := by
  cases z <;> unfold Permitted <;> infer_instance

theorem Permitted.fit {z : Route} (h : Permitted a b R Q P z) : Fits a b R Q P := by
  cases z with
  | simple => exact Accept.fits h
  | direct z => exact Valid.fit h
  | flipped z => exact transpose (Valid.fit h)

theorem assembly_scaled {z z' : Route} (f : Permitted a b R Q P z)
    (g : Permitted a b R U V z') (hw : Q*n+U*m=c) (hr : P*n+V*m≤R) :
    GridSpan a b c R := by
  rw [←hw]
  exact ((f.fit.copies n).add (g.fit.copies m)).grid hr

#print axioms scaled_fit
#print axioms Valid.fit
#print axioms Permitted.fit
#print axioms assembly_scaled
end RectangularH3.Middle37.Cells
