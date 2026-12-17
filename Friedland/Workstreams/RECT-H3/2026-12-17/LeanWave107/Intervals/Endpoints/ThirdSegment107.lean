import StrideRank107

/-! The shifted third-gap conditions are affine once parity, rank offset,
the reserve, the two class sizes, and the quota bounds have been fixed.
The endpoint lifting below is uniform in all these parameters. -/
namespace RectangularH3.EarlyTransport46.ThirdSegment107

def Line (f : ℕ → ℤ) : Prop := ∃ s t : ℤ, ∀ m : ℕ, f m = s*m+t
def Segment (f : ℕ → Prop) : Prop :=
  ∀ {l u m : ℕ}, l≤m → m≤u → f l → f u → f m

private theorem varLine : Line (fun m : ℕ => (m : ℤ)) :=
  ⟨1,0,fun _ => by simp⟩

private theorem constLine (x : ℤ) : Line (fun _ : ℕ => x) :=
  ⟨0,x,fun _ => by simp⟩

private theorem addLine {f g : ℕ → ℤ} (hf : Line f) (hg : Line g) :
    Line (fun m => f m + g m) := by
  obtain ⟨s,t,hf⟩ := hf
  obtain ⟨s',t',hg⟩ := hg
  exact ⟨s+s',t+t',fun m => by dsimp only; rw [hf m,hg m]; ring⟩

private theorem subLine {f g : ℕ → ℤ} (hf : Line f) (hg : Line g) :
    Line (fun m => f m - g m) := by
  obtain ⟨s,t,hf⟩ := hf
  obtain ⟨s',t',hg⟩ := hg
  exact ⟨s-s',t-t',fun m => by dsimp only; rw [hf m,hg m]; ring⟩

private theorem leftLine (k : ℤ) {f : ℕ → ℤ} (hf : Line f) :
    Line (fun m => k*f m) := by
  obtain ⟨s,t,hf⟩ := hf
  exact ⟨k*s,k*t,fun m => by dsimp only; rw [hf m]; ring⟩

private theorem rightLine (k : ℤ) {f : ℕ → ℤ} (hf : Line f) :
    Line (fun m => f m*k) := by
  obtain ⟨s,t,hf⟩ := hf
  exact ⟨s*k,t*k,fun m => by dsimp only; rw [hf m]; ring⟩

private theorem bothSegment {f g : ℕ → Prop} (hf : Segment f) (hg : Segment g) :
    Segment (fun m => f m ∧ g m) :=
  fun hl hu h₁ h₂ => ⟨hf hl hu h₁.1 h₂.1,hg hl hu h₁.2 h₂.2⟩

private theorem leSegment {f g : ℕ → ℤ} (hf : Line f) (hg : Line g) :
    Segment (fun m => f m ≤ g m) := by
  obtain ⟨s,t,h⟩ := subLine hg hf
  change ∀ x : ℕ, g x - f x = s*x+t at h
  intro l u m hl hu h₁ h₂
  have hm := h m
  rcases le_total 0 s with hp|hn
  · have hle := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hl) hp
    have hh := h l
    omega
  · have hle := mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr hu) hn
    have hh := h u
    omega

private theorem ltSegment {f g : ℕ → ℤ} (hf : Line f) (hg : Line g) :
    Segment (fun m => f m < g m) := by
  intro l u m hl hu h₁ h₂
  exact Int.add_one_le_iff.mp (leSegment (addLine hf (constLine 1)) hg hl hu
    (Int.add_one_le_iff.mpr h₁) (Int.add_one_le_iff.mpr h₂))

structure Row where
  a : ℕ
  p : ℕ
  h : ℕ
  l : ℕ
  u : ℕ
  k : ℕ
  zlo : ℕ
  zhi : ℕ
  U₁ : ℕ
  U₂ : ℕ
  n₁ : ℕ
  n₂ : ℕ
  o₁ : ℕ
  o₂ : ℕ

open Row

def Static (d : Row) : Prop :=
  8≤d.a ∧ d.p≤1 ∧ 2≤d.l ∧ d.h<d.a ∧
  d.n₁+d.n₂=d.a ∧ d.a+d.n₂=d.a*d.p+2*d.h ∧ 4≤d.n₁ ∧ 4≤d.n₂ ∧
  d.o₁+d.o₂=d.h ∧ (d.p=1 → d.o₁=0) ∧ (d.p=0 → d.o₂=d.n₂) ∧ d.k≤10 ∧
  ((d.a-1)/d.n₁+2)*3 ≤ d.l ∧ ((d.a-1)/d.n₂+2)*5+d.p ≤ d.l+1

def At (d : Row) (x : ℕ) : Prop :=
  let a : ℤ := d.a
  let m : ℤ := x
  let b := 2*m-d.p
  let r := a*m+d.h
  let σ := strideSlack107 d.a d.p d.h x
  let k : ℤ := d.k
  let N₁ := (d.n₁:ℤ)*m+d.o₁
  let N₂ := (d.n₂:ℤ)*m+d.o₂
  let V := N₂-k*a
  let T := N₁+2*V
  0≤σ ∧ σ<4*m+2*a-2*d.p-1 ∧ 0≤V ∧ 0<T ∧
  r ≤ (b-m-1)*(a-1)+b+2 ∧
  (d.zlo:ℤ)+2*k*a+a+a*r ≤ a*((b-m-1)*(a-1)+b+2)+σ+1 ∧
  a*((b-m)*a+b+1)+σ+a ≤ (d.zhi:ℤ)+2*k*a+a*r+1 ∧
  2*((d.zhi:ℤ)+2*k*a)+5*(a-1)*a ≤ (b-m-1)*(a-1)*a ∧
  7*(a*T) ≤ N₁*d.zlo ∧ 10*(a*T) ≤ V*d.zlo+k*(a*T) ∧
  N₁*d.zhi+a*T ≤ (d.U₁:ℤ)*(a*T) ∧ V*d.zhi+k*(a*T) ≤ (d.U₂:ℤ)*(a*T) ∧
  (a+d.n₁-1)*3+((b-m+1)+2*d.U₁) ≤ N₁ ∧ (a+d.n₁-1)*3+(2*(b-m+1)+d.U₁) ≤ N₁ ∧
  (a+d.n₂-1)*5+((m+1)+2*d.U₂) ≤ N₂ ∧ (a+d.n₂-1)*5+(2*(m+1)+d.U₂) ≤ N₂

instance (d : Row) : Decidable (Static d) := by unfold Static; infer_instance
instance (d : Row) (m : ℕ) : Decidable (At d m) := by unfold At; dsimp only; infer_instance

def Valid (d : Row) : Prop := Static d ∧ At d d.l ∧ At d d.u
instance (d : Row) : Decidable (Valid d) := by unfold Valid; infer_instance

set_option maxHeartbeats 1200000 in
theorem segment (d : Row) : Segment (At d) := by
  have hs : Line (strideSlack107 d.a d.p d.h) :=
    ⟨4*(d.h:ℤ)+(d.a:ℤ)*(2*(d.p:ℤ)-3),
      (d.h:ℤ)*(2*(d.a:ℤ)-2*(d.p:ℤ)-1)+(d.a:ℤ)*d.p*((d.a:ℤ)+1-d.p),
      fun m => by unfold strideSlack107; ring⟩
  change Segment (fun x => At d x)
  unfold At
  dsimp only
  repeat' first
    | apply bothSegment
    | apply leSegment
    | apply ltSegment
    | exact varLine
    | exact hs
    | apply constLine
    | apply subLine
    | apply addLine
    | apply leftLine
    | apply rightLine

#print axioms segment
end RectangularH3.EarlyTransport46.ThirdSegment107
