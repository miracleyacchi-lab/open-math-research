import ResearchVerification.Friedland.SquareH2.SatelliteJetProfiles
import ResearchVerification.Friedland.SquareH2.SatelliteSectorBudget

/-! Exact square specialization of the uniform satellite architecture.
There are no residual unmarked long columns in the square case.
This module supplies the unbounded arithmetic decomposition and
literal block indices, not a numerical rank assertion. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSquareLayout

open SatelliteJetLibrary
open scoped Nat BigOperators

structure Layout where
  anchor : Fin 4
  ordinary : ℕ
  full : ℕ
  residual : Fin 3
  six_only : anchor.val=3 → ordinary=0

def h (L : Layout) : ℕ := anchorWidth L.anchor
def t (L : Layout) : ℕ := anchorMarks L.anchor
def satellites (L : Layout) : ℕ := 3*L.full+L.residual.val
def width (L : Layout) : ℕ := h L+3*L.ordinary+2*satellites L
def marks (L : Layout) : ℕ := t L+3*L.ordinary+3*satellites L

theorem anchor_shape (L : Layout) :
    (h L=3 ∧ t L=3) ∨ (h L=4 ∧ t L=4) ∨
    (h L=5 ∧ t L=5) ∨ (h L=6 ∧ t L=8) := by
  rcases L with ⟨a,k,l,j,hk⟩
  fin_cases a <;> decide

theorem compatibility (L : Layout) :
    (L.ordinary:ℤ)*((t L:ℤ)-(h L:ℤ))=0 := by
  rcases L with ⟨a,k,l,j,hk⟩
  fin_cases a <;> simp_all [h,t,anchorWidth,anchorMarks]

/-- Every original square overmark format has precisely the paper's
anchor decomposition, including the six-width/eight-mark boundary. -/
theorem exists_layout (m d : ℕ) (hm : 5≤m) (hd : 2*(m+d)≤3*m-2) :
    ∃ L : Layout,width L=m ∧ marks L=m+d := by
  have h2 : 2*d+2≤m := by omega
  let v := m-2*d
  have hv : 2≤v := by dsimp [v]; omega
  have hsum : v+2*d=m := by dsimp [v]; omega
  by_cases hsmall : v=2
  · have hd2 : 2≤d := by omega
    let l := (d-2)/3
    let j : Fin 3 := ⟨(d-2)%3,by omega⟩
    let L : Layout := ⟨3,0,l,j,fun _ => rfl⟩
    have hU : 3*l+j.val=d-2 := by
      dsimp [l,j]
      omega
    refine ⟨L,?_,?_⟩
    · change 6+3*0+2*(3*l+j.val)=m
      omega
    · change 8+3*0+3*(3*l+j.val)=m+d
      omega
  · have hv3 : 3≤v := by omega
    let a : Fin 4 := ⟨(v-3)%3,by omega⟩
    let k := (v-3)/3
    let l := d/3
    let j : Fin 3 := ⟨d%3,by omega⟩
    have ha : a.val≠3 := by dsimp [a]; omega
    let L : Layout := ⟨a,k,l,j,fun H => (ha H).elim⟩
    have hV : 3+a.val+3*k=v := by
      dsimp [a,k]
      omega
    have hU : 3*l+j.val=d := by
      dsimp [l,j]
      omega
    refine ⟨L,?_,?_⟩
    · change 3+a.val+3*k+2*(3*l+j.val)=m
      omega
    · change (if a.val=3 then 8 else 3+a.val)+3*k+3*(3*l+j.val)=m+d
      rw [if_neg ha]
      omega

/-- Macro blocks: zero is the anchor, ordinary triples follow,
then full three-satellite groups, then one possibly empty residual
group. The residual is always the last block. -/
def blocks (L : Layout) : ℕ := L.ordinary+L.full+2
abbrev Block (L : Layout) := Fin (blocks L)
def anchorBlock (L : Layout) : Block L := ⟨0,by unfold blocks; omega⟩
def residualBlock (L : Layout) : Block L :=
  ⟨L.ordinary+L.full+1,by unfold blocks; omega⟩
def ordinaryBlock (L : Layout) (i : Fin L.ordinary) : Block L :=
  ⟨i.val+1,by unfold blocks; have H := i.isLt; omega⟩
def fullBlock (L : Layout) (i : Fin L.full) : Block L :=
  ⟨L.ordinary+1+i.val,by unfold blocks; have H := i.isLt; omega⟩

def isOrdinary (L : Layout) (b : Block L) : Prop :=
  0<b.val ∧ b.val≤L.ordinary
instance (L : Layout) (b : Block L) : Decidable (isOrdinary L b) := by
  unfold isOrdinary
  infer_instance

def isSatellite (L : Layout) (b : Block L) : Prop :=
  L.ordinary<b.val
instance (L : Layout) (b : Block L) : Decidable (isSatellite L b) := by
  unfold isSatellite
  infer_instance

def bw (L : Layout) (b : Block L) : ℕ :=
  if b.val=0 then h L
  else if isOrdinary L b then 3
  else if b=residualBlock L then 2*L.residual.val else 6

def bm (L : Layout) (b : Block L) : ℕ :=
  if b.val=0 then t L
  else if isOrdinary L b then 3
  else if b=residualBlock L then 3*L.residual.val else 9

/-- Coordinate partition in the original order, without any dummy
coordinates for an empty residual satellite group. -/
def blockOfCoord (L : Layout) (i : Fin (width L)) : Block L :=
  if i.val<h L then anchorBlock L
  else if i.val<h L+3*L.ordinary then
    ⟨1+(i.val-h L)/3,by
      have H : i.val-h L<3*L.ordinary := by omega
      unfold blocks
      omega⟩
  else if i.val<h L+3*L.ordinary+6*L.full then
    ⟨L.ordinary+1+(i.val-h L-3*L.ordinary)/6,by
      have H : i.val-h L-3*L.ordinary<6*L.full := by omega
      unfold blocks
      omega⟩
  else residualBlock L

def blockOfMark (L : Layout) (i : Fin (marks L)) : Block L :=
  if i.val<t L then anchorBlock L
  else if i.val<t L+3*L.ordinary then
    ⟨1+(i.val-t L)/3,by
      have H : i.val-t L<3*L.ordinary := by omega
      unfold blocks
      omega⟩
  else if i.val<t L+3*L.ordinary+9*L.full then
    ⟨L.ordinary+1+(i.val-t L-3*L.ordinary)/9,by
      have H : i.val-t L-3*L.ordinary<9*L.full := by omega
      unfold blocks
      omega⟩
  else residualBlock L

/-- Actual first coordinate of a macro block, in the same partition
as blockOfCoord and blockOfMark. -/
def coordStart (L : Layout) (b : Block L) : ℕ :=
  if b.val=0 then 0
  else if isOrdinary L b then h L+3*(b.val-1)
  else h L+3*L.ordinary+6*(b.val-L.ordinary-1)

def markStart (L : Layout) (b : Block L) : ℕ :=
  if b.val=0 then 0
  else if isOrdinary L b then t L+3*(b.val-1)
  else t L+3*L.ordinary+9*(b.val-L.ordinary-1)

theorem block_cases (L : Layout) (b : Block L) :
    b=anchorBlock L ∨ isOrdinary L b ∨
      (L.ordinary<b.val ∧ b.val<L.ordinary+L.full+1) ∨ b=residualBlock L := by
  have H := b.isLt
  change b.val<L.ordinary+L.full+2 at H
  by_cases h0 : b.val=0
  · exact Or.inl (Fin.ext h0)
  · right
    by_cases h1 : b.val≤L.ordinary
    · exact Or.inl ⟨by omega,h1⟩
    · right
      by_cases h2 : b.val<L.ordinary+L.full+1
      · exact Or.inl ⟨by omega,h2⟩
      · exact Or.inr (Fin.ext (by dsimp [residualBlock]; omega))

theorem start_bound (L : Layout) (b : Block L) :
    coordStart L b+bw L b≤width L ∧ markStart L b+bm L b≤marks L := by
  have H := b.isLt
  change b.val<L.ordinary+L.full+2 at H
  rcases block_cases L b with rfl|ho|hf|rfl
  · simp [coordStart,markStart,bw,bm,anchorBlock,width,marks]
  · have hn : b.val≠0 := by exact Nat.ne_of_gt ho.1
    simp only [coordStart,markStart,bw,bm,if_neg hn,if_pos ho,width,marks,satellites]
    have h := ho.2
    omega
  · have hn : b.val≠0 := by omega
    have ho : ¬isOrdinary L b := by
      intro h
      have H := h.2
      omega
    have hr : b≠residualBlock L := by
      intro h
      have H' : b.val=L.ordinary+L.full+1 := congrArg Fin.val h
      omega
    simp only [coordStart,markStart,bw,bm,if_neg hn,if_neg ho,if_neg hr,width,marks,satellites]
    omega
  · have hn : (residualBlock L).val≠0 := by simp [residualBlock]
    have ho : ¬isOrdinary L (residualBlock L) := by simp [isOrdinary,residualBlock]; omega
    simp only [coordStart,markStart,bw,bm,if_neg hn,if_neg ho,if_pos rfl,
      residualBlock,width,marks,satellites]
    omega

/-- Local coordinate and mark embeddings of every actual block. -/
def coordEmbed (L : Layout) (b : Block L) : Fin (bw L b) ↪ Fin (width L) where
  toFun i := ⟨coordStart L b+i.val,by
    have H := (start_bound L b).1
    have hi := i.isLt
    omega⟩
  inj' := by intro i j H; apply Fin.ext; have h := congrArg Fin.val H; simpa using h

def markEmbed (L : Layout) (b : Block L) : Fin (bm L b) ↪ Fin (marks L) where
  toFun i := ⟨markStart L b+i.val,by
    have H := (start_bound L b).2
    have hi := i.isLt
    omega⟩
  inj' := by intro i j H; apply Fin.ext; have h := congrArg Fin.val H; simpa using h

theorem coord_owner (L : Layout) (b : Block L) (i : Fin (bw L b)) :
    blockOfCoord L (coordEmbed L b i)=b := by
  have hi := i.isLt
  rcases block_cases L b with rfl|ho|hf|rfl
  · have H : i.val<h L := by simpa [bw,anchorBlock] using hi
    simp [blockOfCoord,coordEmbed,coordStart,anchorBlock,H]
  · have hn : b.val≠0 := Nat.ne_of_gt ho.1
    have H : i.val<3 := by simpa [bw,hn,ho] using hi
    have h0 : ¬h L+3*(b.val-1)+i.val<h L := by omega
    have h1 : h L+3*(b.val-1)+i.val<h L+3*L.ordinary := by
      have h := ho.2
      omega
    apply Fin.ext
    simp only [blockOfCoord,coordEmbed,coordStart,if_neg hn,if_pos ho,if_neg h0,if_pos h1]
    omega
  · have hn : b.val≠0 := by omega
    have ho : ¬isOrdinary L b := by
      intro h
      have H := h.2
      omega
    have hr : b≠residualBlock L := by
      intro h
      have H : b.val=L.ordinary+L.full+1 := congrArg Fin.val h
      omega
    have H : i.val<6 := by simpa [bw,hn,ho,hr] using hi
    have h0 : ¬h L+3*L.ordinary+6*(b.val-L.ordinary-1)+i.val<h L := by omega
    have h1 : ¬h L+3*L.ordinary+6*(b.val-L.ordinary-1)+i.val<h L+3*L.ordinary := by omega
    have h2 : h L+3*L.ordinary+6*(b.val-L.ordinary-1)+i.val<h L+3*L.ordinary+6*L.full := by omega
    apply Fin.ext
    simp only [blockOfCoord,coordEmbed,coordStart,if_neg hn,if_neg ho,
      if_neg h0,if_neg h1,if_pos h2]
    omega
  · have hn : (residualBlock L).val≠0 := by simp [residualBlock]
    have ho : ¬isOrdinary L (residualBlock L) := by simp [isOrdinary,residualBlock]; omega
    have h0 : ¬h L+3*L.ordinary+6*((residualBlock L).val-L.ordinary-1)+i.val<h L := by omega
    have h1 : ¬h L+3*L.ordinary+6*((residualBlock L).val-L.ordinary-1)+i.val<h L+3*L.ordinary := by omega
    have h2 : ¬h L+3*L.ordinary+6*((residualBlock L).val-L.ordinary-1)+i.val<h L+3*L.ordinary+6*L.full := by
      simp [residualBlock]
      omega
    simp [blockOfCoord,coordEmbed,coordStart,hn,ho,h0,h1,h2]

theorem mark_owner (L : Layout) (b : Block L) (i : Fin (bm L b)) :
    blockOfMark L (markEmbed L b i)=b := by
  have hi := i.isLt
  rcases block_cases L b with rfl|ho|hf|rfl
  · have H : i.val<t L := by simpa [bm,anchorBlock] using hi
    simp [blockOfMark,markEmbed,markStart,anchorBlock,H]
  · have hn : b.val≠0 := Nat.ne_of_gt ho.1
    have H : i.val<3 := by simpa [bm,hn,ho] using hi
    have h0 : ¬t L+3*(b.val-1)+i.val<t L := by omega
    have h1 : t L+3*(b.val-1)+i.val<t L+3*L.ordinary := by
      have h := ho.2
      omega
    apply Fin.ext
    simp only [blockOfMark,markEmbed,markStart,if_neg hn,if_pos ho,if_neg h0,if_pos h1]
    omega
  · have hn : b.val≠0 := by omega
    have ho : ¬isOrdinary L b := by
      intro h
      have H := h.2
      omega
    have hr : b≠residualBlock L := by
      intro h
      have H : b.val=L.ordinary+L.full+1 := congrArg Fin.val h
      omega
    have H : i.val<9 := by simpa [bm,hn,ho,hr] using hi
    have h0 : ¬t L+3*L.ordinary+9*(b.val-L.ordinary-1)+i.val<t L := by omega
    have h1 : ¬t L+3*L.ordinary+9*(b.val-L.ordinary-1)+i.val<t L+3*L.ordinary := by omega
    have h2 : t L+3*L.ordinary+9*(b.val-L.ordinary-1)+i.val<t L+3*L.ordinary+9*L.full := by omega
    apply Fin.ext
    simp only [blockOfMark,markEmbed,markStart,if_neg hn,if_neg ho,
      if_neg h0,if_neg h1,if_pos h2]
    omega
  · have hn : (residualBlock L).val≠0 := by simp [residualBlock]
    have ho : ¬isOrdinary L (residualBlock L) := by simp [isOrdinary,residualBlock]; omega
    have h0 : ¬t L+3*L.ordinary+9*((residualBlock L).val-L.ordinary-1)+i.val<t L := by omega
    have h1 : ¬t L+3*L.ordinary+9*((residualBlock L).val-L.ordinary-1)+i.val<t L+3*L.ordinary := by omega
    have h2 : ¬t L+3*L.ordinary+9*((residualBlock L).val-L.ordinary-1)+i.val<t L+3*L.ordinary+9*L.full := by
      simp [residualBlock]
      omega
    simp [blockOfMark,markEmbed,markStart,hn,ho,h0,h1,h2]

/-- A common prefix rank target reduces to the signed sector budget
of the original paper. This is only the arithmetic, not a claim
that arbitrary tile ranks have been realized. -/
theorem square_budget (L : Layout) :
    (3*(width L:ℤ)^2-(marks L:ℤ)*(2*(width L:ℤ)+1))=
      SatelliteSectorBudget.earlier (h L) (t L) L.ordinary L.full L.residual.val 0 0+
      SatelliteSectorBudget.joint (h L) (t L) L.residual.val 0 := by
  have H := SatelliteSectorBudget.budget (h L) (t L) L.ordinary L.full L.residual.val
    0 0 (compatibility L)
  dsimp only at H
  push_cast [width,marks,satellites]
  nlinarith only [H]

#print axioms exists_layout
#print axioms start_bound
#print axioms coord_owner
#print axioms mark_owner
#print axioms square_budget

end ResearchVerification.Friedland.SquareH2.SatelliteSquareLayout
