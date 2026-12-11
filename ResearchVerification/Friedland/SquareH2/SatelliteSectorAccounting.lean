import ResearchVerification.Friedland.SquareH2.SatelliteProbeAllocation

/-! The exact global rank accounting for the square overmark proof.
Charges are SIGNED before grouping: an individual satellite diagonal
can have negative expected corank. The jet sector includes both its
anchor crosses before conversion to naturals. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSectorAccounting

open SatelliteSquareLayout SatelliteSquareSupport
open scoped BigOperators Nat

abbrev Pair (L : Layout) := Block L × Block L
abbrev Sector (L : Layout) := Fin (sectorCount L)

theorem ordinary_shape (L : Layout) (q : Fin L.ordinary) :
    bw L (ordinaryBlock L q)=3 ∧ bm L (ordinaryBlock L q)=3 := by
  have hq := q.isLt
  have h0 : (ordinaryBlock L q).val≠0 := by simp [ordinaryBlock]
  have ho : isOrdinary L (ordinaryBlock L q) := by
    simp [isOrdinary,ordinaryBlock]
  simp [bw,bm,h0,ho]

theorem full_shape (L : Layout) (q : Fin L.full) :
    bw L (fullBlock L q)=6 ∧ bm L (fullBlock L q)=9 := by
  have hq := q.isLt
  have h0 : (fullBlock L q).val≠0 := by simp [fullBlock]
  have ho : ¬isOrdinary L (fullBlock L q) := by
    simp [isOrdinary,fullBlock]
    omega
  have hr : fullBlock L q≠residualBlock L := by
    intro h
    have H := congrArg Fin.val h
    simp [fullBlock,residualBlock] at H
    omega
  simp [bw,bm,h0,ho,hr]

theorem residual_shape (L : Layout) :
    bw L (residualBlock L)=2*L.residual.val ∧
      bm L (residualBlock L)=3*L.residual.val := by
  have h0 : (residualBlock L).val≠0 := by simp [residualBlock]
  have ho : ¬isOrdinary L (residualBlock L) := by
    simp [isOrdinary,residualBlock]
  simp [bw,bm,h0,ho]

/-- Exact enumeration of every macro block, including the possibly
empty residual group. This is a sum identity, not a rank estimate. -/
theorem sum_blocks {A : Type} [AddCommMonoid A] (L : Layout)
    (f : Block L → A) :
    (∑ b,f b)=f (anchorBlock L)+
      (∑ q : Fin L.ordinary,f (ordinaryBlock L q))+
      (∑ q : Fin L.full,f (fullBlock L q))+f (residualBlock L) := by
  let f' : Fin (L.ordinary+L.full+1+1) → A := fun b => f ⟨b.val,b.isLt⟩
  change (∑ b : Fin (L.ordinary+L.full+1+1),f' b)=_
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ,Fin.sum_univ_add]
  have hanchor : f' (Fin.castSucc 0)=f (anchorBlock L) := by
    rfl
  have hord (i : Fin L.ordinary) :
      f' ((Fin.castAdd L.full i).succ.castSucc)=f (ordinaryBlock L i) := by
    apply congrArg f
    apply Fin.ext
    simp [f',ordinaryBlock]
  have hfull (i : Fin L.full) :
      f' ((Fin.natAdd L.ordinary i).succ.castSucc)=f (fullBlock L i) := by
    change f (⟨L.ordinary+i.val+1, _⟩ : Block L)=_
    apply congrArg f
    apply Fin.ext
    simp [fullBlock]
    <;> omega
  have hres : f' (Fin.last (L.ordinary+L.full+1))=f (residualBlock L) := by
    rfl
  simp only [hanchor,hord,hfull,hres]
  abel

theorem sum_width (L : Layout) : (∑ b,bw L b)=width L := by
  rw [sum_blocks]
  simp only [show bw L (anchorBlock L)=h L from rfl,
    fun q => (ordinary_shape L q).1,fun q => (full_shape L q).1,
    (residual_shape L).1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change h L+L.ordinary*3+L.full*6+2*L.residual.val=width L
  unfold width satellites
  omega

theorem sum_marks (L : Layout) : (∑ b,bm L b)=marks L := by
  rw [sum_blocks]
  simp only [show bm L (anchorBlock L)=t L from rfl,
    fun q => (ordinary_shape L q).2,fun q => (full_shape L q).2,
    (residual_shape L).2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change t L+L.ordinary*3+L.full*9+3*L.residual.val=marks L
  unfold marks satellites
  omega

def homePair (L : Layout) (p : Pair L) : Sector L :=
  sector L p.1 p.2

/-- Raw tensor rows in each ordered macro pair. -/
def rowCharge (L : Layout) (p : Pair L) : ℤ :=
  3*(bw L p.1:ℤ)*(bw L p.2:ℤ)

/-- Expected affine tangent dimension charged to this ordered pair.
The extra +1 is on the matching diagonal only. -/
def baseCharge (L : Layout) (p : Pair L) : ℤ :=
  (bm L p.1:ℤ)*(bw L p.2:ℤ)+(bm L p.2:ℤ)*(bw L p.1:ℤ)+
    (if p.1=p.2 then (bm L p.1:ℤ) else 0)

def deficitCharge (L : Layout) (p : Pair L) : ℤ :=
  rowCharge L p-baseCharge L p

noncomputable def push {A B : Type} [Fintype A] [DecidableEq B]
    (f : A → B) (g : A → ℤ) (b : B) : ℤ :=
  ∑ a,if f a=b then g a else 0

theorem sum_push {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (g : A → ℤ) : (∑ b,push f g b)=∑ a,g a := by
  classical
  unfold push
  rw [Finset.sum_comm]
  simp

noncomputable def rowZ (L : Layout) : Sector L → ℤ :=
  push (homePair L) (rowCharge L)

noncomputable def deficitZ (L : Layout) : Sector L → ℤ :=
  push (homePair L) (deficitCharge L)

theorem sum_outer {A : Type} [Fintype A] (f g : A → ℤ) :
    (∑ p : A × A,f p.1*g p.2)=(∑ i,f i)*(∑ j,g j) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

theorem sum_diagonal {A : Type} [Fintype A] [DecidableEq A] (f : A → ℤ) :
    (∑ p : A × A,if p.1=p.2 then f p.1 else 0)=∑ i,f i := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem sum_rowZ (L : Layout) : (∑ z,rowZ L z)=3*(width L:ℤ)^2 := by
  classical
  unfold rowZ
  rw [sum_push]
  have hw : (∑ i : Block L,(bw L i:ℤ))=width L := by
    exact_mod_cast sum_width L
  have H : (∑ p : Pair L,(bw L p.1:ℤ)*(bw L p.2:ℤ)) =
      (∑ i : Block L,(bw L i:ℤ))*(∑ i : Block L,(bw L i:ℤ)) :=
    sum_outer (A:=Block L) (fun i => (bw L i:ℤ)) (fun i => (bw L i:ℤ))
  calc
    (∑ p : Pair L,rowCharge L p) =
        3*(∑ p : Pair L,(bw L p.1:ℤ)*(bw L p.2:ℤ)) := by
      simp only [rowCharge,mul_assoc,Finset.mul_sum]
    _ = 3*(width L:ℤ)^2 := by rw [H,hw,pow_two]

theorem sum_baseCharge (L : Layout) :
    (∑ p : Pair L,baseCharge L p)=(marks L:ℤ)*(2*(width L:ℤ)+1) := by
  classical
  have hw : (∑ i : Block L,(bw L i:ℤ))=width L := by exact_mod_cast sum_width L
  have hm : (∑ i : Block L,(bm L i:ℤ))=marks L := by exact_mod_cast sum_marks L
  have h1 : (∑ p : Pair L,(bm L p.1:ℤ)*(bw L p.2:ℤ))=
      (∑ i : Block L,(bm L i:ℤ))*(∑ i : Block L,(bw L i:ℤ)) :=
    sum_outer (A:=Block L) (fun i => (bm L i:ℤ)) (fun i => (bw L i:ℤ))
  have h2 : (∑ p : Pair L,(bw L p.1:ℤ)*(bm L p.2:ℤ))=
      (∑ i : Block L,(bw L i:ℤ))*(∑ i : Block L,(bm L i:ℤ)) :=
    sum_outer (A:=Block L) (fun i => (bw L i:ℤ)) (fun i => (bm L i:ℤ))
  have h3 : (∑ p : Pair L,if p.1=p.2 then (bm L p.1:ℤ) else 0)=
      ∑ i : Block L,(bm L i:ℤ) :=
    sum_diagonal (A:=Block L) (fun i => (bm L i:ℤ))
  calc
    _ = (∑ p : Pair L,(bm L p.1:ℤ)*(bw L p.2:ℤ))+
        (∑ p : Pair L,(bw L p.1:ℤ)*(bm L p.2:ℤ))+
        (∑ p : Pair L,if p.1=p.2 then (bm L p.1:ℤ) else 0) := by
      unfold baseCharge
      simp only [Finset.sum_add_distrib]
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      exact mul_comm _ _
    _ = _ := by rw [h1,h2,h3,hw,hm]; ring

theorem sum_deficitZ (L : Layout) :
    (∑ z,deficitZ L z)=
      3*(width L:ℤ)^2-(marks L:ℤ)*(2*(width L:ℤ)+1) := by
  classical
  unfold deficitZ
  rw [sum_push]
  simp only [deficitCharge,Finset.sum_sub_distrib,sum_baseCharge]
  have H := sum_rowZ L
  unfold rowZ at H
  rw [sum_push] at H
  rw [H]

/-- Convert grouped signed charges only after their local
nonnegativity has been established. -/
noncomputable def rows (L : Layout) (s : Sector L) : ℕ := (rowZ L s).toNat
noncomputable def deficits (L : Layout) (s : Sector L) : ℕ := (deficitZ L s).toNat

theorem row_nonneg (L : Layout) (s : Sector L) : 0 ≤ rowZ L s := by
  classical
  unfold rowZ push
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · unfold rowCharge
    positivity
  · exact le_rfl

theorem sum_rows (L : Layout) : (∑ s,rows L s)=3*(width L)^2 := by
  have H : (∑ s : Sector L,(rows L s:ℤ))=3*(width L:ℤ)^2 := by
    have he (s : Sector L) : (rows L s:ℤ)=rowZ L s :=
      Int.toNat_of_nonneg (row_nonneg L s)
    simp_rw [he]
    exact sum_rowZ L
  exact_mod_cast H

theorem sum_deficits (L : Layout) (hn : ∀ s,0 ≤ deficitZ L s) :
    (∑ s,deficits L s)+marks L*(2*width L+1)=3*(width L)^2 := by
  have H : (∑ s : Sector L,(deficits L s:ℤ))=
      3*(width L:ℤ)^2-(marks L:ℤ)*(2*(width L:ℤ)+1) := by
    have he (s : Sector L) : (deficits L s:ℤ)=deficitZ L s :=
      Int.toNat_of_nonneg (hn s)
    simp_rw [he]
    exact sum_deficitZ L
  have H' : (∑ s : Sector L,(deficits L s:ℤ))+
      (marks L:ℤ)*(2*(width L:ℤ)+1)=3*(width L:ℤ)^2 := by linarith
  exact_mod_cast H'

section Prefix

/-- Capacity of each genuinely ordered sector, with zero capacity
outside the original index type. The ceiling is needed only on the
last joint sector. -/
noncomputable def cap {n : ℕ} (D : Fin (n+1) → ℕ) (i : ℕ) : ℕ :=
  if hi : i < n+1 then (D ⟨i,hi⟩+2)/3 else 0

theorem cap_at {n : ℕ} (D : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    cap D i.val=(D i+2)/3 := by
  simp [cap,i.isLt]

theorem cap_earlier {n : ℕ} (D : Fin (n+1) → ℕ)
    (hdiv : ∀ i : Fin n,D i.castSucc%3=0) (i : Fin n) :
    3*cap D i.val=D i.castSucc := by
  rw [← show i.castSucc.val=i.val from rfl,cap_at]
  have H := hdiv i
  omega

noncomputable def gain {n : ℕ} (D : Fin (n+1) → ℕ) (E : ℕ)
    (i : Fin (n+1)) : ℕ :=
  min (3*SatelliteProbeAllocation.count (cap D) E i.val) (D i)

theorem sum_deficit_cap {n : ℕ} (D : Fin (n+1) → ℕ)
    (hdiv : ∀ i : Fin n,D i.castSucc%3=0) :
    (∑ i,D i)=3*SatelliteProbeAllocation.«prefix» (cap D) n+D (Fin.last n) := by
  rw [Fin.sum_univ_castSucc]
  have H : (∑ i : Fin n,D i.castSucc)=
      3*SatelliteProbeAllocation.«prefix» (cap D) n := by
    simp_rw [← cap_earlier D hdiv]
    rw [← Finset.mul_sum]
    congr 1
    unfold SatelliteProbeAllocation.«prefix»
    exact Fin.sum_univ_eq_sum_range (cap D) n
  rw [H]

theorem sum_gain {n : ℕ} (D : Fin (n+1) → ℕ)
    (E : ℕ) (hdiv : ∀ i : Fin n,D i.castSucc%3=0) :
    (∑ i,gain D E i)=min (3*E) (∑ i,D i) := by
  rw [Fin.sum_univ_castSucc]
  have H (i : Fin n) : gain D E i.castSucc=
      3*SatelliteProbeAllocation.count (cap D) E i.val := by
    have hc := SatelliteProbeAllocation.count_le (cap D) E i.val
    have hd := cap_earlier D hdiv i
    unfold gain
    change min (3*SatelliteProbeAllocation.count (cap D) E i.val) (D i.castSucc)=_
    omega
  simp_rw [H]
  rw [← Finset.mul_sum]
  have he : (∑ i : Fin n,SatelliteProbeAllocation.count (cap D) E i.val)=
      ∑ i ∈ Finset.range n,SatelliteProbeAllocation.count (cap D) E i :=
    Fin.sum_univ_eq_sum_range (SatelliteProbeAllocation.count (cap D) E) n
  rw [he]
  change 3*(∑ i ∈ Finset.range n,SatelliteProbeAllocation.count (cap D) E i)+
    min (3*SatelliteProbeAllocation.count (cap D) E n) (D (Fin.last n))=_
  rw [sum_deficit_cap D hdiv]
  exact SatelliteProbeAllocation.allocated_gain (cap D) E n (D (Fin.last n))
    (cap_at D (Fin.last n))

noncomputable def need {n : ℕ} (R D : Fin (n+1) → ℕ)
    (E : ℕ) (i : Fin (n+1)) : ℕ := R i-D i+gain D E i

/-- Global sum of local rank targets, with no loss from the last
one or two external directions. -/
theorem sum_need {n : ℕ} (R D : Fin (n+1) → ℕ) (E : ℕ)
    (hfit : ∀ i,D i ≤ R i) (hdiv : ∀ i : Fin n,D i.castSucc%3=0) :
    (∑ i,need R D E i)=
      min (∑ i,R i) ((∑ i,R i)-(∑ i,D i)+3*E) := by
  have hd : (∑ i,D i) ≤∑ i,R i := Finset.sum_le_sum (fun i _ => hfit i)
  have H (i : Fin (n+1)) : need R D E i+D i=R i+gain D E i := by
    unfold need
    have h := hfit i
    omega
  have hs := congrArg (fun f : Fin (n+1) → ℕ => ∑ i,f i) (funext H)
  simp only [Finset.sum_add_distrib,sum_gain D E hdiv] at hs
  omega

end Prefix

#print axioms sum_width
#print axioms sum_marks
#print axioms sum_deficitZ
#print axioms sum_deficits
#print axioms sum_need

end ResearchVerification.Friedland.SquareH2.SatelliteSectorAccounting
