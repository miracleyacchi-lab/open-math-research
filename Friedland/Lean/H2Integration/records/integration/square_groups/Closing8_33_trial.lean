import FinIntervals
import Mathlib.Tactic.FinCases
import ScatterUnits80
import Restrict_8_33_0
import Weight8_33
import Panel8_33_0
import Panel8_33_1
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
variable {a h k:ℕ}
def rowLabel (r:Eqn a h k) : ℕ :=
  match r.2 with
  | .inl i => i.val
  | .inr _ => r.1.val
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark

/-! Assemble a case directly from the short rectangular certificates.
The kernel matrix never occurs as an array of a*h*h by u entries.
The output uses exactly the pivot indices of the archived witness. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
open Matrix HeadCoreFiniteKernel LiteralParameterGlue
open _root_.Friedland.Word.Numeric
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200
variable {a q h k n u r:ℕ}

structure SeedRecord (a q h k n u r seed:ℕ) (hn:0<n) (hk:k≤a) (hnq:n≤q) where
  hb : 2*k*h<2^20
  hw : q*a<2^20
  m : Fin a→ℕ
  f : Fin a→ℕ
  hd : (∑ i,m i)+u=nc a h
  rows : ∀ i,Fin (m i)→Eqn a h k
  v : ∀ i,Fin (m i)→Slot a h
  b : ∀ i,Fin (f i)→Fin h × Fin h
  idx : Fin u→Σ i,Fin (f i)
  A : Fin a→Array ℕ
  X : Fin a→Array ℕ
  Y : Fin a→Array ℕ
  Z : Fin a→Array ℕ
  hr : ∀ i l,rowLabel (rows i l)=i.val
  hc : ∀ i l,(v i l).1=i
  hm : ∀ i,m i≤262144
  ha : ∀ i,agree seed (rows i) (v i) (A i)
  hi : ∀ i,check (m i) (A i) (X i)=true
  hy : ∀ i l t,cell seed (rows i l) (i,b i t)=entry ((Y i)[l.val]?.getD 0) t.val
  hz : ∀ i,productCheck (m i) (m i) (f i) (A i) (Z i) (Y i)=true
  p : Fin n→Fin (nb a h)→LE a h k
  j : Fin n→Fin r→LE a h k
  S : Fin n→Array ℕ
  R : Fin n→Array ℕ
  C : Fin n→Fin a→Array ℕ
  D : Fin n→Fin a→Array ℕ
  hp : ∀ t,
      let M:=LiteralParameterGlue.localMatrix (input a q h k n seed hn hk) (rep hnq t)
      LocalProducts (border (b:=nb a h) (c:=nc a h) M) (center (b:=nb a h) (c:=nc a h) M)
        (fun i=>leCode (p t i)) (fun i=>leCode (j t i)) (rectangle r (nc a h) (S t))
  hf : ∀ t i (l:Fin r) x,entry ((S t)[l.val]?.getD 0) (crCode (i,(v i x).2)).val=
      entry ((C t i)[l.val]?.getD 0) x.val
  he : ∀ t (l:Fin r) z,let i:=(idx z).1
      (entry ((R t)[l.val]?.getD 0) z.val +
         entry ((D t i)[l.val]?.getD 0) (idx z).2.val)%1009 =
      entry ((S t)[l.val]?.getD 0) (crCode (i,b i (idx z).2)).val
  ht : ∀ t i,productCheck r (m i) (f i) (C t i) (Z i) (D t i)=true
  mask : Fin a→ℕ
  bot : Fin u→Fin q × Fin r
  L : Array ℕ
  V : Array ℕ
  hmask : masksAgree (fun z=>(idx z).1) mask
  hL : weightedRows (fun z=>(idx z).1) mask R (slot hn) bot L
  hbound : u≤262144
  hV : check u L V=true
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark

namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.Close8_33
open LiteralParameterGlue _root_.Friedland.Word.Numeric
set_option maxRecDepth 32000
set_option maxHeartbeats 36000000

def m (i:Fin 8) := (#[5,1,1,1,1,1,1,1] : Array ℕ)[i.val]?.getD 0
def f (i:Fin 8) := (#[4,8,8,8,8,8,8,8] : Array ℕ)[i.val]?.getD 0
def dR (i:Fin 8) : Fin (m i)→Eqn 8 3 1 := by
  revert i
  refine Fin.cases c8_33_d0R ?_
  refine Fin.cases c8_33_d1R ?_
  refine Fin.cases c8_33_d2R ?_
  refine Fin.cases c8_33_d3R ?_
  refine Fin.cases c8_33_d4R ?_
  refine Fin.cases c8_33_d5R ?_
  refine Fin.cases c8_33_d6R ?_
  refine Fin.cases c8_33_d7R ?_
  exact fun t=>Fin.elim0 t
def dC (i:Fin 8) : Fin (m i)→Slot 8 3 := by
  revert i
  refine Fin.cases c8_33_d0C ?_
  refine Fin.cases c8_33_d1C ?_
  refine Fin.cases c8_33_d2C ?_
  refine Fin.cases c8_33_d3C ?_
  refine Fin.cases c8_33_d4C ?_
  refine Fin.cases c8_33_d5C ?_
  refine Fin.cases c8_33_d6C ?_
  refine Fin.cases c8_33_d7C ?_
  exact fun t=>Fin.elim0 t
def dU (i:Fin 8) : Fin (f i)→Fin 3 × Fin 3 := by
  revert i
  refine Fin.cases c8_33_d0U ?_
  refine Fin.cases c8_33_d1U ?_
  refine Fin.cases c8_33_d2U ?_
  refine Fin.cases c8_33_d3U ?_
  refine Fin.cases c8_33_d4U ?_
  refine Fin.cases c8_33_d5U ?_
  refine Fin.cases c8_33_d6U ?_
  refine Fin.cases c8_33_d7U ?_
  exact fun t=>Fin.elim0 t
def dA (i:Fin 8) : Array ℕ :=
  (#[c8_33_d0A,c8_33_d1A,c8_33_d2A,c8_33_d3A,c8_33_d4A,c8_33_d5A,c8_33_d6A,c8_33_d7A] : Array (Array ℕ))[i.val]?.getD #[]
def dX (i:Fin 8) : Array ℕ :=
  (#[c8_33_d0X,c8_33_d1X,c8_33_d2X,c8_33_d3X,c8_33_d4X,c8_33_d5X,c8_33_d6X,c8_33_d7X] : Array (Array ℕ))[i.val]?.getD #[]
def dY (i:Fin 8) : Array ℕ :=
  (#[c8_33_d0Y,c8_33_d1Y,c8_33_d2Y,c8_33_d3Y,c8_33_d4Y,c8_33_d5Y,c8_33_d6Y,c8_33_d7Y] : Array (Array ℕ))[i.val]?.getD #[]
def dZ (i:Fin 8) : Array ℕ :=
  (#[c8_33_d0Z,c8_33_d1Z,c8_33_d2Z,c8_33_d3Z,c8_33_d4Z,c8_33_d5Z,c8_33_d6Z,c8_33_d7Z] : Array (Array ℕ))[i.val]?.getD #[]
def dp (t:Fin 2) : Fin 128 → LiteralParameterGlue.LE 8 3 1 := by
  revert t
  refine Fin.cases LocalData.Panel8_33_0.p ?_
  refine Fin.cases LocalData.Panel8_33_1.p ?_
  exact fun t=>Fin.elim0 t
def dj (t:Fin 2) : Fin 4 → LiteralParameterGlue.LE 8 3 1 := by
  revert t
  refine Fin.cases LocalData.Panel8_33_0.j ?_
  refine Fin.cases LocalData.Panel8_33_1.j ?_
  exact fun t=>Fin.elim0 t
def dS (t:Fin 2) : Array ℕ := by
  revert t
  refine Fin.cases LocalData.Panel8_33_0.S ?_
  refine Fin.cases LocalData.Panel8_33_1.S ?_
  exact fun t=>Fin.elim0 t
def coords : Array (Σ i,Fin (f i)) := #[⟨0,⟨0,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨0,⟨2,by decide⟩⟩,⟨0,⟨3,by decide⟩⟩,⟨1,⟨0,by decide⟩⟩,⟨1,⟨1,by decide⟩⟩,⟨1,⟨2,by decide⟩⟩,⟨1,⟨3,by decide⟩⟩,⟨1,⟨4,by decide⟩⟩,⟨1,⟨5,by decide⟩⟩,⟨1,⟨6,by decide⟩⟩,⟨1,⟨7,by decide⟩⟩,⟨2,⟨0,by decide⟩⟩,⟨2,⟨1,by decide⟩⟩,⟨2,⟨2,by decide⟩⟩,⟨2,⟨3,by decide⟩⟩,⟨2,⟨4,by decide⟩⟩,⟨2,⟨5,by decide⟩⟩,⟨2,⟨6,by decide⟩⟩,⟨2,⟨7,by decide⟩⟩,⟨3,⟨0,by decide⟩⟩,⟨3,⟨1,by decide⟩⟩,⟨3,⟨2,by decide⟩⟩,⟨3,⟨3,by decide⟩⟩,⟨3,⟨4,by decide⟩⟩,⟨3,⟨5,by decide⟩⟩,⟨3,⟨6,by decide⟩⟩,⟨3,⟨7,by decide⟩⟩,⟨4,⟨0,by decide⟩⟩,⟨4,⟨1,by decide⟩⟩,⟨4,⟨2,by decide⟩⟩,⟨4,⟨3,by decide⟩⟩,⟨4,⟨4,by decide⟩⟩,⟨4,⟨5,by decide⟩⟩,⟨4,⟨6,by decide⟩⟩,⟨4,⟨7,by decide⟩⟩,⟨5,⟨0,by decide⟩⟩,⟨5,⟨1,by decide⟩⟩,⟨5,⟨2,by decide⟩⟩,⟨5,⟨3,by decide⟩⟩,⟨5,⟨4,by decide⟩⟩,⟨5,⟨5,by decide⟩⟩,⟨5,⟨6,by decide⟩⟩,⟨5,⟨7,by decide⟩⟩,⟨6,⟨0,by decide⟩⟩,⟨6,⟨1,by decide⟩⟩,⟨6,⟨2,by decide⟩⟩,⟨6,⟨3,by decide⟩⟩,⟨6,⟨4,by decide⟩⟩,⟨6,⟨5,by decide⟩⟩,⟨6,⟨6,by decide⟩⟩,⟨6,⟨7,by decide⟩⟩,⟨7,⟨0,by decide⟩⟩,⟨7,⟨1,by decide⟩⟩,⟨7,⟨2,by decide⟩⟩,⟨7,⟨3,by decide⟩⟩,⟨7,⟨4,by decide⟩⟩,⟨7,⟨5,by decide⟩⟩,⟨7,⟨6,by decide⟩⟩,⟨7,⟨7,by decide⟩⟩]
def idx (z:Fin 60) := coords[z.val]?.getD ⟨0,⟨0,by decide⟩⟩
def blocka (t:Fin 2) (i:Fin 8) : Array ℕ :=
  let g:Array (Array (Array ℕ)) := #[#[Restrict8_33t0g0.a,Restrict8_33t0g1.a,Restrict8_33t0g2.a,Restrict8_33t0g3.a,Restrict8_33t0g4.a,Restrict8_33t0g5.a,Restrict8_33t0g6.a,Restrict8_33t0g7.a],#[Restrict8_33t1g0.a,Restrict8_33t1g1.a,Restrict8_33t1g2.a,Restrict8_33t1g3.a,Restrict8_33t1g4.a,Restrict8_33t1g5.a,Restrict8_33t1g6.a,Restrict8_33t1g7.a]]
  ((g[t.val]?.getD #[])[i.val]?).getD #[]
def blocky (t:Fin 2) (i:Fin 8) : Array ℕ :=
  let g:Array (Array (Array ℕ)) := #[#[Restrict8_33t0g0.y,Restrict8_33t0g1.y,Restrict8_33t0g2.y,Restrict8_33t0g3.y,Restrict8_33t0g4.y,Restrict8_33t0g5.y,Restrict8_33t0g6.y,Restrict8_33t0g7.y],#[Restrict8_33t1g0.y,Restrict8_33t1g1.y,Restrict8_33t1g2.y,Restrict8_33t1g3.y,Restrict8_33t1g4.y,Restrict8_33t1g5.y,Restrict8_33t1g6.y,Restrict8_33t1g7.y]]
  ((g[t.val]?.getD #[])[i.val]?).getD #[]

theorem labels : (fun z=>(idx z).1)=W8_33.label := by
  have h:∀ z,(idx z).1=W8_33.label z:=by decide +kernel
  exact funext h

def matchPivotRow (i:Fin 4) : Prop :=
  ∀ (t:Fin 2) (l:Fin 8) (x:Fin (m l)),
    entry ((dS t)[i.val]?.getD 0) (crCode (l,(dC l x).2)).val =
      entry ((blocka t l)[i.val]?.getD 0) x.val
theorem matchPivotFrom0Len1 : _root_.Friedland.FinIntervals.holds matchPivotRow 0 1 (by decide) := by
  unfold _root_.Friedland.FinIntervals.holds matchPivotRow
  decide +kernel
theorem matchPivotFrom1Len1 : _root_.Friedland.FinIntervals.holds matchPivotRow 1 1 (by decide) := by
  unfold _root_.Friedland.FinIntervals.holds matchPivotRow
  decide +kernel
theorem matchPivotFrom0Len2 : _root_.Friedland.FinIntervals.holds matchPivotRow 0 2 (by decide) := _root_.Friedland.FinIntervals.join matchPivotRow 0 1 1 (by decide) matchPivotFrom0Len1 matchPivotFrom1Len1
theorem matchPivotFrom2Len1 : _root_.Friedland.FinIntervals.holds matchPivotRow 2 1 (by decide) := by
  unfold _root_.Friedland.FinIntervals.holds matchPivotRow
  decide +kernel
theorem matchPivotFrom3Len1 : _root_.Friedland.FinIntervals.holds matchPivotRow 3 1 (by decide) := by
  unfold _root_.Friedland.FinIntervals.holds matchPivotRow
  decide +kernel
theorem matchPivotFrom2Len2 : _root_.Friedland.FinIntervals.holds matchPivotRow 2 2 (by decide) := _root_.Friedland.FinIntervals.join matchPivotRow 2 1 1 (by decide) matchPivotFrom2Len1 matchPivotFrom3Len1
theorem matchPivotFrom0Len4 : _root_.Friedland.FinIntervals.holds matchPivotRow 0 4 (by decide) := _root_.Friedland.FinIntervals.join matchPivotRow 0 2 2 (by decide) matchPivotFrom0Len2 matchPivotFrom2Len2
theorem matchPivot : ∀ i,matchPivotRow i := _root_.Friedland.FinIntervals.close matchPivotRow (by decide) matchPivotFrom0Len4
#print axioms matchPivot
def matchResidualRow (i:Fin 4) : Prop :=
  ∀ (t:Fin 2) (z:Fin 60), let l:=(idx z).1
    (entry ((W8_33.R t)[i.val]?.getD 0) z.val +
       entry ((blocky t l)[i.val]?.getD 0) (idx z).2.val)%1009 =
      entry ((dS t)[i.val]?.getD 0) (crCode (l,dU l (idx z).2)).val
theorem matchResidualFrom0Len1 : _root_.Friedland.FinIntervals.holds matchResidualRow 0 1 (by decide) := by
  unfold _root_.Friedland.FinIntervals.holds matchResidualRow
  decide +kernel
theorem matchResidualFrom1Len1 : _root_.Friedland.FinIntervals.holds matchResidualRow 1 1 (by decide) := by
  unfold _root_.Friedland.FinIntervals.holds matchResidualRow
  decide +kernel
theorem matchResidualFrom0Len2 : _root_.Friedland.FinIntervals.holds matchResidualRow 0 2 (by decide) := _root_.Friedland.FinIntervals.join matchResidualRow 0 1 1 (by decide) matchResidualFrom0Len1 matchResidualFrom1Len1
theorem matchResidualFrom2Len1 : _root_.Friedland.FinIntervals.holds matchResidualRow 2 1 (by decide) := by
  unfold _root_.Friedland.FinIntervals.holds matchResidualRow
  decide +kernel
theorem matchResidualFrom3Len1 : _root_.Friedland.FinIntervals.holds matchResidualRow 3 1 (by decide) := by
  unfold _root_.Friedland.FinIntervals.holds matchResidualRow
  decide +kernel
theorem matchResidualFrom2Len2 : _root_.Friedland.FinIntervals.holds matchResidualRow 2 2 (by decide) := _root_.Friedland.FinIntervals.join matchResidualRow 2 1 1 (by decide) matchResidualFrom2Len1 matchResidualFrom3Len1
theorem matchResidualFrom0Len4 : _root_.Friedland.FinIntervals.holds matchResidualRow 0 4 (by decide) := _root_.Friedland.FinIntervals.join matchResidualRow 0 2 2 (by decide) matchResidualFrom0Len2 matchResidualFrom2Len2
theorem matchResidual : ∀ i,matchResidualRow i := _root_.Friedland.FinIntervals.close matchResidualRow (by decide) matchResidualFrom0Len4
#print axioms matchResidual

theorem complete : Nonempty (SeedRecord 8 15 3 1 2 60 4 20342434 (by decide) (by decide) (by decide)) := by
  refine ⟨?_⟩
  refine SeedRecord.mk (a:=8) (q:=15) (h:=3) (k:=1) (n:=2) (u:=60) (r:=4)
    (seed:=20342434) (hn:=by decide) (hk:=by decide) (hnq:=by decide) (by decide) (by decide)
    m f ?_ dR dC dU idx dA dX dY dZ ?_ ?_ (by decide +kernel) ?_ ?_ ?_ ?_
    dp dj dS W8_33.R blocka blocky ?_ ?_ ?_ ?_ W8_33.mask W8_33.bot c8_33_lastA c8_33_lastX
    ?_ ?_ (by decide) c8_33_last
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    decide +kernel
  · decide +kernel
  · intro i
    fin_cases i
    · exact c8_33_d0col
    · exact c8_33_d1col
    · exact c8_33_d2col
    · exact c8_33_d3col
    · exact c8_33_d4col
    · exact c8_33_d5col
    · exact c8_33_d6col
    · exact c8_33_d7col
  · intro i
    fin_cases i
    · exact c8_33_d0matches
    · exact c8_33_d1matches
    · exact c8_33_d2matches
    · exact c8_33_d3matches
    · exact c8_33_d4matches
    · exact c8_33_d5matches
    · exact c8_33_d6matches
    · exact c8_33_d7matches
  · intro i
    fin_cases i
    · exact c8_33_d0
    · exact c8_33_d1
    · exact c8_33_d2
    · exact c8_33_d3
    · exact c8_33_d4
    · exact c8_33_d5
    · exact c8_33_d6
    · exact c8_33_d7
  · intro i
    fin_cases i
    · exact c8_33_d0free
    · exact c8_33_d1free
    · exact c8_33_d2free
    · exact c8_33_d3free
    · exact c8_33_d4free
    · exact c8_33_d5free
    · exact c8_33_d6free
    · exact c8_33_d7free
  · intro i
    fin_cases i
    · exact c8_33_d0zero
    · exact c8_33_d1zero
    · exact c8_33_d2zero
    · exact c8_33_d3zero
    · exact c8_33_d4zero
    · exact c8_33_d5zero
    · exact c8_33_d6zero
    · exact c8_33_d7zero
  · intro t
    fin_cases t
    · exact LocalData.Panel8_33_0.panel_ok
    · exact LocalData.Panel8_33_1.panel_ok
  · exact fun t i l x => matchPivot l t i x
  · exact fun t l z => matchResidual l t z
  · intro t i
    fin_cases t <;> fin_cases i
    · have he : Restrict8_33t0g0.x=dZ 0 := by decide +kernel
      have hp:=Restrict8_33t0g0.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t0g1.x=dZ 1 := by decide +kernel
      have hp:=Restrict8_33t0g1.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t0g2.x=dZ 2 := by decide +kernel
      have hp:=Restrict8_33t0g2.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t0g3.x=dZ 3 := by decide +kernel
      have hp:=Restrict8_33t0g3.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t0g4.x=dZ 4 := by decide +kernel
      have hp:=Restrict8_33t0g4.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t0g5.x=dZ 5 := by decide +kernel
      have hp:=Restrict8_33t0g5.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t0g6.x=dZ 6 := by decide +kernel
      have hp:=Restrict8_33t0g6.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t0g7.x=dZ 7 := by decide +kernel
      have hp:=Restrict8_33t0g7.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t1g0.x=dZ 0 := by decide +kernel
      have hp:=Restrict8_33t1g0.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t1g1.x=dZ 1 := by decide +kernel
      have hp:=Restrict8_33t1g1.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t1g2.x=dZ 2 := by decide +kernel
      have hp:=Restrict8_33t1g2.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t1g3.x=dZ 3 := by decide +kernel
      have hp:=Restrict8_33t1g3.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t1g4.x=dZ 4 := by decide +kernel
      have hp:=Restrict8_33t1g4.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t1g5.x=dZ 5 := by decide +kernel
      have hp:=Restrict8_33t1g5.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t1g6.x=dZ 6 := by decide +kernel
      have hp:=Restrict8_33t1g6.proof
      rw [he] at hp
      exact hp
    · have he : Restrict8_33t1g7.x=dZ 7 := by decide +kernel
      have hp:=Restrict8_33t1g7.proof
      rw [he] at hp
      exact hp
  · rw [labels]
    exact W8_33.layout
  · rw [labels]
    exact W8_33.products
#print axioms complete
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.Close8_33
