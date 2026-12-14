import WeightProof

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
