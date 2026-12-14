import SeedRecord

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

theorem assemble_seed
    (seed:ℕ) (hn:0<n) (hk:k≤a) (hnq:n≤q) (hb:2*k*h<2^20) (hw:q*a<2^20)
    (m f:Fin a→ℕ) (hd:(∑ i,m i)+u=nc a h)
    (rows:∀ i,Fin (m i)→Eqn a h k) (v:∀ i,Fin (m i)→Slot a h)
    (b:∀ i,Fin (f i)→Fin h × Fin h) (idx:Fin u→Σ i,Fin (f i))
    (A X Y Z:Fin a→Array ℕ)
    (hr:∀ i l,rowLabel (rows i l)=i.val) (hc:∀ i l,(v i l).1=i)
    (hm:∀ i,m i≤262144)
    (ha:∀ i,agree seed (rows i) (v i) (A i))
    (hi:∀ i,check (m i) (A i) (X i)=true)
    (hy:∀ i l t,cell seed (rows i l) (i,b i t)=entry ((Y i)[l.val]?.getD 0) t.val)
    (hz:∀ i,productCheck (m i) (m i) (f i) (A i) (Z i) (Y i)=true)
    (p:Fin n→Fin (nb a h)→LE a h k) (j:Fin n→Fin r→LE a h k)
    (S R:Fin n→Array ℕ) (C D:Fin n→Fin a→Array ℕ)
    (hp:∀ t,
      let M:=LiteralParameterGlue.localMatrix (input a q h k n seed hn hk) (rep hnq t)
      LocalProducts (border (b:=nb a h) (c:=nc a h) M) (center (b:=nb a h) (c:=nc a h) M)
        (fun i=>leCode (p t i)) (fun i=>leCode (j t i)) (rectangle r (nc a h) (S t)))
    (hf:∀ t i (l:Fin r) x,entry ((S t)[l.val]?.getD 0) (crCode (i,(v i x).2)).val=
      entry ((C t i)[l.val]?.getD 0) x.val)
    (he:∀ t (l:Fin r) z,let i:=(idx z).1
      (entry ((R t)[l.val]?.getD 0) z.val +
         entry ((D t i)[l.val]?.getD 0) (idx z).2.val)%1009 =
      entry ((S t)[l.val]?.getD 0) (crCode (i,b i (idx z).2)).val)
    (ht:∀ t i,productCheck r (m i) (f i) (C t i) (Z i) (D t i)=true)
    (mask:Fin a→ℕ) (bot:Fin u→Fin q × Fin r) (L V:Array ℕ)
    (hmask:masksAgree (fun z=>(idx z).1) mask)
    (hL:weightedRows (fun z=>(idx z).1) mask R (slot hn) bot L)
    (hbound:u≤262144) (hV:check u L V=true) :
    CompactSeed a q h k n r seed hn hk hnq := by
  let T:=fun t=>rectangle r (nc a h) (S t)
  let U:=fun t=>rectangle r u (R t)
  have ha' (t:Fin n) (i:Fin a) (l:Fin r) (x:Fin (m i)) :
      T t l (crCode (i,(v i x).2))=rectangle r (m i) (C t i) l x:=by
    exact congrArg (fun v:ℕ=>(v:F)) (hf t i l x)
  have he' (t:Fin n) (l:Fin r) (z:Fin u) :
      U t l z= -rectangle r (f (idx z).1) (D t (idx z).1) l (idx z).2 +
        T t l (crCode ((idx z).1,b (idx z).1 (idx z).2)):=by
    have hx:=congrArg (fun v:ℕ=>(v:F)) (he t l z)
    simp only [ZMod.natCast_mod,Nat.cast_add] at hx
    rw [neg_add_eq_sub,eq_sub_iff_add_eq]
    exact hx
  have hprod (t:Fin n):T t*assembled m f v b Z idx=U t:=
    restriction_from_blocks m f v b Z idx (T t) (U t) (C t) (D t) hm (ha' t) (he' t) (ht t)
  refine ⟨fun t i=>leCode (p t i),fun t i=>leCode (j t i),T,hp,?_⟩
  exact compressed_core seed hn hk hb m rows v hr hc A X ha hm hi
    (assembled m f v b Z idx) hd (assembled_zero m f v b Z idx seed rows A Y hm hc ha hy hz)
    (fun z=>(idx z).1) (assembled_support m f v b Z idx) T U bot hprod L V
    (weighted_rows _ _ R _ bot L hw hmask hL) hbound hV

theorem record_closes (seed:ℕ) (hn:0<n) (hk:k≤a) (hnq:n≤q)
    (cert:Nonempty (SeedRecord a q h k n u r seed hn hk hnq)) :
    CompactSeed a q h k n r seed hn hk hnq:=by
  obtain ⟨c⟩:=cert
  exact assemble_seed seed hn hk hnq
    c.hb c.hw c.m c.f c.hd c.rows c.v c.b
    c.idx c.A c.X c.Y c.Z c.hr c.hc c.hm
    c.ha c.hi c.hy c.hz c.p c.j c.S c.R
    c.C c.D c.hp c.hf c.he c.ht c.mask c.bot
    c.L c.V c.hmask c.hL c.hbound c.hV
#print axioms assemble_seed
#print axioms record_closes
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
