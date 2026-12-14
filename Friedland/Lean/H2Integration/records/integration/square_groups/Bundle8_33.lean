import PanelSound
import Product8_33_0_border
import Product8_33_0_center
import Units81
import Product8_33_1_border
import Product8_33_1_center
import Units82
import Units83
import ScatterUnits80
import Restrict_8_33_0

section
/-! Check the last rescaling on all columns of one label simultaneously.
Masks are themselves checked against the abstract label map. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
open Matrix LiteralParameterGlue HeadCoreFiniteKernel
open _root_.Friedland.Word _root_.Friedland.Word.Numeric _root_.Friedland.Word.Plane
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6800
variable {a u n q r:ℕ}
def masksAgree (label:Fin u→Fin a) (M:Fin a→ℕ):Prop :=
  ∀ j:Fin u,digit (M (label j)) j.val=B-1

def multiplier (i:Fin q) (l:Fin a) := 1+Jump.fast 173 (i.val*a+l.val)%1008

def checkSlice (w raw out mask t:ℕ):Bool :=
  compareLane w (t*(raw &&& mask)) 0 (out &&& mask)

theorem checked_slice (raw out mask t:ℕ) (ht:t≤1008)
    (hr:Small u raw) (ho:Small u out)
    (h:checkSlice u raw out mask t=true) (j:Fin u)
    (hm:digit mask j.val=B-1) :
    (digit raw j.val:F)*(t:F)=(digit out j.val:F):=by
  have bound (x:ℕ) (hx:Small u x) : Small u (x &&& mask):=by
    intro l
    rw [digit_and]
    exact le_trans Nat.and_le_left (hx l)
  let z:=(((t*(raw &&& mask)+0-(out &&& mask))/1009) &&& lanes u 1023)
  have hz:Small u z:=lane_small _ _
  have he:t*(raw &&& mask)+0=(out &&& mask)+1009*z:=eq_of_beq h
  rw [Nat.add_zero] at he
  have h₁ (k:ℕ) (hk:k<u) : t*digit (raw &&& mask) k<B :=
    lt_of_le_of_lt (Nat.mul_le_mul ht (bound raw hr ⟨k,hk⟩)) (by decide)
  have h₂ (k:ℕ) (hk:k<u) : digit (out &&& mask) k+1009*digit z k<B :=
    lt_of_le_of_lt (Nat.add_le_add (bound out ho ⟨k,hk⟩)
      (Nat.mul_le_mul_left _ (hz ⟨k,hk⟩))) (by decide)
  have e:=congrArg (fun x=>digit x j.val) he
  rw [digit_mul _ _ _ h₁ _ j.isLt,digit_ax _ _ _ _ h₂ _ j.isLt,
      digit_and,digit_and,hm,Nat.and_two_pow_sub_one_of_lt_two_pow (digit_lt raw _),
      Nat.and_two_pow_sub_one_of_lt_two_pow (digit_lt out _)] at e
  have c:=congrArg (fun x:ℕ => (x:F)) e
  rw [mul_comm]
  simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero] using c

theorem multiplier_correct (h:q*a<2^20) (i:Fin q) (l:Fin a) :
    (multiplier i l:F)=(scaleInt i l:F):=by
  have h₀:=Nat.mul_le_mul_right a i.isLt
  rw [Nat.succ_mul] at h₀
  have hj:draw 173 (i.val*a+l.val)=Jump.fast 173 (i.val*a+l.val):=
    Jump.draw_eq lcg (fun _ => rfl) (fun _ _ => rfl) 173 _ (by omega)
  rw [multiplier,scaleInt,Int.cast_natCast,hj]

def weightedRows (_label:Fin u→Fin a) (M:Fin a→ℕ)
    (R:Fin n→Array ℕ) (s:Fin q→Fin n) (bot:Fin u→Fin q × Fin r) (L:Array ℕ) : Prop :=
  ∀ i:Fin u, let p:=bot i
             let x:=targetBits ((R (s p.1))[p.2.val]?.getD 0) 0 u
             let y:=targetBits (L[i.val]?.getD 0) 0 u
             ∀ l:Fin a,checkSlice u x y (M l) (multiplier p.1 l)=true

theorem weighted_rows (label:Fin u→Fin a) (M:Fin a→ℕ)
    (R:Fin n→Array ℕ) (s:Fin q→Fin n) (bot:Fin u→Fin q × Fin r) (L:Array ℕ)
    (h:q*a<2^20) (hm:masksAgree label M) (hw:weightedRows label M R s bot L) :
    restricted label (fun i l=>(scaleInt i l:F)) (fun t=>rectangle r u (R t)) s bot=mat u L:=by
  ext i j
  let p:=bot i
  have ht:multiplier p.1 (label j)≤1008:=by unfold multiplier;omega
  have e:=checked_slice _ _ _ _ ht (target_small u _) (target_small u _)
    (hw i (label j)) j (hm j)
  rw [target_value,target_value,multiplier_correct h] at e
  exact e
#print axioms checked_slice
#print axioms multiplier_correct
#print axioms weighted_rows
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark

namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
variable {a u n q r:ℕ}
instance (label:Fin u→Fin a) (M:Fin a→ℕ) : Decidable (masksAgree label M) := by
  unfold masksAgree
  infer_instance

instance (label:Fin u→Fin a) (M:Fin a→ℕ)
    (R:Fin n→Array ℕ) (s:Fin q→Fin n) (bot:Fin u→Fin q × Fin r) (L:Array ℕ) :
    Decidable (weightedRows label M R s bot L) := by
  unfold weightedRows
  infer_instance
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
end

section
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
end

section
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
end

section
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData.Panel8_33_0
open Matrix LiteralParameterGlue HeadCoreFiniteKernel _root_.Friedland.Word.Numeric
set_option maxRecDepth 28000
set_option maxHeartbeats 28000000
def data : Array ℕ := #[
0x4b0f36d90caf955dfe0cdf5062c7ef7aa20be184502f,
0x76890c747341e40185afe4f8d5406c17504e3068e5a6c,
0xa6b5a9ef150ad50701e3b18a67d7367c6948722725f74,
0x277686bf56bbc5fe17dc738d57ab39703c444cce29048,
0x29ce625b07dc6e0de228b558bdc53750cf700426bdc0d,
0xe52d75de252daf5b59dc59f32a4f038abaa291739b742,
0x589a1100302ed26a92630bc6993b0b2fa1795e3360230,
0xe0b2883c0a874d5b256987e349d7b32b32dec760e52ed,
0xa71d4cdc00000ecad6c90000000000000000000000001]
def C := readFactors 8 3 1 data
def S : Array ℕ := #[
0xce8f81c6a841aca7c27b69b57cf68b22e1ec8ef31cc068c766cc2763f83ca4e7e031318e364d1a9aa38df345d9a01942c1512748451cadf376b0348f3e945078c3f12049c1167ed0435f1a554e3b9cea968beed077c8d49bf0f2,
0x3b8fd085654689b86def0f64509858c687f57e262845236ae8af443d640a879ee186642718d8168f74ea0501fc5462b3c9b9aef94cbed78b08d637a93ebc273a33e8e47c7567ee2d54f818cf10bed5bc6255a6e56e27d189b2f9,
0xc32b9dd761e8ab59482ea86bd56ac289fcea7c2d596ee1c2b3f9cfc8e142d877f52be72a2e4351ec29768500ded895d57ce2f7295b51eb744c8e4735733c4ad21720e1278c5c413487239e30a2322a0ee5f6860ed5ed782dd1a6,
0x9facbb4e91bc194f9ad059995f60d103f2c9ae4bc1fd6a8afd19d0a488264018e05a5975d2c7974b856673848eadd8ad8242e5187e85ad48f44efe9c5fbd6f57e79eb89daedff988bd85459d962f766deb5541f65d81465507ea]
def p : Fin 128 → LiteralParameterGlue.LE 8 3 1 :=
  let z : Array (LiteralParameterGlue.LE 8 3 1) := #[
    .inl (0,.inl 0),
    .inl (0,.inr (.inr (.inl 1))),
    .inl (0,.inr (.inr (.inr 0))),
    .inl (0,.inr (.inr (.inr 1))),
    .inl (0,.inr (.inr (.inr 2))),
    .inl (0,.inr (.inl (.inl 1))),
    .inl (1,.inl 0),
    .inl (1,.inr (.inr (.inl 1))),
    .inl (1,.inr (.inr (.inr 0))),
    .inl (1,.inr (.inr (.inr 1))),
    .inl (1,.inr (.inl (.inl 1))),
    .inl (0,.inr (.inl (.inr 0))),
    .inl (0,.inr (.inl (.inr 1))),
    .inl (1,.inr (.inl (.inr 0))),
    .inl (1,.inr (.inl (.inr 1))),
    .inl (0,.inr (.inl (.inr 2))),
    .inl (1,.inl 1),
    .inl (0,.inl 1),
    .inl (2,.inl 0),
    .inl (2,.inr (.inr (.inr 0))),
    .inl (2,.inr (.inr (.inl 1))),
    .inl (1,.inr (.inl (.inr 2))),
    .inl (1,.inr (.inr (.inr 2))),
    .inl (2,.inl 1),
    .inl (3,.inl 0),
    .inl (3,.inr (.inr (.inl 1))),
    .inl (2,.inr (.inl (.inl 1))),
    .inl (2,.inr (.inl (.inr 0))),
    .inl (2,.inr (.inl (.inr 1))),
    .inl (3,.inl 1),
    .inl (2,.inr (.inl (.inr 2))),
    .inl (3,.inr (.inl (.inl 1))),
    .inl (1,.inl 2),
    .inl (2,.inl 2),
    .inl (2,.inr (.inr (.inr 1))),
    .inl (3,.inl 2),
    .inl (4,.inl 0),
    .inl (2,.inr (.inr (.inr 2))),
    .inl (3,.inr (.inl (.inr 0))),
    .inl (3,.inr (.inl (.inr 1))),
    .inl (3,.inr (.inl (.inr 2))),
    .inl (4,.inl 1),
    .inl (0,.inl 2),
    .inl (3,.inr (.inr (.inr 0))),
    .inl (3,.inr (.inr (.inr 1))),
    .inl (3,.inr (.inr (.inr 2))),
    .inl (4,.inl 2),
    .inl (4,.inr (.inl (.inl 1))),
    .inl (2,.inl 3),
    .inl (3,.inl 3),
    .inl (0,.inl 3),
    .inl (1,.inl 3),
    .inl (4,.inl 3),
    .inl (4,.inr (.inl (.inr 0))),
    .inl (4,.inr (.inl (.inr 1))),
    .inl (4,.inr (.inl (.inr 2))),
    .inl (4,.inr (.inr (.inl 1))),
    .inl (4,.inr (.inr (.inr 0))),
    .inl (4,.inr (.inr (.inr 1))),
    .inl (4,.inr (.inr (.inr 2))),
    .inl (5,.inl 0),
    .inl (5,.inl 1),
    .inl (5,.inl 2),
    .inl (5,.inr (.inl (.inl 1))),
    .inl (2,.inl 4),
    .inl (3,.inl 4),
    .inl (4,.inl 4),
    .inl (0,.inl 4),
    .inl (1,.inl 4),
    .inl (5,.inl 3),
    .inl (5,.inl 4),
    .inl (5,.inr (.inl (.inr 0))),
    .inl (5,.inr (.inl (.inr 1))),
    .inl (5,.inr (.inl (.inr 2))),
    .inl (5,.inr (.inr (.inl 1))),
    .inl (5,.inr (.inr (.inr 0))),
    .inl (5,.inr (.inr (.inr 1))),
    .inl (5,.inr (.inr (.inr 2))),
    .inl (6,.inl 0),
    .inl (6,.inl 1),
    .inl (1,.inl 5),
    .inl (4,.inl 5),
    .inl (5,.inl 5),
    .inl (0,.inl 5),
    .inl (2,.inl 5),
    .inl (3,.inl 5),
    .inl (6,.inl 2),
    .inl (6,.inl 3),
    .inl (6,.inl 4),
    .inl (6,.inl 5),
    .inl (6,.inr (.inl (.inl 1))),
    .inl (6,.inr (.inl (.inr 0))),
    .inl (6,.inr (.inl (.inr 1))),
    .inl (6,.inr (.inl (.inr 2))),
    .inl (6,.inr (.inr (.inl 1))),
    .inl (6,.inr (.inr (.inr 0))),
    .inl (0,.inl 6),
    .inl (5,.inl 6),
    .inl (6,.inl 6),
    .inl (4,.inl 6),
    .inl (3,.inl 6),
    .inl (1,.inl 6),
    .inl (2,.inl 6),
    .inl (6,.inr (.inr (.inr 1))),
    .inl (6,.inr (.inr (.inr 2))),
    .inl (7,.inl 0),
    .inl (7,.inl 1),
    .inl (7,.inl 2),
    .inl (7,.inl 3),
    .inl (7,.inl 4),
    .inl (7,.inl 5),
    .inl (7,.inl 6),
    .inl (1,.inl 7),
    .inl (0,.inl 7),
    .inl (3,.inl 7),
    .inl (4,.inl 7),
    .inl (2,.inl 7),
    .inl (6,.inl 7),
    .inl (5,.inl 7),
    .inl (7,.inl 7),
    .inl (7,.inr (.inl (.inl 1))),
    .inl (7,.inr (.inr (.inl 1))),
    .inl (7,.inr (.inl (.inr 0))),
    .inl (7,.inr (.inr (.inr 0))),
    .inl (7,.inr (.inl (.inr 1))),
    .inl (7,.inr (.inr (.inr 1))),
    .inl (7,.inr (.inl (.inr 2))),
    .inl (7,.inr (.inr (.inr 2)))]
  fun i => z[i.val]?.getD (.inl (0,.inl 0))
def j : Fin 4 → LiteralParameterGlue.LE 8 3 1 :=
  let z : Array (LiteralParameterGlue.LE 8 3 1) := #[
    .inr (0,.inl 0),
    .inr (0,.inl 1),
    .inr (0,.inr 0),
    .inr (0,.inr 1)]
  fun i => z[i.val]?.getD (.inr (0,.inl 0))

theorem factors_ok : C=gathered (a:=8) (k:=1) 3 20342434 (0:Fin 2) (by decide) := by
  apply values_equal
  · rintro (t|t) l <;> revert t l <;> decide +kernel
  · rintro (t|t) (l|l) <;> revert t l <;> decide +kernel
  · rintro (t|t) (l|l) <;> revert t l <;> decide +kernel

theorem panel_ok :
    let D:=input 8 15 3 1 2 20342434 (by decide) (by decide)
    let M:=localMatrix D (rep (n:=2) (by decide) (0:Fin 2))
    LocalProducts (border (b:=128) (c:=72) M) (center (b:=128) (c:=72) M)
      (fun i => leCode (p i)) (fun i => leCode (j i)) (rectangle 4 72 S) := by
  refine panel_certificate (a:=8) (h:=3) (k:=1) (q:=15) (r:=4) (n:=2) 20342434 (by decide) (by decide) (by decide)
    (0:Fin 2) (by decide) (by decide) p j C factors_ok
    S c8_33_b0A c8_33_b0X Product8_33_0_border.a Product8_33_0_border.x Product8_33_0_center.x
      Product8_33_0_border.y Product8_33_0_center.y ?_ ?_ ?_ ?_ ?_ c8_33_b0
      Product8_33_0_border.proof Product8_33_0_center.proof
  all_goals
    unfold RowsAgree
    decide +kernel
#print axioms factors_ok
#print axioms panel_ok
end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData.Panel8_33_0
end

section
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData.Panel8_33_1
open Matrix LiteralParameterGlue HeadCoreFiniteKernel _root_.Friedland.Word.Numeric
set_option maxRecDepth 28000
set_option maxHeartbeats 28000000
def data : Array ℕ := #[
0x1c70c864854f615b936438b5abdb3aeefa8e5335f2a57,
0xae4765807daecd825e786492c43a686d789d9542dbb20,
0xf71165f88c36369c3c31a5611e120a7b118f8c219793a,
0x8847d498ff2814906b206a7706956f4cde3918f2a05eb,
0x2b69e7a244a327ada08ec3f96e5a6c0589dd39a297feb,
0xe2a987ee7dd5c55d9154c40af75a2069b80ab9a4f1593,
0x76f1a16acb4e716b7d8538e064e9cbfbe0bfa8956459f,
0x23114ef05a8d72346c0679f65f5775aedcbee5275ef51,
0xa71d4cdc00000ecad6c90000000000000000000000001]
def C := readFactors 8 3 1 data
def S : Array ℕ := #[
0x8d96acbc4e7079d85a9a48a14b2f4186731b6695286f5e48379c03f35373a9e196cfb03dd58cdda232618859785bdd79d74ffa9d2900864f82e79a6821e9b10b76824cd7125a0fa0edc8de9522133b9bda03f6990b74e38511ad,
0x376d70a28389dcfa8806f8020dfec3e142dc0a201a9e264c9f6ffa12c74d6f892279c2454b8e75b35ef77967a9b3ad58954a35b7bcc8539f113b5fa7900ad4f5705df8b69b9e3b378b27ea3b155f0f76cfde58b29f74de173f62,
0xab18c404a5511d02b172670679f770f889d9df9cf7b44a6265de3535280a944af79eb297f5d9daab2b971b19e9d0f1e84a33e823948474dbcdb72670cdc61a17d0225ae66e5d52a7ab61172f4bd599fada72480edc1f82354af3,
0xb84e77bacde05dc2bd0e00f0109194dba4ba1547680c2fa1dc4f4cb7b82d522e35580cac0620e7db2c91ad0cc0aa2939192819e3d481c7b6bbd556a86a3e004447b5fa70ca966f2175b24c6daff24a63caae481310a775694b5b]
def p : Fin 128 → LiteralParameterGlue.LE 8 3 1 :=
  let z : Array (LiteralParameterGlue.LE 8 3 1) := #[
    .inl (0,.inl 0),
    .inl (0,.inr (.inr (.inl 1))),
    .inl (0,.inr (.inr (.inr 0))),
    .inl (0,.inr (.inr (.inr 1))),
    .inl (0,.inr (.inr (.inr 2))),
    .inl (0,.inr (.inl (.inl 1))),
    .inl (1,.inl 0),
    .inl (1,.inr (.inr (.inl 1))),
    .inl (1,.inr (.inr (.inr 0))),
    .inl (1,.inr (.inr (.inr 1))),
    .inl (1,.inr (.inl (.inl 1))),
    .inl (0,.inr (.inl (.inr 0))),
    .inl (0,.inr (.inl (.inr 1))),
    .inl (1,.inr (.inl (.inr 0))),
    .inl (1,.inr (.inl (.inr 1))),
    .inl (0,.inr (.inl (.inr 2))),
    .inl (1,.inl 1),
    .inl (0,.inl 1),
    .inl (2,.inl 0),
    .inl (2,.inr (.inr (.inl 1))),
    .inl (2,.inr (.inr (.inr 0))),
    .inl (1,.inr (.inl (.inr 2))),
    .inl (1,.inr (.inr (.inr 2))),
    .inl (2,.inl 1),
    .inl (3,.inl 0),
    .inl (3,.inr (.inr (.inl 1))),
    .inl (2,.inr (.inl (.inl 1))),
    .inl (2,.inr (.inl (.inr 0))),
    .inl (2,.inr (.inl (.inr 1))),
    .inl (3,.inl 1),
    .inl (2,.inr (.inl (.inr 2))),
    .inl (3,.inr (.inl (.inl 1))),
    .inl (1,.inl 2),
    .inl (2,.inl 2),
    .inl (2,.inr (.inr (.inr 1))),
    .inl (3,.inl 2),
    .inl (4,.inl 0),
    .inl (2,.inr (.inr (.inr 2))),
    .inl (3,.inr (.inl (.inr 0))),
    .inl (3,.inr (.inl (.inr 1))),
    .inl (3,.inr (.inl (.inr 2))),
    .inl (4,.inl 1),
    .inl (0,.inl 2),
    .inl (3,.inr (.inr (.inr 0))),
    .inl (3,.inr (.inr (.inr 1))),
    .inl (3,.inr (.inr (.inr 2))),
    .inl (4,.inl 2),
    .inl (4,.inr (.inl (.inl 1))),
    .inl (2,.inl 3),
    .inl (3,.inl 3),
    .inl (0,.inl 3),
    .inl (1,.inl 3),
    .inl (4,.inl 3),
    .inl (4,.inr (.inl (.inr 0))),
    .inl (4,.inr (.inl (.inr 1))),
    .inl (4,.inr (.inl (.inr 2))),
    .inl (4,.inr (.inr (.inl 1))),
    .inl (4,.inr (.inr (.inr 0))),
    .inl (4,.inr (.inr (.inr 1))),
    .inl (4,.inr (.inr (.inr 2))),
    .inl (5,.inl 0),
    .inl (5,.inl 1),
    .inl (5,.inl 2),
    .inl (5,.inr (.inl (.inl 1))),
    .inl (2,.inl 4),
    .inl (3,.inl 4),
    .inl (4,.inl 4),
    .inl (0,.inl 4),
    .inl (5,.inl 3),
    .inl (5,.inl 4),
    .inl (1,.inl 4),
    .inl (5,.inr (.inl (.inr 0))),
    .inl (5,.inr (.inl (.inr 1))),
    .inl (5,.inr (.inl (.inr 2))),
    .inl (5,.inr (.inr (.inl 1))),
    .inl (5,.inr (.inr (.inr 0))),
    .inl (5,.inr (.inr (.inr 1))),
    .inl (5,.inr (.inr (.inr 2))),
    .inl (6,.inl 0),
    .inl (6,.inl 1),
    .inl (1,.inl 5),
    .inl (0,.inl 5),
    .inl (4,.inl 5),
    .inl (5,.inl 5),
    .inl (2,.inl 5),
    .inl (3,.inl 5),
    .inl (6,.inl 2),
    .inl (6,.inl 3),
    .inl (6,.inl 4),
    .inl (6,.inl 5),
    .inl (6,.inr (.inl (.inl 1))),
    .inl (6,.inr (.inl (.inr 0))),
    .inl (6,.inr (.inl (.inr 1))),
    .inl (6,.inr (.inl (.inr 2))),
    .inl (6,.inr (.inr (.inl 1))),
    .inl (6,.inr (.inr (.inr 0))),
    .inl (0,.inl 6),
    .inl (5,.inl 6),
    .inl (4,.inl 6),
    .inl (6,.inl 6),
    .inl (3,.inl 6),
    .inl (1,.inl 6),
    .inl (2,.inl 6),
    .inl (6,.inr (.inr (.inr 1))),
    .inl (6,.inr (.inr (.inr 2))),
    .inl (7,.inl 0),
    .inl (7,.inl 1),
    .inl (7,.inl 2),
    .inl (7,.inl 3),
    .inl (7,.inl 4),
    .inl (7,.inl 5),
    .inl (7,.inl 6),
    .inl (1,.inl 7),
    .inl (2,.inl 7),
    .inl (3,.inl 7),
    .inl (4,.inl 7),
    .inl (5,.inl 7),
    .inl (6,.inl 7),
    .inl (0,.inl 7),
    .inl (7,.inl 7),
    .inl (7,.inr (.inl (.inl 1))),
    .inl (7,.inr (.inr (.inl 1))),
    .inl (7,.inr (.inl (.inr 0))),
    .inl (7,.inr (.inr (.inr 0))),
    .inl (7,.inr (.inl (.inr 1))),
    .inl (7,.inr (.inr (.inr 1))),
    .inl (7,.inr (.inl (.inr 2))),
    .inl (7,.inr (.inr (.inr 2)))]
  fun i => z[i.val]?.getD (.inl (0,.inl 0))
def j : Fin 4 → LiteralParameterGlue.LE 8 3 1 :=
  let z : Array (LiteralParameterGlue.LE 8 3 1) := #[
    .inr (0,.inl 0),
    .inr (0,.inl 1),
    .inr (0,.inr 0),
    .inr (0,.inr 1)]
  fun i => z[i.val]?.getD (.inr (0,.inl 0))

theorem factors_ok : C=gathered (a:=8) (k:=1) 3 20342434 (1:Fin 2) (by decide) := by
  apply values_equal
  · rintro (t|t) l <;> revert t l <;> decide +kernel
  · rintro (t|t) (l|l) <;> revert t l <;> decide +kernel
  · rintro (t|t) (l|l) <;> revert t l <;> decide +kernel

theorem panel_ok :
    let D:=input 8 15 3 1 2 20342434 (by decide) (by decide)
    let M:=localMatrix D (rep (n:=2) (by decide) (1:Fin 2))
    LocalProducts (border (b:=128) (c:=72) M) (center (b:=128) (c:=72) M)
      (fun i => leCode (p i)) (fun i => leCode (j i)) (rectangle 4 72 S) := by
  refine panel_certificate (a:=8) (h:=3) (k:=1) (q:=15) (r:=4) (n:=2) 20342434 (by decide) (by decide) (by decide)
    (1:Fin 2) (by decide) (by decide) p j C factors_ok
    S c8_33_b1A c8_33_b1X Product8_33_1_border.a Product8_33_1_border.x Product8_33_1_center.x
      Product8_33_1_border.y Product8_33_1_center.y ?_ ?_ ?_ ?_ ?_ c8_33_b1
      Product8_33_1_border.proof Product8_33_1_center.proof
  all_goals
    unfold RowsAgree
    decide +kernel
#print axioms factors_ok
#print axioms panel_ok
end ResearchVerification.Friedland.SquareH2.PivotWitness.LocalData.Panel8_33_1
end

section
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.W8_33
open _root_.Friedland.Word.Numeric HeadCoreFiniteKernel
set_option maxRecDepth 36000
set_option maxHeartbeats 32000000

def labels: Array (Fin 8) := #[0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7]
def masks: Array ℕ := #[0xfffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def indices: Array (Fin 15 × Fin 4) := #[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3),(5,0),(5,1),(5,2),(5,3),(6,0),(6,1),(6,2),(6,3),(7,0),(7,1),(7,2),(7,3),(8,0),(8,1),(8,2),(8,3),(9,0),(9,1),(9,2),(9,3),(10,0),(10,1),(10,2),(10,3),(11,0),(11,1),(11,2),(11,3),(12,0),(12,1),(12,2),(12,3),(13,0),(13,1),(13,2),(13,3),(14,0),(14,1),(14,2),(14,3)]
def blocks: Array (Array ℕ) := #[#[
0xaf88f7e1f875e6a62f325317a44bbf5154dba041833d10f8fccf4819f61a450a19063988257857d0bbc53691ce70ba6625d9496420248cd0bd340abc42efd6523768b0a272fa7709352b57,
0x21b71113be41af640d43282594f4e5d753eb833700eac7b21f883343101661fda176931b169135cbf4724ef8506c84d211d2ed882736283861753dbdf5b41aba5575ab0eaaffeff147e81b,
0xc9ed8ca15ef3b0b3273ce3ddbfb08514dbbac0a1980666f3bcb96c2410a3cce7ae551a85fa9745e82f4cfe0cd1cce305e28cbc2fa78396498d03b1a78cb32a7a117f8ceed9962306247c2d,
0x5dec8beddf927b5a985b3b1eb6216944ecc213e86db1910a4629e9d8a227fb230c6c306834dacd830c8d63b7e5f6b23e101679170772775cd7f8173c4237d8f7013ccd2faf59c266b1fa98],#[
0xd445968c1860c46a8fac4b1e682d93d49211c8f3d089607bdf1dc6960bb41e78d4184e985592defce1310cf3989630dfa9ff7ed7cab0ec791e85589ef8a4de305bcff86dedfecfe78dab25,
0xd789beb2a251471865e4b713c58f551980a5371e152d7447e5d54f0cf5ffa8284a80a6033ce028c0c1d56ecddc68e00a574515542466fad0ceb8acd8b72acc113fadce9f8584842a0e2240,
0xbdd72eb13037b2fbe92c362b478f7e84189102eebe1f36188d09a1c875e9ed2a7e3b62a3cd3f6a9f62f3048a6ee65462ff5fb9c572c18b586538339e2525a5c9c88c738dba39699014c157,
0xf51feca876470f1a88f554f9df8f35f28f7a11e170beb046113a5f2b1b946b57e2383f18511eacf445fb271dfc980e649efa0220a9b6e14c46087e9fc247203fd57479bd2cdf72cc3792ff]]
def label (i:Fin 60) := labels[i.val]?.getD 0
def mask (l:Fin 8) := masks[l.val]?.getD 0
def bot (i:Fin 60) := indices[i.val]?.getD (0,0)
def R (t:Fin 2) := blocks[t.val]?.getD #[]
def template (t:Fin 15) : Fin 2 := ⟨t.val%2,Nat.mod_lt _ (by decide)⟩

theorem layout : masksAgree label mask := by decide +kernel
theorem products : weightedRows label mask R template bot c8_33_lastA := by decide +kernel
theorem final_equality :
    restricted label (fun i l=>(scaleInt i l:F)) (fun t=>rectangle 4 60 (R t)) template bot=
      mat 60 c8_33_lastA :=
  weighted_rows label mask R template bot c8_33_lastA (by decide) layout products
#print axioms layout
#print axioms products
#print axioms final_equality
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.W8_33
end

section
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
  · decide +kernel
  · decide +kernel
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
end

namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark

theorem verified_8_33 : compactCheck 37 :=
  record_closes (a:=8) (q:=15) (h:=3) (k:=1)
    (n:=2) (u:=60) (r:=4) 20342434
    (by decide) (by decide) (by decide) Close8_33.complete
#print axioms verified_8_33
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
