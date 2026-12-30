import QRLayoutPairCoordinatesV4_2039

/- Compact literal layout dispatcher, purely arithmetic. The actual
   local pair proof objects are indexed by the raw shape/mark flag and
   can be reused by any number of physical ordered block instances.
   A same-shape DISTINCT pair remains distinct and is never assumed
   to have the same source/receiver factor labels. -/
namespace RectangularH3.FAOriginalQR2039
noncomputable section

structure QRRawPairKey2039 where
  a:ℕ
  k:ℕ
  src:QRBlockShape2039
  dst:QRBlockShape2039
  same:Bool
  deriving DecidableEq

def QRRawPairKey2039.valid (p:QRRawPairKey2039):Prop:=
  2≤p.k ∧ p.k≤p.a ∧ 0<p.src.width ∧ 0<p.dst.width ∧
    p.src.marked≤1 ∧ p.dst.marked≤1 ∧ 0<p.src.width-p.src.marked ∧
    (if p.same then 0 else 1)<p.a ∧ (p.same=true→p.src=p.dst)

def QRRawPairKey2039.spec (p:QRRawPairKey2039) (h:p.valid):QRPairSpec2039:=
  ⟨p.a,p.k,p.src,p.dst,p.same,h.1,h.2⟩

def QRPairSpec2039.raw (p:QRPairSpec2039):QRRawPairKey2039:=
  ⟨p.a,p.k,p.src,p.dst,p.same⟩
theorem QRPairSpec2039.raw_inj:Function.Injective QRPairSpec2039.raw:=by
  intro x y h
  have ha:=congrArg QRRawPairKey2039.a h
  have hk:=congrArg QRRawPairKey2039.k h
  have hs:=congrArg QRRawPairKey2039.src h
  have ht:=congrArg QRRawPairKey2039.dst h
  have hm:=congrArg QRRawPairKey2039.same h
  rcases x with ⟨a0,k0,s0,t0,m0,h0,e0⟩
  rcases y with ⟨a1,k1,s1,t1,m1,h1,e1⟩
  change a0=a1 at ha
  change k0=k1 at hk
  change s0=s1 at hs
  change t0=t1 at ht
  change m0=m1 at hm
  subst a1
  subst k1
  subst s1
  subst t1
  subst m1
  rfl

theorem QRRawPairKey2039.spec_raw (p:QRRawPairKey2039) (h:p.valid):
    (p.spec h).raw=p:=rfl

variable {a b r k u:ℕ} (L:QRLayout2039 a b r k u)
def qrLayoutPairKey2039 (i j:QRBlock k u):QRRawPairKey2039:=
  ⟨a,k,qrBlockShape2039 L i,qrBlockShape2039 L j,decide (i=j)⟩

theorem qrLayoutPairSpec_raw2039 (hk:2≤k)
    (hf:∀i,0<L.width i-qrMarked2039 i) (i j:QRBlock k u):
    (qrLayoutPairSpec2039 L hk hf i j).raw=qrLayoutPairKey2039 L i j:=rfl

/-- Each physical instance from a literal block layout receives the
    exact matching local witness, never from equality of mere ranks. -/
theorem qrLayoutDispatchLocal2039 (hk:2≤k)
    (hf:∀i,0<L.width i-qrMarked2039 i)
    (bank:List QRRawPairKey2039)
    (cover:∀ i j,qrLayoutPairKey2039 L i j∈bank)
    (proof:∀ p, p∈bank→∃ h:p.valid,QRLocalWitness2039 (p.spec h)):
    ∀ i j,QRLocalWitness2039 (qrLayoutPairSpec2039 L hk hf i j) := by
  intro i j
  obtain ⟨h,hw⟩:=proof _ (cover i j)
  have eq:(qrLayoutPairKey2039 L i j).spec h=qrLayoutPairSpec2039 L hk hf i j:=by
    apply QRPairSpec2039.raw_inj
    rw [QRRawPairKey2039.spec_raw,qrLayoutPairSpec_raw2039]
  rw [eq] at hw
  exact hw

#print axioms QRPairSpec2039.raw_inj
#print axioms qrLayoutDispatchLocal2039
end
end RectangularH3.FAOriginalQR2039
