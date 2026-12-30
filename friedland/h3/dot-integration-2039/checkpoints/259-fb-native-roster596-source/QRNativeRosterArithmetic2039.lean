import QRNativeCycleSummedArithmeticV3_2039

/- SOURCE ONLY. Pure scalar keys and Boolean gates for the frozen QR596
   planning ledger. No assertion of true residual membership or geometry.
   The literal original seven guards are consumed in the separate bridge;
   numerical endpoint expression below is checked against actual 0225. -/
namespace FAHall2039
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

structure QRNativeRosterKey2039 where
  a : Nat
  b : Nat
  c : Nat
  r : Nat
  t : Nat
  k : Nat
  deriving DecidableEq

abbrev QRNativeKeyBounds2039 (z : QRNativeRosterKey2039) : Prop :=
  let a:=z.a;let b:=z.b;let c:=z.c;let r:=z.r;let t:=z.t;let k:=z.k
  let l:=a+b-2;let E:=a*b-r
  13≤a ∧ a≤24 ∧ a≤b ∧ b≤64 ∧ 0<r ∧ r≤931 ∧ r≤a*b ∧
  c≤r ∧ a≤r ∧ b≤r ∧ a*b<2*r ∧ 3*b<E ∧
  c=min ((a-1)*(b-1)-1) (r*l/E) ∧
  max (b+1) ((r-1)*l/(E+1)+1)≤c ∧
  2≤t ∧ t≤a ∧ t≤b ∧ t≤r ∧ 2*(t-1)≤a-1 ∧
  t≤k ∧ k≤a ∧ k≤b ∧ 2*k-3+(k-1)≤l ∧
  l≤E ∧ E≤t*(l-t+1) ∧ t+2≤a+b ∧ E+(t+1)≤r ∧
  E≤r ∧ c*E≤r*l ∧ 0<E ∧ l+5≤c

def qrNativeMinimalOK2039 (z : QRNativeRosterKey2039) : Bool :=
  (List.range z.t).all fun j=>decide (j=0 ∨ j*(z.a+z.b-2-j+1)<z.a*z.b-z.r)

def qrNativeKeyScan2039 (z : QRNativeRosterKey2039) : Bool :=
  qrNativeCycleSummedScan2039 z.b (z.a+z.b-2) (z.a*z.b-z.r) z.c z.r z.t z.k

def qrNativeKeyOK2039 (z : QRNativeRosterKey2039) : Bool :=
  decide (QRNativeKeyBounds2039 z) && (qrNativeMinimalOK2039 z && qrNativeKeyScan2039 z)

theorem qrNativeKeyOK_sound2039 {z : QRNativeRosterKey2039}
    (ok : qrNativeKeyOK2039 z=true) :
    QRNativeKeyBounds2039 z ∧
      (∀j,0<j→j<z.t→j*(z.a+z.b-2-j+1)<z.a*z.b-z.r) ∧
      qrNativeCycleSummedScan2039 z.b (z.a+z.b-2) (z.a*z.b-z.r) z.c z.r z.t z.k=true := by
  unfold qrNativeKeyOK2039 at ok
  obtain ⟨bounds,rest⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨minimum,scan⟩:=Bool.and_eq_true_iff.mp rest
  refine ⟨of_decide_eq_true bounds,?_,scan⟩
  intro j hj0 hjt
  have h:=List.all_eq_true.mp minimum j (List.mem_range.mpr hjt)
  rcases of_decide_eq_true h with h0|hi
  · omega
  · exact hi

def qrNativeRosterHit2039 (rows : List QRNativeRosterKey2039) (a b r : Nat) : Bool :=
  rows.any fun z=>decide (z.a=a ∧ z.b=b ∧ z.r=r)

/-- Hit soundness needs a real checked gate for every supplied key. It says
    nothing about rows not in the roster, or whether a row satisfies the
    original seven guards. -/
theorem qrNativeRosterHit_witness2039 {rows : List QRNativeRosterKey2039} {a b r : Nat}
    (checked : rows.all qrNativeKeyOK2039=true)
    (hit : qrNativeRosterHit2039 rows a b r=true) :
    ∃z∈rows,z.a=a ∧ z.b=b ∧ z.r=r ∧ qrNativeKeyOK2039 z=true := by
  obtain ⟨z,hz,h⟩:=List.any_eq_true.mp hit
  obtain ⟨ha,hb,hr⟩:=of_decide_eq_true h
  exact ⟨z,hz,ha,hb,hr,List.all_eq_true.mp checked z hz⟩

/-- Check small chunks independently; no repeated global scanner proof. -/
theorem qrNativeRosterAll_of_chunks2039 (chunks : List (List QRNativeRosterKey2039))
    (checked : chunks.all (fun xs=>xs.all qrNativeKeyOK2039)=true) :
    chunks.flatten.all qrNativeKeyOK2039=true := by
  apply List.all_eq_true.mpr
  intro z hz
  obtain ⟨xs,hxs,hz'⟩:=List.mem_flatten.mp hz
  exact List.all_eq_true.mp (List.all_eq_true.mp checked xs hxs) z hz'

#print axioms qrNativeKeyOK_sound2039
#print axioms qrNativeRosterHit_witness2039
#print axioms qrNativeRosterAll_of_chunks2039
end FAHall2039
