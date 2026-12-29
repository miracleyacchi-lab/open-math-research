import Physical681
namespace RectangularH3.Upper.Ridge
open Move Backwards107 CrossRange V24U2
set_option Elab.async false
set_option maxHeartbeats 160000000
set_option maxRecDepth 250000
set_option exponentiation.threshold 32000000

instance (l c e k : ℕ) : Decidable (smallWidth671 l c e k) := by
  unfold smallWidth671;dsimp only;infer_instance

def scan682 (x : Record655) : Bool :=
  let l := L x.a x.b
  let k := x.j+1
  let e := deficit x.a x.b x.c
  let r := expected x.a x.b x.c
  decide (smallWidth671 l x.c e k) ||
    (List.range (2*k-3+1)).all fun w=>decide (twoTests e x.c r w (k*(l-w-(k-1))))

theorem checked682 : Table680.table.all scan682=true := by decide +kernel

theorem short682 (x : Record655) (hx : x∈Table680.table) :
    short674 (L x.a x.b) (deficit x.a x.b x.c) x.c (expected x.a x.b x.c) (x.j+1) := by
  have z:=List.all_eq_true.mp checked682 x hx
  obtain ⟨ha,ab,lo,big,kk,_⟩:=Table680.checked x hx
  have ll : L x.a x.b+2=x.a+x.b := by unfold L;omega
  have eq : expected x.a x.b x.c+deficit x.a x.b x.c=x.a*x.b := by unfold deficit at *;omega
  have price : x.c*deficit x.a x.b x.c≤expected x.a x.b x.c*L x.a x.b := by
    nlinarith only [(rawVolume (by omega) ab lo.le).1,congrArg (fun i=>x.c*i) eq]
  unfold scan682 at z
  dsimp only at z
  rcases Bool.or_eq_true_iff.mp z with s|s
  · exact short676 (by omega) (by omega) lo price (by omega) (of_decide_eq_true s)
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp s w (List.mem_range.mpr (by omega)))

/-- Only the numerical conclusions of the old U2Wide29.gridCuts argument.
   For w below k−1+a−1 it only gives the B₂ estimate. -/
def old682 (a l e c r j w p : ℕ) : Prop :=
  let D:=1+r*w-c*p
  w≤l ∧ w≤p ∧ p≤e ∧
  D+(j+1)*(l-w)*(p-w)≤p*(e-p)+(j+1)*j*(p-w) ∧
  (j+(a-1)≤w → D+(p-w)*(l-w)≤w*(e-p) ∧ D+(j+1)*(l-w)*(p-w)≤p*(e-p))

theorem middle682 (x : Record655) (hx : x∈Table680.table) {w p : ℕ}
    (old : old682 x.a (L x.a x.b) (deficit x.a x.b x.c) x.c (expected x.a x.b x.c) x.j w p) :
    2*x.j≤w ∧ w<x.j+(x.a-1) := by
  obtain ⟨ha,ab,lo,big,kk,cheap,_,ticket,v⟩:=Table680.checked x hx
  have ll : L x.a x.b+2=x.a+x.b := by unfold L;omega
  have eq : expected x.a x.b x.c+deficit x.a x.b x.c=x.a*x.b := by unfold deficit at *;omega
  have price : x.c*deficit x.a x.b x.c≤expected x.a x.b x.c*L x.a x.b := by
    nlinarith only [(rawVolume (by omega) ab lo.le).1,congrArg (fun i=>x.c*i) eq]
  unfold test678 at v
  dsimp only at v
  obtain ⟨ht,room,_,hb,ha',hc,h98,_⟩ := v
  obtain ⟨hw,hp,pe,weak,mix⟩:=old
  have lower : 2*x.j≤w := by
    by_contra! bad
    have test := (exactTwo (by omega : 0<x.c) (hp.trans pe)).mp
      (short682 x hx w (by omega)) p hp pe
    have jl : x.j+1<x.a := ticket.2.1
    have cost : (x.j+1)*(L x.a x.b-w-x.j)*(p-w)+(x.j+1)*x.j*(p-w)=
        (x.j+1)*(L x.a x.b-w)*(p-w) := by
      rw [←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel (by omega)]
    rw [Nat.add_sub_cancel] at test
    omega
  refine ⟨lower,?_⟩
  by_contra! bad
  obtain ⟨z,y⟩:=mix bad
  have bound := restrict673 (k:=x.j+1) (t:=x.j+1) (D:=1+expected x.a x.b x.c*w-x.c*p)
    (by omega) (by omega) lo price hw hp pe (by omega) le_rfl ha' hb hc h98
    (by omega) (fun _=>z) (y.trans (Nat.le_add_right _ _))
  omega
/-- A numerical old record can survive strictly inside the missing interval.
    No claim of realizability as subspaces is made. -/
theorem boundary682 :
    ready679 48 48 289 7 ∧ old682 48 94 565 289 1739 7 43 243 ∧
    2*7≤(43:ℕ) ∧ 43<7+(48-1) ∧ ¬profile678 94 565 289 1739 8 := by
  refine ⟨paidInputs679.1,?_,by decide,by decide,(supply679 paidInputs679.1).2⟩
  unfold old682
  dsimp only
  decide +kernel
#print axioms boundary682
#print axioms checked682
#print axioms short682
#print axioms middle682
end RectangularH3.Upper.Ridge
