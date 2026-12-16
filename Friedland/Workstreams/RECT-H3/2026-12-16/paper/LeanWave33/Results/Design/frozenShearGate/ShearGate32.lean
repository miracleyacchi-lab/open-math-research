import ShearTwo32
import SingleGate30

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

theorem shared {a b c r q p : ℕ} (hab : a≤b) (hc : c≠1)
    (ha : a<q) (hb : q≤b) (hmax : 2*q≤3*a) (hs : 3≤2*a-q) (hmod : q%3=0)
    (hp : 3≤p) (hpa : p≤a)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hpair : 2*(a*b)≤2*r+p*L a b)
    (hm : minPairPlanes c*p+maxTriplePlanes c*q≤r) : GridSpan a b c r := by
  classical
  let s := 2*a-q
  let d := q-a
  have hq : q=s+2*d := by unfold s d;omega
  have hA : a=s+d := by unfold s d;omega
  let u := minPairPlanes c
  let v := maxTriplePlanes c
  have hcv : c=2*u+3*v := by
    unfold u v maxTriplePlanes minPairPlanes
    split <;> omega
  obtain ⟨P,fp,mark,hP,hF⟩ := Hetero.pair_local hp hpa hab hpair
  let : Fintype P := fp
  have hM : u*Fintype.card P+v*Fintype.card (Owner s d)≤r := by
    rw [hP,card_owner,←hq]
    exact hm
  have hG := Hetero.join_mix hM mark (dir (s:=s) (d:=d)) hF
    (complete_local hs (by unfold d s;omega : d≤s) (by rw [←hq];exact hmod)
      hA (by rw [←hq];exact hb) (by rw [←hq];exact hcost))
  rw [hcv]
  simpa only [Fintype.card_bool,Fintype.card_fin,Nat.mul_comm u 2,Nat.mul_comm v 3] using hG

theorem head_grid {a b c r q : ℕ} (hab : a≤b) (hc : c≠1)
    (ha : a<q) (hb : q≤b) (hmax : 2*q≤3*a) (hs : 3≤2*a-q) (hmod : q%3=0)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r) : GridSpan a b c r := by
  let p := 2*q/3
  have hp : 3*p=2*q := by unfold p;omega
  have hpair : 2*(a*b)≤2*r+p*L a b := by
    have eq : 3*(p*L a b)=2*(q*L a b) := by rw [←Nat.mul_assoc,hp,Nat.mul_assoc]
    omega
  let u := minPairPlanes c
  let v := maxTriplePlanes c
  have hcv : c=2*u+3*v := by
    unfold u v maxTriplePlanes minPairPlanes
    split <;> omega
  have hbgt : 3*(u*p+v*q)=c*q := by
    calc
      _ = u*(3*p)+3*v*q := by ring
      _ = _ := by rw [hp,hcv];ring
  apply shared hab hc ha hb hmax hs hmod (by omega : 3≤p) (by omega) hcost hpair
  change u*p+v*q≤r
  omega

def cap32 (a b c r : ℕ) :=
  min b (min (3*a/2) (min (2*a-3) (3*r/c)))

def best32 (a b c r : ℕ) := (cap32 a b c r)/3*3

def Gate32 (a b c r : ℕ) : Prop :=
  let q := best32 a b c r
  a≤b ∧ 2≤c ∧ a<q ∧ 3*(a*b)≤3*r+q*L a b

instance (a b c r : ℕ) : Decidable (Gate32 a b c r) := by unfold Gate32; infer_instance

theorem gate_iff32 {a b c r : ℕ} :
    Gate32 a b c r ↔ a≤b ∧ 2≤c ∧ ∃ q, a<q ∧ q≤b ∧ 2*q≤3*a ∧
      3≤2*a-q ∧ q%3=0 ∧ 3*(a*b)≤3*r+q*L a b ∧ c*q≤3*r := by
  constructor
  · rintro ⟨hab,hc,ha,hcost⟩
    let q := best32 a b c r
    have hq : q≤cap32 a b c r := by unfold q best32;omega
    have hmod : q%3=0 := by unfold q best32;omega
    unfold cap32 at hq
    change a<q at ha
    refine ⟨hab,hc,q,ha,by omega,by omega,by omega,hmod,hcost,?_⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0<c)).mp (by omega)
  · rintro ⟨hab,hc,q,ha,hb,hmax,hs,hmod,hcost,hm⟩
    have hh : q≤3*r/c := (Nat.le_div_iff_mul_le (by omega : 0<c)).mpr (by rwa [Nat.mul_comm])
    have hcap : q≤cap32 a b c r := by unfold cap32;omega
    have hi : q≤best32 a b c r := by unfold best32;omega
    exact ⟨hab,hc,ha.trans_le hi,hcost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)⟩

theorem gate_grid32 {a b c r : ℕ} (h : Gate32 a b c r) : GridSpan a b c r := by
  obtain ⟨hab,hc,q,ha,hb,hmax,hs,hmod,hcost,hm⟩ := gate_iff32.mp h
  exact head_grid hab (by omega) ha hb hmax hs hmod hcost hm

#print axioms shared
#print axioms head_grid
#print axioms gate_iff32
#print axioms gate_grid32
end RectangularH3.ShortPencil.Steiner.Directed.Shear
