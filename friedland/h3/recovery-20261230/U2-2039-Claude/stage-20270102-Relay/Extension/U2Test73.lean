import U2Exact73
namespace RectangularH3.U2Jan.Exact73
open Boundary CentralPlan CentralCycle CentralRate CentralColumns CentralDirect Distribution
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 48000
variable {a b t z m D : ℕ} {T : Table}

def row (T : Table) (a m D z i : ℕ) := decide (
  m≤T.M i ∧ T.M i≤m+1 ∧ D≤T.d i ∧ T.d i≤D+2 ∧ T.prev i<a ∧
  T.N i+T.M i*T.d i+T.C (T.prev i)=T.K i*T.l i+T.sigma i+T.C i ∧
  2≤T.d i ∧ T.C i+z≤T.M i*T.d i ∧
  p T z i+e T z i+q T z (T.prev i)+e T z (T.prev i)+T.sigma i+T.l i≤T.N i ∧
  askA T z i≤T.K i ∧ askB T z (T.prev i)≤T.K i)

def part (T : Table) (D z i g u : ℕ) := decide (
  T.l g≤u ∧ u≤T.K g ∧ u+2*(D+2+1)≤(u-T.d i)*T.l g ∧
  (T.K g-(u-T.d i))*T.l g+T.l g ≤ basic T z g + other T z g)

def test (T : Table) (a m D z : ℕ) := decide (
  5≤a ∧ a≤8 ∧ 1≤D ∧ 3*(D+2)+2≤m ∧
  ∀ i : Fin a, row T a m D z i=true ∧
    ∀ g : Fin a, T.d i+6≤T.l g ∧ part T D z i g (p T z i)=true ∧ part T D z i g (q T z i)=true)

theorem unpack (h : test T a m D z=true) :
    3*(D+2)+2≤m ∧ Shape T a m D ∧ Reduced T a m D z ∧ Direct T a z := by
  unfold test at h
  obtain ⟨ha,hb,hd,cap,t⟩ := of_decide_eq_true h
  unfold row at t
  have source (i : ℕ) (hi : i<a) := of_decide_eq_true (t ⟨i,hi⟩).1
  have sh : Shape T a m D := by
    refine ⟨⟨ha,hb⟩,?_,?_,?_⟩
    · intro i hi
      obtain ⟨l,r,d,e,_⟩ := source i hi
      exact ⟨l,r,d,e⟩
    · intro i hi; exact (source i hi).2.2.2.2.1
    intro i hi; exact (source i hi).2.2.2.2.2.1
  have pair (i g u : ℕ) (hi : i<a) (hg : g<a) (hu : u=p T z i ∨ u=q T z i) :
      part T D z i g u=true := by
    have s := (t ⟨i,hi⟩).2 ⟨g,hg⟩
    rcases hu with rfl|rfl
    · exact s.2.1
    exact s.2.2
  have red : Reduced T a m D z := by
    refine ⟨hd,by omega,?_⟩
    intro i hi
    obtain ⟨_,_,_,_,_,_,d,c,_⟩ := source i hi
    refine ⟨d,c,?_⟩
    intro g hg
    obtain ⟨_,_,_,_,_,_,_,_,n,_⟩ := source g hg
    refine ⟨((t ⟨i,hi⟩).2 ⟨g,hg⟩).1,n,?_⟩
    intro u hu
    have pa := pair i g u hi hg hu
    unfold part at pa
    obtain ⟨l,r,c,_⟩ := of_decide_eq_true pa
    exact ⟨l,r,c⟩
  refine ⟨cap,sh,red,?_⟩
  intro g hg
  have len := ((t ⟨g,hg⟩).2 ⟨g,hg⟩).1
  obtain ⟨_,_,_,_,_,_,_,_,n,u,v⟩ := source g hg
  dsimp only at len n u v
  constructor
  · have count := (fullCount sh (supply red) hg).1
    change basic T z g + other T z g + askA T z g + askB T z (T.prev g) + delta T z g =
      T.K g*T.l g at count
    unfold delta at count
    exact three (by omega) u v (by omega)
  intro i hi y hy x hx
  have pa := pair i g y hi hg hy
  unfold part at pa
  have r := (of_decide_eq_true pa).2.2.2
  exact full (by omega) ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hx _)) _).trans r)

def checkAt (a b t z : ℕ) :=
  let m := mass a b t
  decide (m+1≤b ∧ b≤2*m ∧ 2*m+2≤a+b-2+t) && test (instanceTable a b t) a m (2*m-b) z

theorem sound (h : checkAt a b t z=true) : Goal a b t := by
  obtain ⟨a0,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨cap,sh,ch,dr⟩ := unpack h
  exact grid_all (z:=z) ⟨⟨sh.order.1,sh.order.2,of_decide_eq_true a0⟩,cap,sh,ch,dr⟩

#print axioms unpack
#print axioms sound
end RectangularH3.U2Jan.Exact73
