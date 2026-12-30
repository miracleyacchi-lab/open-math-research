import FAV24ScalarPacketTableV22039
import FAV24ScalarPacketTotals2039
open scoped BigOperators

namespace RectangularH3.FA2039S.ScalarPacketTable2039
namespace OwnerData
variable {a b r : ℕ} (D : OwnerData a b r)

/-- Aggregate original packet counts by per-weight sums, not through
dependent lists of all actual positions. This is a faster executable
sufficient seat test, proved sound below, no rank or FA membership. -/
def sendBMass (h : D.Group) : ℕ :=
  FAHall2039.selectedWeight34 (D.d h.1) (D.d h.1) (D.k h.1 h.2) 0 (D.bits h.1 h.2)+
  FAHall2039.selectedWeight34 (D.d h.1) (D.q h.1 h.2) (D.q h.1 h.2)
    (D.d h.1) (D.bits h.1 h.2)
def sentMass (g : Fin a) (h : D.Group) : ℕ :=
  (if D.sendA h.1 h.2=g then D.d h.1*D.groupSize h-D.sendBMass h else 0)+
  (if D.sendB h.1 h.2=g then D.sendBMass h else 0)
def reserveMass (g : Fin a) (h : D.Group) : ℕ :=
  if D.sentMass g h>0 then D.groupSize h else 0

/-- A stronger, efficient numerical cap uses d of each active packet;
all existing compact conservative Hall rows were independently
replayed with exactly this choice. -/
def fastSeatsOK (c : ℕ) (maxArm : Fin a→ℕ) : Prop :=
  ∀g:Fin a,
    D.M g+D.M (prev g)≤c ∧
    (∀i,D.K g≤D.M i) ∧
    (∀h:D.Group,0<D.sentMass g h→
      D.groupSize h≤D.ell c g ∧ D.d h.1≤maxArm g) ∧
    ((∑h:D.Group,(D.reserveMass g h+D.sentMass g h))+
      (D.ell c g-1)*maxArm g≤D.K g*D.ell c g) ∧
    (D.K g*D.ell c g≤r-D.M g-D.M (prev g)+∑h:D.Group,D.sentMass g h)

instance (c : ℕ) (maxArm : Fin a→ℕ) : Decidable (D.fastSeatsOK c maxArm) := by
  unfold fastSeatsOK
  infer_instance

theorem sendBMass_eq (ok : D.ownerOK) (h : D.Group) :
    ∑u:Fin (D.groupSize h),D.sendBCount h u=D.sendBMass h :=
  packetSendB_total _ _ _ _
    (le_trans (Nat.le_succ _) (ok.2.2.2.1 h.1 h.2))
    (ok.2.2.2.2.1 h.1 h.2)

theorem sendBCount_le (ok : D.ownerOK) (h : D.Group) (u : Fin (D.groupSize h)) :
    D.sendBCount h u≤D.d h.1 :=
  packetSendB_cap _ _ _ _ (ok.2.2.2.2.1 h.1 h.2) u

theorem armsCap (ok : D.ownerOK) (g : Fin a) (h : D.Group) (u : Fin (D.groupSize h)) :
    D.arms g h u≤D.d h.1 := by
  have hB := D.sendBCount_le ok h u
  unfold arms
  split <;> split <;> omega

theorem sentMass_eq (ok : D.ownerOK) (g : Fin a) (h : D.Group) :
    ∑u:Fin (D.groupSize h),D.arms g h u=D.sentMass g h := by
  have hB:=D.sendBMass_eq ok h
  have hAB := packetSendAB_total (D.k h.1 h.2) (D.q h.1 h.2) (D.d h.1)
    (D.bits h.1 h.2) (ok.2.2.2.2.1 h.1 h.2)
  change (∑u:Fin (D.groupSize h),(D.d h.1-D.sendBCount h u))+
      (∑u:Fin (D.groupSize h),D.sendBCount h u)=D.d h.1*D.groupSize h at hAB
  have hA : (∑u:Fin (D.groupSize h),(D.d h.1-D.sendBCount h u))=
      D.d h.1*D.groupSize h-D.sendBMass h := by omega
  unfold arms sentMass
  rw [Finset.sum_add_distrib]
  by_cases ha:D.sendA h.1 h.2=g <;> by_cases hb:D.sendB h.1 h.2=g
  all_goals simp only [ha,hb,if_true,if_false,Finset.sum_const_zero,hA,hB]

theorem active_mass (ok : D.ownerOK) (g : Fin a) (h : D.Group) :
    D.active g h=true ↔ 0<D.sentMass g h := by
  rw [←D.sentMass_eq ok]
  constructor
  · intro ha
    obtain ⟨u,hu⟩ := of_decide_eq_true ha
    exact lt_of_lt_of_le hu (Finset.single_le_sum (fun v _=>Nat.zero_le _) (Finset.mem_univ u))
  · intro hs
    apply decide_eq_true
    by_contra hnone
    have hz : ∀u:Fin (D.groupSize h),D.arms g h u=0 := by
      intro u
      have hn : ¬0<D.arms g h u := fun p=>hnone ⟨u,p⟩
      omega
    rw [show (∑u:Fin (D.groupSize h),D.arms g h u)=0 by
      apply Finset.sum_eq_zero
      exact fun u _=>hz u] at hs
    omega

private theorem subtypeSumIte2039 {X : Type*} [Fintype X] (p : X→Bool) (f : X→ℕ) :
    (∑x:{x:X//p x=true},f x.val)=∑x:X,if p x then f x else 0 := by
  classical
  let A : Finset X := Finset.univ.image (fun x:{x:X//p x=true}=>x.val)
  have read : A=Finset.univ.filter (fun x=>p x=true) := by
    ext x
    simp only [A,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_filter]
    constructor
    · rintro ⟨y,rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  calc
    _ = ∑x∈A,f x := by
      symm
      unfold A
      rw [Finset.sum_image]
      intro x _ y _ eq
      exact Subtype.ext eq
    _ = _ := by rw [read,Finset.sum_filter]

theorem fastSeats_sound (ok : D.ownerOK) (c : ℕ) (maxArm : Fin a→ℕ)
    (h : D.fastSeatsOK c maxArm) : D.seatsOK c maxArm := by
  classical
  intro g
  obtain ⟨fixed,sizes,fit,paid,enough⟩ := h g
  have activeFit (u:D.Active g) : D.groupSize u.val≤D.ell c g ∧ D.d u.val.1≤maxArm g :=
    fit u.val ((D.active_mass ok g u.val).mp u.2)
  have hSent : (∑u:D.Active g,∑v,D.arms g u.val v)=∑u:D.Group,D.sentMass g u := by
    calc
      _ = ∑u:D.Active g,D.sentMass g u.val := by
        apply Finset.sum_congr rfl
        intro u _
        exact D.sentMass_eq ok g u.val
      _ = _ := by
        rw [subtypeSumIte2039 (D.active g)]
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu:D.active g u=true
        · simp [hu]
        · have hz : D.sentMass g u=0 := by
            have notPos : ¬0<D.sentMass g u := fun q=>hu ((D.active_mass ok g u).mpr q)
            omega
          simp [hu,hz]
  have hMass : (∑u:D.Active g,∑v,(1+D.arms g u.val v))=
      ∑u:D.Group,(D.reserveMass g u+D.sentMass g u) := by
    calc
      _ = ∑u:D.Active g,(D.groupSize u.val+D.sentMass g u.val) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_add_distrib,D.sentMass_eq ok]
        simp
      _ = _ := by
        rw [subtypeSumIte2039 (D.active g) (fun u=>D.groupSize u+D.sentMass g u)]
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu:D.active g u=true
        · have hp:= (D.active_mass ok g u).mp hu
          simp [hu,reserveMass,hp]
        · have hz : D.sentMass g u=0 := by
            have notPos : ¬0<D.sentMass g u := fun q=>hu ((D.active_mass ok g u).mpr q)
            omega
          simp [hu,reserveMass,hz]
  refine ⟨fixed,sizes,fun u=>(activeFit u).1,
    (fun u v=>le_trans (D.armsCap ok g u.val v) (activeFit u).2),?_,?_⟩
  · rw [hMass]
    exact paid
  · rw [hSent]
    exact enough

end OwnerData

/-- Fast scalar row validation retains precisely the same literal
owner data, substituting the proved sufficient aggregate seat gate. -/
def Row.fastValid (T : Array Donor) (F : Row) : Prop :=
  F.ownerIndex.size=F.a ∧ F.maxArm.size=F.a ∧
  (∀i:Fin F.a,F.ownerIndex[i.val]!<T.size ∧ (F.donor T i).q≤(F.donor T i).p) ∧
  (F.raw T).ownerOK ∧ (F.raw T).fastSeatsOK F.c (fun g=>F.maxArm[g.val]!)
instance (T : Array Donor) (F : Row) : Decidable (F.fastValid T) := by
  unfold Row.fastValid
  infer_instance
theorem Row.fastValid_sound (T : Array Donor) (F : Row) (h : F.fastValid T) :
    F.valid T := by
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨a,b,c,d,(F.raw T).fastSeats_sound d _ _ e⟩

#print axioms OwnerData.fastSeats_sound
#print axioms Row.fastValid_sound
end RectangularH3.FA2039S.ScalarPacketTable2039
