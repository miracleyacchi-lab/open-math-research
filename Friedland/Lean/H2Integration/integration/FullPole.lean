import Separate
namespace ResearchVerification.Friedland.RectH2.FourierPoles
open PoleCompression WeightedMoments ActualGenericCompletion
noncomputable section
set_option maxHeartbeats 1500000

/-- The degree budget uses one more than the integer quotient.
This also works when a divides g. -/
theorem density {a g u d : ℕ} (ha : 0<a) (hag : a≤g) (hu : 0<u) (hud : u≤d) :
    ∃ m : ℕ, a*m ≤ g*2 ∧
      FourierMatching.realized g d u a m (min (u*g) (d*a)) := by
  let m := g/a+1
  have he := Nat.div_add_mod g a
  have hb := Nat.mod_lt g ha
  have h₁ : g ≤ m*a := by unfold m; rw [mul_comm, Nat.mul_add,mul_one];omega
  have h₂ : a*m ≤ g*2 := by unfold m; rw [Nat.mul_add,mul_one];omega
  refine ⟨m,h₂,FourierMatching.full_rank hu hud ha hag ?_⟩
  rcases le_total (u*g) (d*a) with h|h
  · left
    refine ⟨h,?_⟩
    have : (g:ℤ) ≤ (m:ℤ)*a := by exact_mod_cast h₁
    omega
  · right
    refine ⟨h,?_⟩
    have h₃ : d ≤ m*u := by
      apply le_of_mul_le_mul_right _ ha
      calc
        d*a ≤ u*g := h
        _ ≤ u*(m*a) := Nat.mul_le_mul_left u h₁
        _ = m*u*a := by ring
    have : (d:ℤ) ≤ (m:ℤ)*u := by exact_mod_cast h₃
    omega

theorem slots {a g u d : ℕ} (ha : 0<a) (hag : a≤g) (hu : 0<u) (hud : u≤d)
    (hcap : a*d ≤ g*u+(4*u+d)) : JointWitness.SlotData a g u d := by
  obtain ⟨m,hm,z,μ,v,E,H,hi,_,hz,_,_,_,_,_,hr⟩ := density ha hag hu hud
  have hn (l) : z l ≠ 0 := by
    intro h
    have he := hz l
    rw [h,zero_pow (by omega : d≠0)] at he
    exact zero_ne_one he
  obtain ⟨w,hw,hwn,hwz⟩ :=
    JointEvaluationChart.extend_nodes (J:=Fin (m+1)) z hi hn
  let lam := fun i => w (.inr i)
  have hli : Function.Injective lam := fun _ _ e => Sum.inr.inj (hw e)
  have hln : ∀ i,lam i ≠ 0 := fun i => hwn (.inr i)
  have hd (l i) : z l ≠ lam i := by
    intro h
    exact Sum.inl_ne_inr (hw ((hwz l).trans h))
  obtain ⟨C,beta,hzrank⟩ := at_zero z μ v E H lam hli hln hn hd
  obtain ⟨x,hx,hx0,hxp,hsep⟩ := separate C lam z beta hln hi hn hd
  obtain ⟨p,hreg,hnodes⟩ := simultaneous x z beta lam hx hx0 hxp
  let L : Fin (m+1) → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ :=
    fun i j s => Sum.elim (C i j) (fun _ => 0) s.1
  have he : actualMatrix (B:=Fin u) (D:=Fin d) L lam p = chart C lam z beta x := by
    ext r c
    simp only [actualMatrix,rectMatrix,Matrix.of_apply,hnodes]
    rfl
  refine ⟨m+1,lam,hli,hln,L,by omega,by omega,by simpa using hm,p,hreg,?_⟩
  have hh := projected_dimension (B:=Fin u) (D:=Fin d) L lam p
  rw [he,Fintype.card_fin,Fintype.card_fin] at hh
  rw [hr,Nat.mul_comm u g,Nat.mul_comm d a] at hzrank
  rw [← nullity,PoleCompression.nodes]
  omega
#print axioms density
#print axioms slots
end
end ResearchVerification.Friedland.RectH2.FourierPoles
