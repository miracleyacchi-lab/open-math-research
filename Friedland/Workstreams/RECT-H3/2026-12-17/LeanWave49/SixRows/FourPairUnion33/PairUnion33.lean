import PairSurface32
import PairMoving32

/-! Openness of each of the three middle-factor restrictions under
the fixed-gauge constraint. Their source dimensions need not match. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins.Shape.Opposite.Asym

section
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W]

theorem along_any (F G : V →ₗ[ℂ] W) (L : ℂ → V →ₗ[ℂ] W) (w : ℂ)
    (h : ∀ v,F v+w • ((G-F) v)=0 → v=0)
    (hl : ∀ e v,L e v=F v+e • ((G-F) v)) :
    Contact.Generic (fun e : Unit → ℂ => ∀ v, L (e ()) v=0 → v=0) := by
  classical
  let d := (Module.finBasis ℂ V).equivFun
  have ha := along (F.comp d.symm.toLinearMap) ((G-F).comp d.symm.toLinearMap) w
    (fun x hx => d.symm.injective ((h _ hx).trans (map_zero d.symm).symm))
  refine ha.mono ?_
  intro e he v hv
  apply d.injective
  rw [map_zero]
  apply he
  rw [hl] at hv
  simpa using hv
end

variable {J S K P C : Type*} [AddCommGroup C] [Module ℂ C]
variable (π : Operator P) (τ : S → J) (t : J → ℂ) (T : K → ℂ)
    (Y : J ⊕ S → Middle P) (Z : J ⊕ S → C) (W : K → Middle P) (R : K → C)
    (p r w : ℕ)

theorem see_middle (d : Bool) (y y' : Middle P) (e : ℂ) (z : C) (f : Double P C) :
    see d (line e y y') z f=see d y z f+e*(see d y' z f-see d y z f) := by
  cases d <;> simp [line]

variable (Y' : J ⊕ S → Middle P) (W' : K → Middle P) (e : ℂ) (f : Double P C)
theorem hRow_middle : LinearMap.pi (hRow τ T (line e Y Y') Z (line e W W') R) f=
    LinearMap.pi (hRow τ T Y Z W R) f +
    e • ((LinearMap.pi (hRow τ T Y' Z W' R)-LinearMap.pi (hRow τ T Y Z W R)) f) := by
  funext r
  cases r <;> simp only [LinearMap.pi_apply,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    hRow,line_app,see_middle]; ring

theorem gRow_middle : LinearMap.pi (gRow τ t (line e Y Y') Z (line e W W') R) f=
    LinearMap.pi (gRow τ t Y Z W R) f +
    e • ((LinearMap.pi (gRow τ t Y' Z W' R)-LinearMap.pi (gRow τ t Y Z W R)) f) := by
  funext r
  cases r <;> simp only [LinearMap.pi_apply,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    gRow,line_app,see_middle] <;> ring

theorem hcert : DetectH τ t T Y Z W R p r ↔
    certified Sum.inl (t ∘ index τ) Y Z p r (LinearMap.fst ℂ _ _)
      (LinearMap.snd ℂ _ _) (LinearMap.pi (hRow τ T Y Z W R)) := by
  constructor
  · intro h f hf hm'
    have hs := (hRow_zero τ T Y Z W R f).mp hf
    exact Prod.ext_iff.mpr (h _ _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hm')
  · intro h U V hn hh ha hc hd
    exact Prod.ext_iff.mp (h (U,V) ((hRow_zero τ T Y Z W R (U,V)).mpr ⟨hn,hh,ha,hc⟩) hd)

theorem gcert : DetectG τ t T Y Z W R w ↔
    certified id T W R w 0 (LinearMap.snd ℂ _ _) 0 (LinearMap.pi (gRow τ t Y Z W R)) := by
  constructor
  · intro h f hf hm'
    have hs := (gRow_zero τ t Y Z W R f).mp hf
    exact Prod.ext_iff.mpr (h _ _ hs.1 hs.2.1 hs.2.2 hm')
  · intro h U V hn hh hs hd
    exact Prod.ext_iff.mp (h (U,V) ((gRow_zero τ t Y Z W R (U,V)).mpr ⟨hn,hh,hs⟩) hd)

def hFull := full π Sum.inl (t ∘ index τ) Y Z p r (LinearMap.fst ℂ _ _)
    (LinearMap.snd ℂ _ _) (LinearMap.pi (hRow τ T Y Z W R))

def gFull := full LinearMap.id id T W R w 0 (LinearMap.snd ℂ _ _) 0
    (LinearMap.pi (gRow τ t Y Z W R))

theorem hFull_line (v : Extra P C (J ⊕ S)) :
    hFull π τ t T (line e Y Y') Z (line e W W') R p r v=hFull π τ t T Y Z W R p r v+
    e • ((hFull π τ t T Y' Z W' R p r-hFull π τ t T Y Z W R p r) v) :=
  full_line π Sum.inl (t ∘ index τ) Y Z p r (LinearMap.fst ℂ _ _) (LinearMap.snd ℂ _ _)
    _ e Y' _ _ v (hRow_middle τ T Y Z W R Y' W' e v.1)

theorem gFull_line (v : Extra P C K) :
    gFull τ t T (line e Y Y') Z (line e W W') R w v=gFull τ t T Y Z W R w v+
    e • ((gFull τ t T Y' Z W' R w-gFull τ t T Y Z W R w) v) :=
  full_line LinearMap.id id T W R w 0 (LinearMap.snd ℂ _ _) 0
    _ e W' _ _ v (gRow_middle τ t Y Z W R Y' W' e v.1)

#print axioms along_any
#print axioms hcert
#print axioms gcert
#print axioms hFull_line
#print axioms gFull_line
end
end RectangularH3.Four.Jet

/-! Intersect two directional tests at unrelated middle and third
factor lists using an actual common erasure plane for the regular
labels. The partners are not constrained to this plane. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins.Shape.Opposite.Asym

variable {J S K P C : Type*} [AddCommGroup C] [Module ℂ C]
variable (π : Operator P) (τ : S → J) (t : J → ℂ) (T : K → ℂ)
    (Y : J ⊕ S → Middle P) (Z : J ⊕ S → C) (W : K → Middle P) (R : K → C)
    (p r w : ℕ)

def Total (w : K → Middle P) : Prop :=
  ∀ L : Trial P, (∀ j, L (w j)=0) → L=0

theorem Total.essential (hi : Function.Injective T) (h : Total W) :
    Essential LinearMap.id id T W := by
  intro i L _ hz
  exact h L (fun j => hz j ((ne_or_eq j i).imp hi.ne id))

theorem hiH (hi : Function.Injective t) (he : Deletable π (fun j => Y (.inl j)))
    (h : DetectH τ t T Y Z W R p r) : ∀ v,hFull π τ t T Y Z W R p r v=0 → v=0 :=
  intro_full π Sum.inl (t ∘ index τ) Y Z p r (LinearMap.fst ℂ _ _)
    (LinearMap.snd ℂ _ _) _ ((hcert _ _ _ _ _ _ _ _ _).mp h)
    (Deletable.essential π τ t hi Y he)

theorem hiG (hi : Function.Injective T) (he : Total W)
    (h : DetectG τ t T Y Z W R w) : ∀ v,gFull τ t T Y Z W R w v=0 → v=0 :=
  intro_full LinearMap.id id T W R w 0 (LinearMap.snd ℂ _ _) 0 _
    ((gcert _ _ _ _ _ _ _ _).mp h) (Total.essential T W hi he)

theorem outH (hp : ∀ x,π (π x)=π x) (hy : OnPlane π Sum.inl Y)
    (h : ∀ v,hFull π τ t T Y Z W R p r v=0 → v=0) : DetectH τ t T Y Z W R p r :=
  (hcert _ _ _ _ _ _ _ _ _).mpr
    (from_full π Sum.inl (t ∘ index τ) Y Z p r (LinearMap.fst ℂ _ _)
      (LinearMap.snd ℂ _ _) _ hp hy h)

theorem outG (h : ∀ v,gFull τ t T Y Z W R w v=0 → v=0) :
    DetectG τ t T Y Z W R w :=
  (gcert _ _ _ _ _ _ _ _).mpr
    (from_full LinearMap.id id T W R w 0 (LinearMap.snd ℂ _ _) 0 _
      (fun _ => rfl) (fun _ => rfl) h)

theorem plane_line (Y' : J ⊕ S → Middle P) (e : ℂ)
    (hy : OnPlane π Sum.inl Y) (hy' : OnPlane π Sum.inl Y') :
    OnPlane π Sum.inl (line e Y Y') := by
  intro j
  rw [line_app,line,map_add,map_smul,map_sub,hy j,hy' j]

variable [Fintype P] [Module.Finite ℂ C] [Fintype J] [Fintype S] [Fintype K]
    (Y' : J ⊕ S → Middle P) (Z' : J ⊕ S → C) (W' : K → Middle P) (R' : K → C)

theorem middle_meet (hp : ∀ x,π (π x)=π x) (hy : OnPlane π Sum.inl Y)
    (hy' : OnPlane π Sum.inl Y') (hit : Function.Injective t) (hiT : Function.Injective T)
    (he : Deletable π (fun j => Y (.inl j))) (hw : Total W')
    (hh : DetectH τ t T Y Z W R p r) (hg : DetectG τ t T Y' Z' W' R' w) :
    ∃ (X : J ⊕ S → Middle P) (A : K → Middle P), Erased (fun j => X (.inl j)) ∧
      DetectH τ t T X Z A R p r ∧ DetectG τ t T X Z' A R' w := by
  classical
  have ha := along_any (hFull π τ t T Y Z W R p r) (hFull π τ t T Y' Z W' R p r)
    (fun e => hFull π τ t T (line e Y Y') Z (line e W W') R p r) 0
    (by simpa using hiH π τ t T Y Z W R p r hit he hh) (hFull_line π τ t T Y Z W R p r Y' W')
  have hb := along_any (gFull τ t T Y Z' W R' w) (gFull τ t T Y' Z' W' R' w)
    (fun e => gFull τ t T (line e Y Y') Z' (line e W W') R' w) 1
    (by simpa using hiG τ t T Y' Z' W' R' w hiT hw hg) (gFull_line τ t T Y Z' W R' w Y' W')
  have hd := along_any (dell π (fun j => Y (.inl j))) (dell π (fun j => Y' (.inl j)))
    (fun e => dell π (fun j => line e Y Y' (.inl j))) 0
    (by simpa using (dell_iff _ _).mp he)
    (dell_line π (fun j => Y (.inl j)) (fun j => Y' (.inl j)))
  let _ : Infinite ℂ := Infinite.of_injective (fun d : ℕ => (d : ℂ)) Nat.cast_injective
  obtain ⟨e,⟨hu,hv⟩,hd'⟩ := ((ha.and hb).and hd).nonempty
  have hπ := plane_line π Y Y' (e ()) hy hy'
  exact ⟨line (e ()) Y Y',line (e ()) W W',
    Deletable.actual π _ hp hπ ((dell_iff _ _).mpr hd'),
    outH π τ t T _ Z _ R p r hp hπ hu,outG τ t T _ Z' _ R' w hv⟩

theorem common_lists (hp : ∀ x,π (π x)=π x) (hy : OnPlane π Sum.inl Y)
    (hy' : OnPlane π Sum.inl Y') (hit : Function.Injective t) (hiT : Function.Injective T)
    (he : Deletable π (fun j => Y (.inl j))) (hw : Total W')
    (hh : DetectH τ t T Y Z W R p r) (hg : DetectG τ t T Y' Z' W' R' w) :
    ∃ (X : J ⊕ S → Middle P) (A : K → Middle P) (B : J ⊕ S → C) (D : K → C),
      Erased (fun j => X (.inl j)) ∧ DetectH τ t T X B A D p r ∧ DetectG τ t T X B A D w := by
  obtain ⟨X,A,hu,h₀,h₁⟩ := middle_meet π τ t T Y Z W R p r w Y' Z' W' R'
    hp hy hy' hit hiT he hw hh hg
  obtain ⟨B,D,h₀',h₁'⟩ := third_meet τ t T X Z A R p r w Z' R' h₀ h₁
  exact ⟨X,A,B,D,hu,h₀',h₁'⟩

#print axioms Total.essential
#print axioms hiH
#print axioms hiG
#print axioms outH
#print axioms outG
#print axioms middle_meet
#print axioms common_lists
end
end RectangularH3.Four.Jet

/-! The two paired witnesses need not have the same middle or third
coordinates. Only slopes and the regular middle subspace are shared. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins Bins.Shape.Opposite.Asym
variable {b c k l m D δ : ℕ}

def Independent (b c m δ : ℕ) : Prop :=
  ∃ (π : Operator (Fin b)) (τ : Fin δ → Fin (m-δ)) (t : Fin (m-δ) → ℂ)
    (T : Fin (m+1) → ℂ) (p r w : ℕ),
    (∀ x,π (π x)=π x) ∧ Function.Injective τ ∧ Function.Injective t ∧ Function.Injective T ∧
    (∃ (Y : Fin (m-δ) ⊕ Fin δ → Fin b → ℂ) (Z : Fin (m-δ) ⊕ Fin δ → Fin c → ℂ)
       (W : Fin (m+1) → Fin b → ℂ) (R : Fin (m+1) → Fin c → ℂ),
       OnPlane π Sum.inl Y ∧ Deletable π (fun j => Y (.inl j)) ∧ DetectH τ t T Y Z W R p r) ∧
    (∃ (Y : Fin (m-δ) ⊕ Fin δ → Fin b → ℂ) (Z : Fin (m-δ) ⊕ Fin δ → Fin c → ℂ)
       (W : Fin (m+1) → Fin b → ℂ) (R : Fin (m+1) → Fin c → ℂ),
       OnPlane π Sum.inl Y ∧ Total W ∧ DetectG τ t T Y Z W R w)

theorem independent_simultaneous (h : Independent b c m δ) : Simultaneous b c m δ := by
  obtain ⟨π,τ,t,T,p,r,w,hp,hiτ,hit,hiT,⟨Y,Z,W,R,hy,he,hh⟩,⟨Y',Z',W',R',hy',hw,hg⟩⟩ := h
  obtain ⟨X,A,B,F,her,h₀,h₁⟩ := common_lists π τ t T Y Z W R p r w Y' Z' W' R'
    hp hy hy' hit hiT he hw hh hg
  exact ⟨τ,t,T,p,r,w,X,A,B,F,hiτ,hit,hiT,her,h₀,h₁⟩

theorem four_independent (make : ∀ b c k l m D δ : ℕ, Strict 4 b c →
    b=k+D+1 → m=b+D → c=m+1+l → expected 4 b c=2*m+1 → PairData k l m D δ →
    (k+1)*(l+1)+δ≤(D+3)*(m+1) → Independent b c m δ) :
    ∀ b c, Strict 4 b c → GridSpan 4 b c (expected 4 b c) := by
  apply all_axes_four
  intro b c k l m D δ hs hb hm hc he H hu
  exact independent_simultaneous (make b c k l m D δ hs hb hm hc he H hu)

#print axioms independent_simultaneous
#print axioms four_independent
end
end RectangularH3.Four.Jet
