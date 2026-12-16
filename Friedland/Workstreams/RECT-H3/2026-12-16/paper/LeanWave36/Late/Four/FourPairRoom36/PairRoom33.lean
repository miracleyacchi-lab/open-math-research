import PairVariation33
import PairUnion33
import OddFrame29

/-! Representing the two H sheets on the true complement of the
opposite third labels by kℓ coefficient cells. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins Bins.Shape Bins.Shape.Opposite Bins.Shape.Opposite.Asym
open scoped BigOperators
variable {P : Type*} [Fintype P] {k n c l : ℕ}

theorem write_axis (x : P → ℂ) : (∑ i,x i • axis i)=x := by
  classical
  funext p
  simp [axis]

theorem evaluate (L : Trial P) (y : P → ℂ) : Bins.Shape.read y (fun j => L (axis j))=L y := by
  have h := congrArg L (write_axis y)
  simpa only [map_sum,map_smul,smul_eq_mul,Bins.Shape.read] using h

theorem total_locked (T : Fin n → ℂ) (W : Fin n → P → ℂ)
    (π : Fin k → P) (h : Locked T π W) : Total W := by
  intro L hz
  let g := fun j => L (axis j)
  have aux (j) : Bins.Shape.read (W j) g=0 := (evaluate L _).trans (hz j)
  have hg := (h 0 g (by simp) (fun j => by
    rw [aux]
    simp [Bins.Shape.read])).2
  apply LinearMap.ext
  intro y
  rw [←evaluate]
  change Bins.Shape.read y g=0
  rw [hg]
  simp [Bins.Shape.read]

def side (q : Fin k → P → ℂ) (v : Cell k l → ℂ) (y : P → ℂ) :
    (Fin l → ℂ) →ₗ[ℂ] ℂ where
  toFun z := test z (fun p => Bins.Shape.read y (q p)) v
  map_add' := by
    intro x y
    simp only [test,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro r z
    simp only [test,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

def singleSheet (q : Fin k → P → ℂ) (v : Cell k l → ℂ) : Sheet P (Fin l → ℂ) where
  toFun y := side q v y
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    simp [side,test,Bins.Shape.read,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro r y
    apply LinearMap.ext
    intro z
    have h (p) : Bins.Shape.read (r • y) (q p)=r*Bins.Shape.read y (q p) := by
      simp [Bins.Shape.read,Finset.mul_sum,mul_assoc]
    change test z (fun p => Bins.Shape.read (r • y) (q p)) v =
      r * test z (fun p => Bins.Shape.read y (q p)) v
    simp only [h]
    exact scaled _ _ _ _

theorem sheet_eval (q : Fin k → P → ℂ) (v : Cell k l → ℂ) (y : P → ℂ) (z : Fin l → ℂ) :
    singleSheet q v y z=test z (fun p => Bins.Shape.read y (q p)) v := rfl

def makeSheet (q : Fin k → P → ℂ) : (Cell k l → ℂ) →ₗ[ℂ] Sheet P (Fin l → ℂ) where
  toFun v := singleSheet q v
  map_add' := by
    intro v w
    apply LinearMap.ext;intro y
    apply LinearMap.ext;intro z
    exact map_add (test z (fun p => Bins.Shape.read y (q p))) v w
  map_smul' := by
    intro r v
    apply LinearMap.ext;intro y
    apply LinearMap.ext;intro z
    exact map_smul (test z (fun p => Bins.Shape.read y (q p))) r v

def factorSheet (v : Cell k l → ℂ) (a : Fin 2) :
    (Vars P k → ℂ) →ₗ[ℂ] Sheet P (Fin l → ℂ) where
  toFun q := singleSheet (project q a) v
  map_add' := by
    intro q q'
    apply LinearMap.ext;intro y
    apply LinearMap.ext;intro z
    simp [sheet_eval,test,Bins.Shape.read,project,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro r q
    apply LinearMap.ext;intro y
    apply LinearMap.ext;intro z
    have hs (p) : Bins.Shape.read y (project (r • q) a p)=r*Bins.Shape.read y (project q a p) := by
      simp only [Bins.Shape.read,project,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    change test z (fun p => Bins.Shape.read y (project (r • q) a p)) v =
      r*test z (fun p => Bins.Shape.read y (project q a p)) v
    simp only [hs]
    exact scaled _ _ _ _

def pairSheet (Q : Projection P k) : (Cell k l → ℂ) →ₗ[ℂ] Double P (Fin l → ℂ) :=
  (makeSheet (l:=l) (Q 0)).prod (makeSheet (Q 1))

theorem on_complement (d : (Fin n ⊕ Fin l) ≃ Fin c) (F : Sheet P (Fin c → ℂ))
    (y : P → ℂ) (z : Fin l → ℂ) :
    sample z y (fun r j => F (axis j) (axis (d (.inr r))))=F y (push d z) := by
  classical
  let f (i : Fin c) (j : P) := F (axis j) (axis i)
  have hv (i : Fin c) : Bins.Shape.read y (f i)=F y (axis i) := evaluate (F.flip (axis i)) y
  rw [←pushed d z y f]
  change (∑ i,push d z i * Bins.Shape.read y (f i))=_
  simp only [hv]
  have h := congrArg (F y) (write_axis (push d z))
  simpa only [map_sum,map_smul,smul_eq_mul] using h

theorem projected (d : (Fin n ⊕ Fin l) ≃ Fin c) (T : Fin n → ℂ) (W : Fin n → P → ℂ)
    (Q : Projection P k) (hp : Presents T Q W)
    (U V : Sheet P (Fin c → ℂ)) (hn : Rad T W U V) :
    ∃ x : Cell k l → ℂ, ∀ y z, U y (push d z)=(pairSheet Q x).1 y z ∧
      V y (push d z)=(pairSheet Q x).2 y z := by
  let F (r : Fin l) j := U (axis j) (axis (d (.inr r)))
  let G (r : Fin l) j := V (axis j) (axis (d (.inr r)))
  have h (r i) : Bins.Shape.read (W i) (F r)+T i*Bins.Shape.read (W i) (G r)=0 := by
    rw [show Bins.Shape.read (W i) (F r)=U (W i) (axis (d (.inr r))) from evaluate (U.flip _) _,
      show Bins.Shape.read (W i) (G r)=V (W i) (axis (d (.inr r))) from evaluate (V.flip _) _]
    exact hn i _
  choose v h₀ h₁ using fun r => (hp (F r) (G r)).mp (h r)
  let x : Cell k l → ℂ := fun a => v a.2 a.1
  refine ⟨x,fun y z => ?_⟩
  constructor
  · rw [←on_complement d U y z]
    change sample z y F=_
    rw [funext h₀]
    exact sample_combine z y (Q 0) x
  · rw [←on_complement d V y z]
    change sample z y G=_
    rw [funext h₁]
    exact sample_combine z y (Q 1) x

omit [Fintype P] in
theorem finish_sheet (d : (Fin n ⊕ Fin l) ≃ Fin c) (W : Fin n → P → ℂ)
    (hw : Total W) (U : Sheet P (Fin c → ℂ))
    (h₀ : ∀ i j, U (W j) (axis (d (.inl i)))=0)
    (h₁ : ∀ y z,U y (push d z)=0) : U=0 := by
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro z
  have ha (i : Fin c) : U y (axis i)=0 := by
    obtain ⟨j|j,rfl⟩ := d.surjective i
    · exact DFunLike.congr_fun (hw (U.flip _) (fun k => h₀ j k)) y
    · have he : push d (axis j)=axis (d (.inr j)) := by
        funext i
        obtain ⟨a|a,rfl⟩ := d.surjective i <;> simp [push,axis]
      rw [←he]
      exact h₁ _ _
  change U y z=0
  rw [←write_axis z,map_sum]
  exact Finset.sum_eq_zero (fun i _ => by rw [map_smul,ha,smul_zero])

#print axioms total_locked
#print axioms factorSheet
#print axioms on_complement
#print axioms projected
#print axioms finish_sheet
end
end RectangularH3.Four.Jet

/-! First prove H detection for an arbitrary free quotient. Openness
varies only that quotient and intersects the pre-existing radial chart. -/
namespace RectangularH3.Four.Jet
noncomputable section
open Bins Bins.Shape Bins.Shape.Opposite Bins.Shape.Opposite.Asym
variable {P J S : Type*} [Fintype P] {k n c l : ℕ}
variable (τ : S → J) (t : J → ℂ) (Y : J ⊕ S → P → ℂ) (z : J ⊕ S → Fin l → ℂ)
    (p r : ℕ) (Q : Projection P k)

def compressed := (hm τ t (0 : Empty → ℂ) Y z 0 0 p r).comp (pairSheet Q)
def RoomH : Prop := ∀ x,compressed τ t Y z p r Q x=0 → x=0

theorem compressed_zero (x : Cell k l → ℂ) :
    compressed τ t Y z p r Q x=0 ↔
      Hit Y z (pairSheet Q x).1 (pairSheet Q x).2 ∧
      Collided τ Y z (pairSheet Q x).2 ∧
      Missing Sum.inl (t ∘ index τ) Y z p r (pairSheet Q x).1 (pairSheet Q x).2 := by
  have hh := hRow_zero τ (0 : Empty → ℂ) Y z 0 0 (pairSheet Q x)
  have hd := dual_zero Sum.inl (t ∘ index τ) Y z p r (LinearMap.fst ℂ _ _)
    (LinearMap.snd ℂ _ _) (pairSheet Q x)
  constructor
  · intro h
    obtain ⟨_,h₀,_,h₁⟩ := hh.mp (congrArg Prod.fst h)
    exact ⟨h₀,h₁,hd.mp (congrArg Prod.snd h)⟩
  · rintro ⟨h₀,h₁,h₂⟩
    exact Prod.ext (hh.mpr ⟨fun i => i.elim,h₀,fun i => i.elim,h₁⟩) (hd.mpr h₂)

theorem free_room (h : RoomH τ t Y z p r Q) :
    Contact.Generic (fun q : Vars P k → ℂ => RoomH τ t Y z p r (project q)) := by
  have hv (x : Cell k l → ℂ) :
      Vary (fun q : Vars P k → ℂ => compressed τ t Y z p r (project q) x) := by
    have a := (slopes_vary (id : Vars P k → Vars P k)).comp (factorSheet (P:=P) x 0)
    have b := (slopes_vary (id : Vars P k → Vars P k)).comp (factorSheet (P:=P) x 1)
    exact (a.prod b).comp (hm τ t (0 : Empty → ℂ) Y z 0 0 p r)
  exact Vary.universal (fun q => compressed τ t Y z p r (project q)) hv (encode Q) h

theorem honestH (T : Fin n → ℂ) (W : Fin n → P → ℂ)
    (d : (Fin n ⊕ Fin l) ≃ Fin c) (h : RoomH τ t Y z p r Q)
    (hp : Presents T Q W) (hw : Total W) :
    DetectH τ t T Y (fun i => push d (z i)) W (fun j => axis (d (.inl j))) p r := by
  intro U V hn hh ha hc hd
  obtain ⟨x,hx⟩ := projected d T W Q hp U V hn
  have hz : x=0 := by
    apply h
    apply (compressed_zero τ t Y z p r Q x).mpr
    refine ⟨fun i => ?_,fun s => ?_,?_⟩
    · exact ⟨(hx _ _).1.symm.trans (hh i).1,(hx _ _).2.symm.trans (hh i).2⟩
    · exact ⟨(hx _ _).2.symm.trans (hc s).1,(hx _ _).2.symm.trans (hc s).2⟩
    · obtain ⟨L,hL⟩ := hd
      refine ⟨L,fun i j hij => ?_⟩
      rw [←(hx _ _).1,←(hx _ _).2]
      exact hL i j hij
  rw [hz,map_zero] at hx
  exact ⟨finish_sheet d W hw U (fun i j => (ha i j).1) (fun y w => (hx y w).1),
         finish_sheet d W hw V (fun i j => (ha i j).2) (fun y w => (hx y w).2)⟩

theorem room_lift (T : Fin n → ℂ) (s : ℕ) (hb : Fintype.card P=k+1+s)
    (hn : n=k+2+2*s) (hc : c=n+l) (hi : Function.Injective T)
    (h : RoomH τ t Y z p r Q) :
    ∃ (Z : J ⊕ S → Fin c → ℂ) (W : Fin n → P → ℂ) (R : Fin n → Fin c → ℂ),
      DetectH τ t T Y Z W R p r := by
  classical
  let e : Opposite.Middle k s ≃ P := Fintype.equivOfCardEq (by simp [Opposite.Middle,hb])
  let d : Labels k s ≃ Fin n := Fintype.equivOfCardEq (by simp [Labels,hn])
  let f : (Fin n ⊕ Fin l) ≃ Fin c := Fintype.equivOfCardEq (by simp [hc])
  obtain ⟨q,hq,hl,hp⟩ :=
    ((free_room τ t Y z p r Q h).and ((locked_open T e d hi).and (pivot_open e))).nonempty
  exact ⟨_,_,_,honestH τ t Y z p r (project q) T _ f hq
    (realize T _ q _ hl hp) (total_locked T _ _ hl)⟩

#print axioms compressed_zero
#print axioms free_room
#print axioms honestH
#print axioms room_lift
end
end RectangularH3.Four.Jet
