import Vandermonde58

/-! Exact prescription of a scalar column. A crossing row spends h+1
evaluations: h selected owners in its own group and the single label
belonging to this scalar column. -/
namespace RectangularH3.FortyEight.Chain58
open Module ChainIndex58
noncomputable section
variable {a b r d n h : ℕ} (D : Chain58 a b r d n h)

abbrev Vec59 (u : ℕ) := Fin u → ℂ
abbrev Plan59 (n h u d : ℕ) := Scalar n h → Fin u → Vec59 d

theorem scalar_tangent (i : Scalar n h) (t : Rows n D.m) (v : Vec59 b) :
    D.Frow (D.scalarX i t) v ∈ (D.T (D.paired i t)).map D.F :=
  Submodule.mem_map_of_mem (D.tangent_right (.inl (i,t)) v)

theorem own_base (j : Scalar n h) (A : Vec59 d) (X : Scalar n h → Vec59 d) :
    ∃ U : Q58 b d, D.K j U=A ∧
      ∀ i : Scalar n h, i.1=j.1 → i≠j → D.K i (lam58 j • U - lam58 i • U)=X i := by
  let Y (t : Fin h) := if (j.1,t)=j then A else
    (lam58 j-lam58 (j.1,t))⁻¹ • X (j.1,t)
  obtain ⟨v,_,hv⟩ := D.interpolate_group j.1 Y
  refine ⟨inY58 b d v,?_,?_⟩
  · change D.read j v=A
    simpa [Y] using hv j.2
  intro i he hn
  have hi : D.K i (inY58 b d v)=(lam58 j-lam58 i)⁻¹ • X i := by
    have hx := hv i.2
    rw [← he] at hx
    change D.read i v=Y i.2 at hx
    exact hx.trans (by simp [Y,← he,hn])
  rw [← sub_smul,map_smul,hi,smul_inv_smul₀ (lam_separate58 he.symm hn.symm)]

theorem other_p (j : Scalar n h) (g : Fin n) (hg : g≠j.1)
    (U : Q58 b d) (A : Vec59 d) (X : Scalar n h → Vec59 d) :
    ∃ P : Q58 b d, D.K j P=A ∧
      P ∈ (D.T (D.paired j (.inl (.inl g)))).map D.F ∧
      ∀ i : Scalar n h, i.1=g → D.K i (P-lam58 i • U)=X i := by
  let Y (t : Fin h) := (lam58 (g,t))⁻¹ • X (g,t) + D.K (g,t) U
  obtain ⟨v,hm,hw,hv⟩ := D.interpolate_other j g hg
    ((beta58 j + theta58 g)⁻¹ • A) Y
  refine ⟨D.Frow (atom52 (D.p g)) v,?_,?_,?_⟩
  · rw [D.wide_B j g hm,hw,smul_inv_smul₀ (joint_ne58 j g)]
  · have hx := D.scalar_tangent j (.inl (.inl g)) v
    simpa [scalarX,mu,hg,p] using hx
  · rintro ⟨g',t⟩ he
    change g'=g at he
    subst g'
    rw [map_sub,map_smul,D.K_p]
    change lam58 (g,t) • D.read (g,t) v - _ = _
    rw [hv]
    unfold Y
    rw [smul_add,smul_inv_smul₀ (lam_ne58 _),add_sub_cancel_right]

theorem scalar_p (j : Scalar n h) (g : Fin n)
    (A : Fin a → Vec59 d) (X : Scalar n h → Vec59 d) (U : Q58 b d)
    (hu : ∀ i : Scalar n h, i.1=j.1 → i≠j → D.K i (lam58 j • U - lam58 i • U)=X i) :
    ∃ P : Q58 b d,
      (g=j.1 → P=lam58 j • U) ∧
      (g≠j.1 → D.K j P=A (D.p g)) ∧
      P-D.mu j (.inl (.inl g)) • U ∈ (D.T (D.paired j (.inl (.inl g)))).map D.F ∧
      ∀ i : Scalar n h, i.1=g → i≠j → D.K i (P-lam58 i • U)=X i := by
  by_cases hg : g=j.1
  · subst g
    refine ⟨lam58 j • U,fun _ => rfl,fun h => False.elim (h rfl),?_,hu⟩
    simp [mu]
  obtain ⟨P,hA,ht,hP⟩ := D.other_p j g hg U (A (D.p g)) X
  refine ⟨P,fun h => False.elim (hg h),fun _ => hA,?_,fun i he _ => hP i he⟩
  simpa [mu,hg] using ht

def initial (x : Vec59 d) := ∑ l, x l • D.basisCell l 0

theorem read_initial (i : Scalar n h) (x : Vec59 d) : D.read i (D.initial x)=x := by
  simp only [initial,map_sum,map_smul,D.read_cell,Fin.val_zero,pow_zero,one_smul]
  exact atom_expand58 x

theorem scalar_simple (j : Scalar n h) (t : Rows n D.m)
    (hu : D.mu j t=1)
    (hf : ∀ l, D.F (dot58 (D.row t) (D.cell l 0))=0)
    (U : Q58 b d) (A : Vec59 d) :
    ∃ P : Q58 b d, D.K j P=A ∧
      P-D.mu j t • U ∈ (D.T (D.paired j t)).map D.F := by
  let v := D.initial (D.K j U-A)
  have hv : D.Frow (atom52 (D.row t)) v=0 := by
    unfold v initial
    rw [map_sum]
    exact Finset.sum_eq_zero (fun l _ => by
      rw [map_smul,show D.Frow (atom52 (D.row t)) (D.basisCell l 0) = 0 from hf l,smul_zero])
  refine ⟨U-inY58 b d v,?_,?_⟩
  · rw [map_sub]
    change D.K j U-D.read j (D.initial _)=A
    rw [D.read_initial,sub_sub_cancel]
  · have he := D.scalar_tangent j t v
    rw [scalarX,hu,one_smul,D.Frow_sub,hv,
      show D.Frow (atom52 D.zero) v=_ from D.F_zero_row v,zero_sub] at he
    rw [hu,one_smul,sub_right_comm,sub_self,zero_sub]
    exact he

def ScalarOK (j : Scalar n h) (A : Fin a → Vec59 d) (X : Scalar n h → Vec59 d)
    (V : Fin a → Q58 b d) : Prop :=
  V (D.p j.1)=lam58 j • V D.zero ∧
  (∀ l, l≠D.p j.1 → D.K j (V l)=A l) ∧
  (∀ i, i≠j → D.K i (V (D.p i.1)-lam58 i • V D.zero)=X i) ∧
  ∀ t, V (D.row t)-D.mu j t • V D.zero ∈ (D.T (D.paired j t)).map D.F

theorem scalar_control (j : Scalar n h) (A : Fin a → Vec59 d) (X : Scalar n h → Vec59 d) :
    ∃ V, D.ScalarOK j A X V := by
  obtain ⟨U,hA,hU⟩ := D.own_base j (A D.zero) X
  choose P hp hP ht hi using fun g => D.scalar_p j g A X U hU
  choose Q hQ hq using fun g => D.scalar_simple j (.inl (.inr g)) rfl
    (fun l => by rw [show D.row (.inl (.inr g))=D.q g from rfl,D.F_q];simp [C])
    U (A (D.q g))
  choose S hS hs using fun l => D.scalar_simple j (.inr l) rfl
    (fun t => D.F_aux l t 0) U (A (D.aux l))
  let V (l : Fin a) := (D.A.symm l).elim U (Sum.elim (Sum.elim P Q) S)
  have he : V D.zero=U := by simp [V,zero]
  have hr (t : Rows n D.m) : V (D.row t)=Sum.elim (Sum.elim P Q) S t := by simp [V,row]
  have hP' (g : Fin n) : V (D.p g)=P g := hr _
  refine ⟨V,?_,?_,?_,?_⟩
  · rw [he,hP',hp _ rfl]
  · intro l hl
    obtain ⟨v,rfl⟩ := D.A.surjective l
    rcases v with _|((g|g)|l)
    · exact (congrArg (D.K j) he).trans hA
    · exact (congrArg (D.K j) (hP' g)).trans (hP g (fun h => hl (congrArg D.p h)))
    · exact (congrArg (D.K j) (hr (.inl (.inr g)))).trans (hQ g)
    · exact (congrArg (D.K j) (hr (.inr l))).trans (hS l)
  · intro i hn
    rw [hP',he]
    exact hi _ i rfl hn
  · intro t
    rw [hr,he]
    rcases t with (g|g)|l
    · exact ht g
    · exact hq g
    · exact hs l

#print axioms other_p
#print axioms scalar_control
end
end RectangularH3.FortyEight.Chain58

/-! A single commutator per batch, chosen by backward triangular
substitution and h-point interpolation. The chain endpoint contribution
is handled separately, since it belongs to D and not to Y. -/
namespace RectangularH3.FortyEight.Chain58
open Module ChainIndex58
noncomputable section
variable {a b r d n h : ℕ} (D : Chain58 a b r d n h)

abbrev EndY59 (b : ℕ) := Vec59 b →ₗ[ℂ] Vec59 b
def swing (S : EndY59 b) (x : Vec59 a) : Vec59 b →ₗ[ℂ] Q58 b d :=
  (inY58 b d).comp (S.comp ((LinearMap.fst ℂ (Vec59 b) (Vec59 d)).comp (D.Frow x))) -
    (D.Frow x).comp S

theorem swing_val (S : EndY59 b) (x : Vec59 a) (v : Vec59 b) :
    D.swing S x v = inY58 b d (S (D.Frow x v).1) - D.Frow x (S v) := rfl

theorem swing_base (S : EndY59 b) (v : Vec59 b) :
    D.swing S (atom52 D.zero) v=0 := by
  rw [D.swing_val,show D.Frow (atom52 D.zero) v=_ from D.F_zero_row v,
    show D.Frow (atom52 D.zero) (S v)=_ from D.F_zero_row (S v)]
  exact sub_self _

theorem swing_sub (S : EndY59 b) (x y : Vec59 a) (v : Vec59 b) :
    D.swing S (x-y) v=D.swing S x v-D.swing S y v := by
  simp only [swing_val,D.Frow_sub,show ∀ x y : Q58 b d, (x-y).1=x.1-y.1 from fun _ _ => rfl,map_sub]
  abel

theorem swing_smul (S : EndY59 b) (c : ℂ) (x : Vec59 a) (v : Vec59 b) :
    D.swing S (c • x) v=c • D.swing S x v := by
  simp only [swing_val,D.Frow_scale,Prod.smul_fst,map_smul,smul_sub]

theorem swing_p (S : EndY59 b) (i : Scalar n h) (v : Vec59 b) :
    D.K i (D.swing S (atom52 (D.p i.1)) v) =
      D.read i (S (D.Frow (atom52 (D.p i.1)) v).1) - lam58 i • D.read i (S v) := by
  rw [D.swing_val,map_sub,D.K_p]
  rfl

def backward (i : Scalar n h) (Y : Fin (h+2) → Vec59 d) (j : Fin (h+2)) : Vec59 d :=
  Fin.reverseInduction (motive:=fun _ => Vec59 d)
    ((lam58 i)⁻¹ • - Y (Fin.last (h+1)))
    (fun t z => (beta58 i)⁻¹ • (z-Y t.castSucc)) j

def want (i : Scalar n h) (X : Fin b → Vec59 d) (t : Fin b) : Vec59 d :=
  Sum.elim (fun _ => 0)
    (Sum.elim (fun v => backward i (fun j => X (D.cell v.1 j)) v.2)
      (fun s => (lam58 i)⁻¹ • - X (D.spare s))) (D.B.symm t)

theorem swing_cell (S : EndY59 b) (i : Scalar n h) (X : Fin b → Vec59 d)
    (hs : ∀ t : Fin b, D.read i (S (atom52 t)) = D.want i X t)
    (l : Fin d) (j : Fin (h+2)) :
    D.K i (D.swing S (atom52 (D.p i.1)) (D.basisCell l j))=X (D.cell l j) := by
  let Y (t) := X (D.cell l t)
  have he (t) : D.read i (S (D.basisCell l t))=backward i Y t := by
    rw [basisCell,hs]
    simp [want,cell,Y]
  rw [D.swing_p,he,show D.Frow (atom52 (D.p i.1)) (D.basisCell l j)=_ from D.F_p _ l j]
  induction j using Fin.lastCases with
  | last =>
    rw [D.B_last,show (end58 b l).1=0 from rfl,map_zero,map_zero,zero_sub,
      backward,Fin.reverseInduction_last,smul_inv_smul₀ (lam_ne58 i),neg_neg]
  | cast j =>
    have hx : (D.shiftB i.1 l j.castSucc).1 =
        theta58 i.1 • D.basisCell l j.castSucc + D.basisCell l j.succ := by
      rw [D.B_next]
      rfl
    rw [hx,map_add,map_smul,map_add,map_smul,he,he,lam58,add_smul]
    have h₀ : beta58 i • backward i Y j.castSucc = backward i Y j.succ-Y j.castSucc := by
      unfold backward
      rw [Fin.reverseInduction_castSucc,smul_inv_smul₀ (beta_ne58 i)]
    rw [h₀]
    change _=Y j.castSucc
    abel

theorem swing_spare (S : EndY59 b) (i : Scalar n h) (X : Fin b → Vec59 d)
    (hs : ∀ t : Fin b, D.read i (S (atom52 t)) = D.want i X t)
    (s : Fin D.s) :
    D.K i (D.swing S (atom52 (D.p i.1)) (atom52 (D.spare s))) = X (D.spare s) := by
  have he : D.read i (S (atom52 (D.spare s)))=(lam58 i)⁻¹ • - X (D.spare s) := by
    rw [hs]
    simp [want,spare]
  rw [D.swing_p,he,show D.Frow (atom52 (D.p i.1)) (atom52 (D.spare s))=0 from
    D.F_spare s (.inl (.inl i.1)),show (0 : Q58 b d).1 = 0 from rfl,map_zero,map_zero,zero_sub,
    smul_inv_smul₀ (lam_ne58 i),neg_neg]

structure BatchOK (g : Fin n) (X : Plan59 n h b d) (S : EndY59 b) : Prop where
  early : ∀ v, S v ∈ D.early
  cell : ∀ t l j, D.K (g,t) (D.swing S (atom52 (D.p g)) (D.basisCell l j))=X (g,t) (D.cell l j)
  spare : ∀ t s, D.K (g,t) (D.swing S (atom52 (D.p g)) (atom52 (D.spare s)))=X (g,t) (D.spare s)

theorem batch_control (g : Fin n) (X : Plan59 n h b d) : ∃ S, D.BatchOK g X S := by
  choose v hm hv using fun u : Fin b => D.interpolate_group g
    (fun t => D.want (g,t) (X (g,t)) u)
  let S := array58 v
  have he (t : Fin h) (u) : D.read (g,t) (S (atom52 u))=D.want (g,t) (X (g,t)) u := by
    unfold S
    rw [array_atom58]
    exact hv u t
  refine ⟨S,?_,fun t => D.swing_cell S (g,t) _ (he t),fun t => D.swing_spare S (g,t) _ (he t)⟩
  intro w
  rw [← atom_expand58 w,map_sum]
  apply Submodule.sum_mem
  intro j _
  unfold S
  rw [map_smul,array_atom58]
  exact Submodule.smul_mem _ _ (hm j)

#print axioms swing_cell
#print axioms batch_control
end
end RectangularH3.FortyEight.Chain58
