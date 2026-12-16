import ActualPencil28

/-! First-order actual tangent criterion, including colliding labels.
The derivative of every output is taken in the original, not projected,
conormal system. No slopes or cardinality parity are required. -/
namespace RectangularH3.Four.Jet
noncomputable section
open OneSided
section
variable {I V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem lift (ι : V →ₗ[ℂ] (I → ℂ)) (hι : Function.Injective ι) (A B : V →ₗ[ℂ] W)
    (h : ∀ x y, A x=0 → A y=B x → x=0) :
    ∃ t : ℂ, t≠0 ∧ ∀ x, A x+t • B x=0 → x=0 := by
  let Q := (LinearMap.range A).mkQ
  let L := A.prod (Q.comp B)
  let M := B.prod (0 : V →ₗ[ℂ] (W ⧸ LinearMap.range A))
  have hz (x : V) (hx : L x=0) : x=0 := by
    have hA : A x=0 := congrArg Prod.fst hx
    have hB : (LinearMap.range A).mkQ (B x)=0 := congrArg Prod.snd hx
    rw [←LinearMap.mem_ker,Submodule.ker_mkQ,LinearMap.mem_range] at hB
    obtain ⟨y,hy⟩ := hB
    exact h x y hA hy
  obtain ⟨t,ht,hM⟩ := Many.Symmetric.pencil ι hι L M hz
  refine ⟨t,ht,fun x hx => hM x (Prod.ext hx ?_)⟩
  have hq : Q (A x)=0 := by
    change (LinearMap.range A).mkQ (A x)=0
    rw [←LinearMap.mem_ker,Submodule.ker_mkQ,LinearMap.mem_range]
    exact ⟨x,rfl⟩
  have hh := congrArg Q hx
  rw [map_add,map_smul,map_zero,hq,zero_add] at hh
  have he := (smul_eq_zero.mp hh).resolve_left ht
  change Q (B x) + t • (0 : W ⧸ LinearMap.range A)=0
  rw [he,smul_zero,zero_add]
end

variable {I P A C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

abbrev Form (A P C : Type*) [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C] :=
  Probes ℂ A (P → ℂ) C
abbrev Arm (I A P C : Type*) := I × (A ⊕ (P → ℂ) ⊕ C)

variable (x q : I → A) (y : I → P → ℂ) (z : I → C)

def literal : Form A P C →ₗ[ℂ] (Arm I A P C → ℂ) :=
  LinearMap.pi fun r => r.2.elim
    (fun v => Many.Symmetric.probe v (y r.1) (z r.1))
    (fun s => s.elim
      (fun p => Many.Symmetric.probe (x r.1) p (z r.1))
      (fun w => Many.Symmetric.probe (x r.1) (y r.1) w))

def velocity : Form A P C →ₗ[ℂ] (Arm I A P C → ℂ) :=
  LinearMap.pi fun r => r.2.elim
    (fun _ => 0)
    (fun s => s.elim
      (fun p => Many.Symmetric.probe (q r.1) p (z r.1))
      (fun w => Many.Symmetric.probe (q r.1) (y r.1) w))

structure Compatible (F G : Form A P C) : Prop where
  armA : ∀ i a, G a (y i) (z i)=0
  armB : ∀ i p, G (x i) p (z i)=F (q i) p (z i)
  armC : ∀ i w, G (x i) (y i) w=F (q i) (y i) w

theorem genuine {J : Type*} [Fintype J] [DecidableEq J]
    (ι : Form A P C →ₗ[ℂ] (J → ℂ)) (hι : Function.Injective ι)
    (h : ∀ F G : Form A P C, Annihilates F x y z → Compatible x q y z F G → F=0) :
    ∃ t : ℂ, t≠0 ∧ ∀ F : Form A P C, Annihilates F (fun i => x i+t • q i) y z → F=0 := by
  have hh (F G) (hF : literal x y z F=0) (hG : literal x y z G=velocity q y z F) :
      F=0 :=
    h F G ⟨fun i a => congrFun hF (i,.inl a),fun i p => congrFun hF (i,.inr (.inl p)),
        fun i w => congrFun hF (i,.inr (.inr w))⟩
      ⟨fun i a => congrFun hG (i,.inl a),fun i p => congrFun hG (i,.inr (.inl p)),
        fun i w => congrFun hG (i,.inr (.inr w))⟩
  obtain ⟨t,ht,hz⟩ := lift (I:=J) (V:=Form A P C) (W:=Arm I A P C → ℂ)
    ι hι (literal x y z) (velocity q y z) hh
  refine ⟨t,ht,fun F hf => hz F ?_⟩
  funext r
  rcases r with ⟨i,a|p|w⟩
  · simpa [literal,velocity,Many.Symmetric.probe] using hf.armA i a
  · simpa [literal,velocity,Many.Symmetric.probe] using hf.armB i p
  · simpa [literal,velocity,Many.Symmetric.probe] using hf.armC i w

/-- The two cross arms give one identity even when slopes coincide. -/
theorem compare {F G : Form A P C} (h : Compatible x q y z F G)
    (i j : I) (b : A) (u : ℂ) (hij : x j - x i = u • b) :
    F (q j-q i) (y j) (z i) = u * G b (y j) (z i) := by
  have hh := congrArg (fun w => G w (y j) (z i)) hij
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hh ⊢
  rw [← h.armC j (z i),← h.armB i (y j)]
  exact hh

theorem collision {F G : Form A P C} (h : Compatible x q y z F G)
    (i j : I) (hij : x i = x j) (b : A) (u : ℂ) (hu : u≠0)
    (hd : q j-q i = u • b) :
    F b (y j) (z i)=0 ∧ F b (y i) (z j)=0 := by
  have hr := compare x q y z h i j b 0 (by rw [hij,sub_self,zero_smul])
  have hs := compare x q y z h j i b 0 (by rw [hij,sub_self,zero_smul])
  rw [hd,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,zero_mul] at hr
  rw [←neg_sub,hd,map_neg,map_smul] at hs
  simp only [LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul,zero_mul,neg_eq_zero] at hs
  exact ⟨(mul_eq_zero.mp hr).resolve_left hu,(mul_eq_zero.mp hs).resolve_left hu⟩

theorem secant {F G : Form A P C} (h : Compatible x q y z F G)
    (i j : I) (a b : A) (t : I → ℂ) (hx : x i=a+t i • b) (hx' : x j=a+t j • b)
    (hij : t j≠t i) :
    F (q j-q i) (y j) (z i) / (t j-t i)=G b (y j) (z i) := by
  rw [compare x q y z h i j b (t j-t i) (by rw [hx,hx',add_sub_add_left_eq_sub,sub_smul]),
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hij)]

variable {a b c r : ℕ} {U : Type*} [Fintype P] [Fintype U] [Fintype I]

theorem grid (hb : Fintype.card P=b) (hc : Fintype.card U=c) (hr : Fintype.card I=r)
    (x q : I → Fin a → ℂ) (z : I → U → ℂ)
    (h : ∀ F G : Form (Fin a → ℂ) P (U → ℂ),
      Annihilates F x y z → Compatible x q y z F G → F=0) : GridSpan a b c r := by
  classical
  let e : Form (Fin a → ℂ) P (U → ℂ) →ₗ[ℂ] ((Fin a × P × U) → ℂ) :=
    LinearMap.pi fun p => Many.Symmetric.probe (pAxis p.1) (pAxis p.2.1) (pAxis p.2.2)
  have he : Function.Injective e := by
    intro F G h'
    have eq (i : Fin a) (j : P) (k : U) :
        F (pAxis i) (pAxis j) (pAxis k)=G (pAxis i) (pAxis j) (pAxis k) := congrFun h' (i,j,k)
    apply LinearMap.ext; intro v
    apply LinearMap.ext; intro p
    apply LinearMap.ext; intro w
    change F v p w=G v p w
    rw [p_expand v,p_expand p,p_expand w]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,eq]
  obtain ⟨t,_,hz⟩ := genuine x q y z e he h
  exact Twin.transported_grid hb hc hr (fun i => x i+t • q i) y z hz

#print axioms lift
#print axioms genuine
#print axioms compare
#print axioms collision
#print axioms secant
#print axioms grid
end
end RectangularH3.Four.Jet
