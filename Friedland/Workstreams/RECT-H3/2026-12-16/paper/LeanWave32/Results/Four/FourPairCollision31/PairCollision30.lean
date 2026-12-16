import PairJet30

/-! Second pencil at paired labels. Both collision equations survive
in the limiting system; no determinant specialization is assumed. -/
namespace RectangularH3.Four.Jet
noncomputable section
open OneSided

section
variable {I V W R : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup R] [Module ℂ R]

theorem nested (ι : V →ₗ[ℂ] (I → ℂ)) (hι : Function.Injective ι)
    (A B D : V →ₗ[ℂ] W) (extra : V →ₗ[ℂ] R)
    (hz : ∀ x y, A x=0 → A y=B x → extra x=0 → x=0)
    (hc : ∀ t : ℂ, t≠0 → ∀ x y, A x=0 → A y=B x + t • D x → extra x=0) :
    ∃ t : ℂ, t≠0 ∧ ∀ x y, A x=0 → A y=B x + t • D x → x=0 := by
  let Q := (LinearMap.range A).mkQ
  let L := A.prod ((Q.comp B).prod extra)
  let M := (0 : V →ₗ[ℂ] W).prod ((Q.comp D).prod (0 : V →ₗ[ℂ] R))
  have hL (x : V) (hx : L x=0) : x=0 := by
    have ha : A x=0 := congrArg Prod.fst hx
    have hb : (LinearMap.range A).mkQ (B x)=0 := congrArg (fun w => w.2.1) hx
    have he : extra x=0 := congrArg (fun w => w.2.2) hx
    rw [←LinearMap.mem_ker,Submodule.ker_mkQ,LinearMap.mem_range] at hb
    obtain ⟨y,hy⟩ := hb
    exact hz x y ha hy he
  obtain ⟨t,ht,hM⟩ := Many.Symmetric.pencil ι hι L M hL
  refine ⟨t,ht,fun x y h1 h2 => hM x (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · change A x + t • (0 : W) = 0
    rw [h1,smul_zero,zero_add]
  · change Q (B x) + t • Q (D x) = 0
    rw [←map_smul,←map_add,←h2]
    change (LinearMap.range A).mkQ (A y)=0
    rw [←LinearMap.mem_ker,Submodule.ker_mkQ,LinearMap.mem_range]
    exact ⟨y,rfl⟩
  · change extra x + t • (0 : R)=0
    rw [hc t ht x y h1 h2,smul_zero,zero_add]
end

variable {I P A C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]
variable (x q d : I → A) (y : I → P → ℂ) (z : I → C)

abbrev Ties := {p : I × I // x p.1 = x p.2 ∧ q p.1 = q p.2}

def impacts : Form A P C →ₗ[ℂ] (Ties x q → ℂ) :=
  LinearMap.pi fun r => Many.Symmetric.probe (d r.val.2 - d r.val.1) (y r.val.2) (z r.val.1)

theorem compatible_iff (F G : Form A P C) :
    Compatible x q y z F G ↔ literal x y z G = velocity q y z F := by
  constructor
  · intro h
    funext r
    rcases r with ⟨i,a|p|w⟩
    · exact h.armA i a
    · exact h.armB i p
    · exact h.armC i w
  · intro h
    exact ⟨fun i a => congrFun h (i,.inl a),fun i p => congrFun h (i,.inr (.inl p)),
      fun i w => congrFun h (i,.inr (.inr w))⟩

theorem velocity_add (t : ℂ) (F : Form A P C) :
    velocity (fun i => q i + t • d i) y z F =
      velocity q y z F + t • velocity d y z F := by
  funext r
  rcases r with ⟨i,a|p|w⟩ <;> simp [velocity,Many.Symmetric.probe]

theorem detect {J : Type*} [Fintype J] [DecidableEq J]
    (ι : Form A P C →ₗ[ℂ] (J → ℂ)) (hι : Function.Injective ι)
    (h : ∀ F G : Form A P C, Annihilates F x y z → Compatible x q y z F G →
      (∀ i j, x i=x j → q i=q j → F (d j-d i) (y j) (z i)=0) → F=0) :
    ∃ t : ℂ, t≠0 ∧ ∀ F G : Form A P C, Annihilates F x y z →
      Compatible x (fun i => q i+t • d i) y z F G → F=0 := by
  have h0 (F G) (hF : literal x y z F=0) (hG : literal x y z G=velocity q y z F)
      (he : impacts x q d y z F=0) : F=0 :=
    h F G ⟨fun i a => congrFun hF (i,.inl a),fun i p => congrFun hF (i,.inr (.inl p)),
        fun i w => congrFun hF (i,.inr (.inr w))⟩
      ((compatible_iff x q y z F G).mpr hG)
      (fun i j hx hq => congrFun he ⟨(i,j),hx,hq⟩)
  have hc (t : ℂ) (ht : t≠0) (F G) (_ : literal x y z F=0)
      (hG : literal x y z G=velocity q y z F + t • velocity d y z F) :
      impacts x q d y z F=0 := by
    rw [←velocity_add] at hG
    have hq := (compatible_iff _ _ _ _ _ _).mpr hG
    funext r
    rcases r with ⟨⟨i,j⟩,hx,he⟩
    change x i=x j at hx
    change q i=q j at he
    exact (collision _ _ y z hq i j hx (d j-d i) t ht (by
      rw [he,add_sub_add_left_eq_sub,smul_sub])).1
  obtain ⟨t,ht,hs⟩ := nested (I:=J) (V:=Form A P C) (W:=Arm I A P C → ℂ)
    (R:=Ties x q → ℂ) ι hι (literal x y z) (velocity q y z) (velocity d y z) (impacts x q d y z) h0 hc
  refine ⟨t,ht,fun F G hF hG => hs F G ?_ ?_⟩
  · funext r
    rcases r with ⟨i,a|p|w⟩
    · exact hF.armA i a
    · exact hF.armB i p
    · exact hF.armC i w
  · rw [← velocity_add]
    exact (compatible_iff _ _ _ _ _ _).mp hG

variable {b c r : ℕ} {U : Type*} [Fintype P] [Fintype U] [Fintype I]
theorem paired_grid (hb : Fintype.card P=b) (hc : Fintype.card U=c) (hr : Fintype.card I=r)
    (x q d : I → Fin 4 → ℂ) (z : I → U → ℂ)
    (h : ∀ F G : Form (Fin 4 → ℂ) P (U → ℂ),
      Annihilates F x y z → Compatible x q y z F G →
      (∀ i j, x i=x j → q i=q j → F (d j-d i) (y j) (z i)=0) → F=0) :
    GridSpan 4 b c r := by
  classical
  obtain ⟨t,_,ht⟩ := detect x q d y z Many.Symmetric.basisEval Many.Symmetric.basis_injective h
  exact grid y hb hc hr x (fun i => q i+t • d i) z ht

#print axioms nested
#print axioms compatible_iff
#print axioms detect
#print axioms paired_grid
end
end RectangularH3.Four.Jet
