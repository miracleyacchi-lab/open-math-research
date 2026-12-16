import PairFamilyTheory39
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


/-! One argument for all colors. The correction term cancels on the
edge because the same color is used at both ends. -/
namespace RectangularH3.Split26.Pair39.Discount.All
noncomputable section
set_option maxHeartbeats 1600000
variable {I D : Type}

def face (x : Full D) (i : Fin 3) : ℂ :=
  if i=0 then x (.inl (.inl false)) else if i=1 then x (.inl (.inl true))
  else x (.inr ())

def correction (d : Color D) (x : Full D) : ℂ := match d with
  | .inl _ => 0
  | .inr e => x (.inl (.inr e))-face x 0

def Data.read (S : Data I D) (i : I) (d : Color D) (x : Full D) :=
  observe (S.base.t i) (S.base.t (S.goal d i)) (face x)+correction d x

def Light (s : ℂ) (x : Full D) : Prop :=
  Line s (face x) ∧ ∀ e, correction e x=0

variable {s : ℂ} {x y : Full D} {S : Data I D}

theorem Light.at_extra (h : Light s x) (e : D) :
    x (.inl (.inr e))=face x 0 := sub_eq_zero.mp (h.2 (.inr e))

theorem Light.black (h : Light s x) (hx : face x=0) : x=0 := by
  funext k
  rcases k with (b|e)|⟨⟩
  · cases b
    · exact congrFun hx 0
    · exact congrFun hx 1
  · exact (h.at_extra e).trans (congrFun hx 0)
  · exact congrFun hx 2

theorem Light.kill (h : Light s x) (hs : s≠0) (c : Axis D) (v : x c=0) :
    x=0 := by
  apply h.black
  rcases c with (b|e)|⟨⟩
  · cases b
    · exact h.1.zero_one v
    · exact h.1.zero_two hs v
  · exact h.1.zero_one ((h.at_extra e).symm.trans v)
  · exact h.1.zero_three hs v

theorem Light.by_read (h : Light s x) (i : I) (d : Color D)
    (hi : s≠S.base.t i) (hd : s≠S.base.t (S.goal d i))
    (eq : S.read i d x=0) : x=0 := by
  rw [Data.read,h.2,add_zero] at eq
  exact h.black (h.1.kill hi hd eq)

theorem Data.light (S : Data I D) (i : I) (x : Full D)
    (h : ∀ d, S.read i d x=0) : Light (S.base.t i) x := by
  have v : Line (S.base.t i) (face x) := by
    apply two (S.base.inj.ne (S.base.diff i))
    · simpa [read,goal,correction] using h (.inl false)
    · simpa [read,goal,correction] using h (.inl true)
  refine ⟨v,?_⟩
  intro d
  have eq := h d
  rw [read,v.vanish,zero_add] at eq
  exact eq

theorem Data.read_linear (S : Data I D) (i : I) (d : Color D)
    (r : ℂ) (h : ∀ k, x k+r*y k=0) :
    S.read i d x+r*S.read i d y=0 := by
  have hx (k) : x k=-(r*y k) := by linear_combination h k
  cases d <;> simp [read,observe,face,correction,hx] <;> ring

theorem Data.read_zero (S : Data I D) (i : I) (d : Color D) :
    S.read i d 0=0 := by
  cases d <;> simp [read,face,observe,correction]

def Band (S : Data I D) (f : Slots I → Full D) : Prop := ∀ j d,
  S.read j d (f (.inl j))+S.slope j d*S.read j d (f (.inr ()))=0

def Supported (S : Data I D) (f : Slots I → Full D) (h : I) : Prop :=
  f (.inr ())=0 ∧ (∀ k, Light (S.base.t k) (f (.inl k))) ∧
    ∀ k, k≠h → f (.inl k)=0

variable {f : Slots I → Full D}

theorem Band.plain (b : Band S f) (h : f (.inr ())=0) (k : I) :
    Light (S.base.t k) (f (.inl k)) := by
  apply S.light
  intro d
  have eq := b k d
  rw [h,S.read_zero,mul_zero,add_zero] at eq
  exact eq

theorem Band.owner (b : Band S f) (i : I) (d : Color D)
    (own : ∀ k, f (.inl i) k + S.slope i d * f (.inr ()) k=0)
    (cols : ∀ l, S.read i d (f l)=0) : Supported S f (S.goal d i) := by
  let g := f (.inr ())
  let h := S.goal d i
  let u := f (.inl h)
  have hg : Light (S.base.t i) g := by
    apply S.light
    intro e
    by_cases he : e=d
    · subst e
      exact cols _
    have lhs : S.read i e (f (.inl i))+S.slope i e*S.read i e g=0 := b i e
    have rhs : S.read i e (f (.inl i))+S.slope i d*S.read i e g=0 :=
      S.read_linear i e _ own
    have aux : (S.slope i e-S.slope i d)*S.read i e g=0 := by
      linear_combination lhs - rhs
    exact (mul_eq_zero.mp aux).resolve_left (sub_ne_zero.mpr ((S.different i).ne he))
  have first : observe (S.base.t h) (S.base.t (S.base.A h)) (face u)=0 := by
    simpa [u,Data.read,Data.goal,correction,S.zero] using b h (.inl false)
  have second : observe (S.base.t h) (S.base.t (S.base.B h)) (face u)+
      observe (S.base.t h) (S.base.t (S.base.B h)) (face g)=0 := by
    simpa [u,g,Data.read,Data.goal,correction,S.one] using b h (.inl true)
  have edge : observe (S.base.t i) (S.base.t h) (face u)-
      observe (S.base.t h) (S.base.t (S.goal d h)) (face u)=
      S.slope h d*(observe (S.base.t h) (S.base.t (S.goal d h)) (face g)-
      observe (S.base.t i) (S.base.t h) (face g)) := by
    have hu : S.read i d u=0 := cols _
    have hv : S.read i d g=0 := cols _
    have hw : S.read h d u+S.slope h d*S.read h d g=0 := b h d
    unfold Data.read at hu hv hw
    change observe (S.base.t i) (S.base.t h) (face u)+correction d u=0 at hu
    change observe (S.base.t i) (S.base.t h) (face g)+correction d g=0 at hv
    linear_combination hu - hw + (S.slope h d)*hv
  obtain ⟨ht,hz,hv⟩ := S.separated i d
  have gone : f (.inr ())=0 :=
    hg.black (gate hg.1 ht hz hv (S.normalize h d) first second edge)
  refine ⟨gone,b.plain gone,?_⟩
  intro k hk
  by_cases e : k=i
  · subst k
    funext c
    have z' := own c
    rw [gone,Pi.zero_apply,mul_zero,add_zero] at z'
    exact z'
  · exact (b.plain gone k).by_read (S:=S) i d
      (S.base.inj.ne e) (S.base.inj.ne hk) (cols _)

#print axioms Light.kill
#print axioms Data.light
#print axioms Band.owner
end
end RectangularH3.Split26.Pair39.Discount.All


/-! The j+1 extra arms kill the star row and read the other rows at
their distinct destinations, with no separate genericity assumptions. -/
namespace RectangularH3.Split26.Pair39.Discount.All
noncomputable section
variable {I D : Type} [Fintype I] {S : Data I D}

theorem isolated {d : Color D} {F : I → Slots I → Full D}
    (h : ∀ i, Supported S (F i) (S.goal d i)) (j : I) (u : Axis D) :
    (∑ i, F i (.inl (S.goal d j)) u) = F j (.inl (S.goal d j)) u := by
  classical
  refine Finset.sum_eq_single j ?_ (by simp)
  intro i _ hi
  exact congrFun ((h i).2.2 (S.goal d j) ((S.goal d).injective.ne hi.symm)) u

theorem kernel (S : Data I D) (F : Rows I D → Slots I → Full D)
    (bands : ∀ y, Band S (F y))
    (first : ∀ d i k, F (.inl (d,i)) (.inl i) k+
      S.slope i d*F (.inl (d,i)) (.inr ()) k=0)
    (third : ∀ d i l, S.read i d (F (.inl (d,i)) l)=0)
    (color : ∀ d l, F (.inr ()) l (.inl d)=∑ i, F (.inl (d,i)) l (.inl d))
    (star : ∀ l, F (.inr ()) l (.inr ())=0) : ∀ y l, F y l=0 := by
  have sup (d : Color D) (i : I) : Supported S (F (.inl (d,i))) (S.goal d i) :=
    (bands _).owner i d (first d i) (third d i)
  have hg : F (.inr ()) (.inr ())=0 := by
    funext c
    rcases c with d|⟨⟩
    · rw [color]
      exact Finset.sum_eq_zero (fun i _ => congrFun (sup d i).1 (.inl d))
    · exact star _
  have spare : ∀ k, F (.inr ()) k=0 := by
    rintro (i|⟨⟩)
    · exact ((bands _).plain hg i).kill (S.base.nz i) (.inr ()) (star _)
    · exact hg
  rintro (⟨d,i⟩|⟨⟩) k
  · rcases k with j|⟨⟩
    · by_cases e : j=S.goal d i
      · subst j
        apply ((sup d i).2.1 _).kill (S.base.nz _) (.inl d)
        rw [← isolated (S:=S) (d:=d) (F:=fun l => F (.inl (d,l))) (sup d) i (.inl d),← color]
        exact congrFun (spare _) (.inl d)
      · exact (sup d i).2.2 j e
    · exact (sup d i).1
  · exact spare k

#print axioms isolated
#print axioms kernel
end
end RectangularH3.Split26.Pair39.Discount.All
