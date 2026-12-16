import Early36Farey
import Mathlib.Data.ZMod.Basic

/-! A complete feasibility test for independent integer dimension
budgets, for every c≥2 and for an arbitrary number of positive parts. -/
namespace RectangularH3.Middle36.Farey
variable {L E c R s t r m h : ℕ}

def residue (R c : ℕ) := ((R : ZMod c)⁻¹).val

theorem residue_inverse (hc : 1<c) (hg : Nat.Coprime R c) :
    0<residue R c ∧ residue R c<c ∧ R*residue R c=c*(R*residue R c/c)+1 := by
  let : NeZero c := ⟨by omega⟩
  have h₁ : R*residue R c%c=1 := by
    rw [←ZMod.val_natCast,Nat.cast_mul]
    unfold residue
    rw [ZMod.mul_val_inv hg,ZMod.val_one'' (by omega : c≠1)]
  have h₂ := Nat.div_add_mod (R*residue R c) c
  rw [h₁] at h₂
  refine ⟨?_,ZMod.val_lt _,h₂.symm⟩
  by_contra hn
  rw [show residue R c=0 by omega,Nat.mul_zero,Nat.zero_mod] at h₁
  omega

theorem common_divisor (hc : 1<c) (hs : R*L=E*c+s) (hg : ¬Nat.Coprime R c) :
    Allocation L E c R := by
  let g := Nat.gcd R c
  have hg' : 2≤g := by
    have h := Nat.gcd_pos_of_pos_right R (by omega : 0<c)
    unfold Nat.Coprime at hg
    unfold g
    omega
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_right R c
  obtain ⟨r,hr⟩ := Nat.gcd_dvd_left R c
  change c=g*t at ht
  change R=g*r at hr
  have ht' : 0<t := by
    by_contra h
    rw [show t=0 by omega,Nat.mul_zero] at ht
    omega
  have htc : t<c := by have := Nat.mul_le_mul_right t hg';omega
  have hr' : r≤R := by rw [hr];exact Nat.le_mul_of_pos_left r (by omega)
  have h₁ : E*t≤r*L := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<g)
    rw [Nat.mul_left_comm g E,←ht,←Nat.mul_assoc g r L,←hr]
    omega
  refine ⟨t,r,ht',htc,hr',h₁,?_⟩
  have h₂ : c-t=(g-1)*t := by rw [Nat.sub_mul,Nat.one_mul,←ht]
  have h₃ : R-r=(g-1)*r := by rw [Nat.sub_mul,Nat.one_mul,←hr]
  rw [h₂,h₃,Nat.mul_left_comm E (g-1),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h₁

theorem full_iff (hc : 1<c) (hs : R*L=E*c+s) :
    Allocation L E c R ↔ ¬Nat.Coprime R c ∨ L≤s*residue R c := by
  by_cases hg : Nat.Coprime R c
  · obtain ⟨hm,hu,he⟩ := residue_inverse hc hg
    exact (allocation_iff he hs hm hu).trans
      ⟨fun h => .inr h,fun z => z.resolve_left (fun hn => hn hg)⟩
  exact ⟨fun _ => .inl hg,fun _ => common_divisor hc hs hg⟩

def costs (L E : ℕ) (x : ℕ × ℕ) := E*x.1≤x.2*L

def Many (L E c R : ℕ) : Prop :=
  ∃ xs : List (ℕ × ℕ), 2≤xs.length ∧ (xs.map Prod.fst).sum=c ∧
    (xs.map Prod.snd).sum=R ∧ ∀ x∈xs, 0<x.1 ∧ costs L E x

theorem combine {xs : List (ℕ × ℕ)}
    (h : ∀ x∈xs, 0<x.1 ∧ costs L E x) :
    E*(xs.map Prod.fst).sum≤(xs.map Prod.snd).sum*L := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add (h x (by simp)).2
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem many_iff : Many L E c R ↔ Allocation L E c R := by
  constructor
  · rintro ⟨xs,hn,ha,hb,h⟩
    match xs with
    | [] => simp at hn
    | [_] => simp at hn
    | x::y::ys =>
      have hx := h x (by simp)
      have hy := (h y (by simp)).1
      have hh := combine (L:=L) (E:=E) (xs:=y::ys)
        (fun z hz => h z (List.mem_cons_of_mem _ hz))
      simp only [List.map_cons,List.sum_cons] at ha hb hh
      refine ⟨x.1,x.2,hx.1,by omega,by omega,hx.2,?_⟩
      rwa [show c-x.1=y.1+(ys.map Prod.fst).sum by omega,
        show R-x.2=y.2+(ys.map Prod.snd).sum by omega]
  rintro ⟨t,r,ht,hu,hr,h,g⟩
  refine ⟨[(t,r),(c-t,R-r)],by exact le_rfl,by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero];omega,
    by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero];omega,?_⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact ⟨ht,h⟩
  exact ⟨Nat.sub_pos_of_lt hu,g⟩

theorem all_parts (hc : 1<c) (hs : R*L=E*c+s) :
    Many L E c R ↔ ¬Nat.Coprime R c ∨ L≤s*residue R c :=
  many_iff.trans (full_iff hc hs)

#print axioms residue_inverse
#print axioms common_divisor
#print axioms full_iff
#print axioms many_iff
#print axioms all_parts
end RectangularH3.Middle36.Farey
