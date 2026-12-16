import HWitnessEven

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

def oddHY (j p : Option (Fin 2 × T)) : ℂ :=
  match j,p with
  | none,none => 1
  | some j,some p => evenHY j p
  | _,_ => 0

def oddHParam : SharedVar (Option (Fin 2 × T)) → ℂ :=
  Sum.elim (fun jp => oddHY jp.1 jp.2) (fun _ => 0)

def oddColor : Option (Fin 2 × T) → Fin 2 :=
  fun p => p.elim 0 Prod.fst

private theorem odd_pair_plus (i : T) (f : Option (Fin 2 × T) → ℂ) :
    sharedDot (sharedRel oddHParam (some (some (0,i)))) f = f (some (0,i)) + f (some (1,i)) := by
  classical
  simp [sharedDot,sharedRel,sharedY,oddHParam,oddHY,evenHY,Fintype.sum_option,
    Fintype.sum_prod_type,Fin.sum_univ_two,ite_mul]

private theorem odd_pair_minus (i : T) (f : Option (Fin 2 × T) → ℂ) :
    sharedDot (sharedRel oddHParam (some (some (1,i)))) f = f (some (0,i)) - f (some (1,i)) := by
  classical
  simp [sharedDot,sharedRel,sharedY,oddHParam,oddHY,evenHY,Fintype.sum_option,
    Fintype.sum_prod_type,Fin.sum_univ_two,ite_mul,sub_eq_add_neg]

private theorem odd_ordinary (f : Option (Fin 2 × T) → ℂ) :
    sharedDot (sharedRel oddHParam (some none)) f = f none := by
  classical
  simp [sharedDot,sharedRel,sharedY,oddHParam,oddHY,Fintype.sum_option]

private theorem odd_spare (f : Option (Fin 2 × T) → ℂ)
    (hz : ∀ p, f (some p)=0) :
    sharedDot (sharedRel oddHParam none) f = -(f none) := by
  classical
  simp [sharedDot,sharedRel,sharedY,oddHParam,oddHY,Fintype.sum_option,hz]

theorem odd_h_witness (s : Option (Option (Fin 2 × T)) → ℂ) (hs : Function.Injective s) :
    HKills oddColor s oddHParam := by
  intro h direct radial
  have blocks (i : T) : (fun u d => h (u,some (0,i),d)) = 0 ∧
      (fun u d => h (u,some (1,i),d)) = 0 := by
    apply h_pair_slots (s (some (some (0,i)))) (s (some (some (1,i))))
    · intro H
      exact (by decide : (0 : Fin 2) ≠ 1)
        (congrArg Prod.fst (Option.some.inj (Option.some.inj (hs H))))
    · exact fun u => direct (some (0,i)) u
    · exact fun u => direct (some (1,i)) u
    · intro d
      simpa only [odd_pair_plus] using radial (some (some (0,i))) d
    · intro d
      simpa only [odd_pair_minus] using radial (some (some (1,i))) d
  have hpaired (u d : Fin 2) (p : Fin 2 × T) : h (u,some p,d)=0 := by
    rcases p with ⟨k,i⟩
    fin_cases k
    · exact congrFun (congrFun (blocks i).1 u) d
    · exact congrFun (congrFun (blocks i).2 u) d
  have hunpaired : (fun u d => h (u,none,d)) = 0 :=
    h_odd_slots (s (some none)) (s none)
      (fun h => by cases hs h)
      _ (fun d => by simpa only [odd_ordinary] using radial (some none) d)
      (fun d => by simpa only [odd_spare (fun p => h (0,p,d)) (hpaired 0 d), odd_spare (fun p => h (1,p,d)) (hpaired 1 d)] using radial none d)
  funext ⟨u,p,d⟩
  cases p with
  | none => exact congrFun (congrFun hunpaired u) d
  | some p => exact hpaired u d p

theorem odd_h_open (s : Option (Option (Fin 2 × T)) → ℂ) (hs : Function.Injective s) :
    Contact.Generic (HKills oddColor s) :=
  h_open oddColor s ⟨oddHParam,odd_h_witness s hs⟩

#print axioms odd_h_open
end
end RectangularH3.OneSided
