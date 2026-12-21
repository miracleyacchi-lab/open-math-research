import LinkedQuotient1920
import LinkedStencil1920
import D8AllPhysicalArms1624

namespace RectangularH3.D8Arm1552
open Gale D8Coordinate1522 Case3aD8Gale Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

/-- A repeated owner label carries a separate unknown in its own row. -/
abbrev LField1920 := ZMod 1009
def linkedCorePos1920 (j : Fin 6) : Fin 57 := ⟨j.val+1, by have := j.isLt; omega⟩
def linkedAltPos1920 (i : Fin 8) : Fin 57 := ⟨i.val+7, by have := i.isLt; omega⟩
def linkedPos1920 : LinkedIndex1920 → Fin 57
  | .inl _ => 0
  | .inr (_,.inl j) => linkedCorePos1920 j
  | .inr (t,.inr _) => linkedAltPos1920 t
def linkedH1920 (r : LinkedIndex1920) : Matrix (Fin 57) (Fin 8) LField1920 :=
  sharedH (linkedPos1920 r)
def linkedCore1920 : Matrix (Fin 57) (Fin 6 × Fin 8) LField1920 :=
  fun i (j,k) => sharedH (linkedCorePos1920 j) i k
def linkedAlt1920 (t : Fin 8) : Matrix (Fin 57) (Fin 8) LField1920 :=
  sharedH (linkedAltPos1920 t)

/-- Fixed-configuration §6.144 linked-15 endpoint. Row-owner variables
are independent although six physical marks are used in every row. -/
theorem linked_actual_gale_of_quotient1920
    (Q : Matrix (Fin 9) (Fin 57) LField1920) (L : Matrix (Fin 8) (Fin 9) LField1920)
    (hc : Function.Injective linkedCore1920.mulVec) (hqc : Q*linkedCore1920 = 0)
    (hb : ∀ t, Function.Injective (Q * linkedAlt1920 t).mulVec)
    (hlu : ∀ t j, (L * (Q * linkedAlt1920 t)) t j = 0)
    (hs : Function.Injective (L * (Q * sharedH 0)).mulVec) :
    GaleDirect (rawMark ∘ linkedPos1920) (fun t j => (linkedL1920 t j : ℂ))
      (fun p i => (actualX p i : ℂ)) (fun p j => (actualY p j : ℂ)) := by
  apply actual_gale_of_mod_injective1353 (p := 1009)
  refine actual_gale_inj_of_factored1422 (rawMark ∘ linkedPos1920)
    linkedL1920 actualX actualY fullN linkedH1920 pick
    free_pick1522 actual_pair_kernel1522 (fun t => all_physical_arms1624 (linkedPos1920 t)) ?_
  intro u v huv
  let k := u-v
  have hz : (galeReduced1422 linkedL1920 linkedH1920).mulVec k = 0 := by
    change (galeReduced1422 linkedL1920 linkedH1920).mulVec (u-v) = 0
    rw [Matrix.mulVec_sub, huv, sub_self]
  have he (t : Fin 8) :
      (sharedH 0).mulVec (fun j => k (.inl (),j)) +
        linkedCore1920.mulVec (fun (j,i) => k (.inr (t,.inl j),i)) +
        (linkedAlt1920 t).mulVec (fun j => k (.inr (t,.inr ()),j)) = 0 := by
    funext e
    have H := Gale.linked_reduced_row1920 linkedH1920 k t e
    exact H.symm.trans (congrFun hz (t,e))
  obtain ⟨h0,h1,h2⟩ := linked_zero_of_quotient1920
    linkedCore1920 (sharedH 0) linkedAlt1920 Q L hc hqc hb hlu hs
    (fun j => k (.inl (),j)) (fun t j => k (.inr (t,.inr ()),j))
    (fun t (j,i) => k (.inr (t,.inl j),i)) he
  apply sub_eq_zero.mp
  change k = 0
  funext ⟨s,j⟩
  rcases s with _ | ⟨t,i|_⟩
  · exact congrFun h0 j
  · exact congrFun (congrFun h2 t) (i,j)
  · exact congrFun (congrFun h1 t) j

#print axioms linked_actual_gale_of_quotient1920
end RectangularH3.D8Arm1552
