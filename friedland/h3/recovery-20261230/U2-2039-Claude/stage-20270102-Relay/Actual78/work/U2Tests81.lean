import U2Previous81
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 4500000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Flex81
open Pieces80
open Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly

variable {σ:Type} {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)



variable (L:Trial (instanceTable a b t) a (site (instanceTable a b t) z i.val).K)


def Tests :=
  ∀ i:Fin a, ∃ (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val),
    Addresses u E i hp ∧ ∀I,Slim D u Y E W i h hp I → TryOne D u Y E W i h hp I

variable (V:Data n b c ℂ) (x:Coord → ℂ)
    (D:Assembly (instanceTable a b t) a b z (blocks u V.A)) (W:D.Bases)

theorem equivalence (test:ChecksRep (instanceTable a b t) a z) (reg:Regular V.A)
    (slots:SlotsOf (instanceTable a b t) a n u) (eq:Y=D.rebase u V.A)
    (cs:Charts78 u V x Y E) (fl:D.Flexible) :
    QuotientTests D u V.A E W ↔ Tests D u V.A E W := by
  have one (j:Fin a) (h:(site (instanceTable a b t) z j.val).Ok)
      (hp:(site (instanceTable a b t) z j.val).P≤((instanceTable a b t)).M j.val) (adr:Addresses u E j hp) :=
    previous_iff D u V.A E W j h hp slots (cs j).2.1.1
      (by rw [←eq];exact all_onto u V x Y E test reg cs j) fl adr test
  constructor
  · intro r j
    obtain ⟨hj,pj,e,g⟩:=r j
    exact ⟨hj,pj,e,(one j hj pj e).mp g⟩
  intro r j
  obtain ⟨hj,pj,e,g⟩:=r j
  exact ⟨hj,pj,e,(one j hj pj e).mpr g⟩

theorem together (ha:3≤a) (test:ChecksRep (instanceTable a b t) a z) (reg:Regular V.A)
    (slots:SlotsOf (instanceTable a b t) a n u) (lg:D.Large) (eq:Y=D.rebase u V.A)
    (cs:Charts78 u V x Y E) (run:D.Routed u Y E W) (fl:D.Flexible)
    (tests:Tests D u V.A E W) : Glue78.Relax.Realized u V x D E W := by
  have q:=(equivalence u Y E V x D W test reg slots eq cs fl).mpr tests
  have ker (i:Fin a):LinearMap.ker (Pic E (D.rebase u V.A) i)=blocks u V.A (killedGroup i):=by
    obtain ⟨_,_,_,_,k⟩:=cs i
    rw [←eq];exact k
  have t:=from_quotient D u V.A E W slots (fun j=>(cs j).2.1.1) ker q
  exact Glue78.Relax.simultaneous78 u V x D Y E W ha test reg slots lg eq cs run
    ((whole_iff D u V.A E W).mp t)

#print axioms equivalence
#print axioms together

end Flex81
end
end RectangularH3.U2Jan.High77

