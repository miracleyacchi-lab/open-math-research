import U2RouteSet78
import U2Body78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2300000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

variable {B:Site} {ι:Type} {v:ℕ}

/-- The values of F outside the shared index set never occur in join. -/
def repeatCols (B:Site) (C0:Fin B.g → C B.K) (j:Fin (B.d+1)) :=
  if h:j.val<B.g then -C0 ⟨j.val,h⟩ else 0

def markCols (B:Site) (C1:Fin B.b → C B.K) : Demand B.q B.f B.b → C B.K :=
  Sum.elim (fun _=>0) (fun p=>Fin.cases 0 (fun k=> -C1 k) p.2)

theorem repeat_at (h:B.Ok) (C0:Fin B.g → C B.K) (j:Fin B.g) :
    repeatCols B C0 (Fin.castLE h.adj j)= -C0 j := by
  simp [repeatCols]

theorem marked_at (A:Local ℂ B) (Y:Points B ι v → C B.K)
    (C1:Fin B.b → C B.K) (h:A.Y=markCols B C1) (i:Fin B.f) (j:Fin B.b) :
    rightAt A Y (.inr (i,j.succ))= -C1 j := by
  simp [rightAt,h,markCols]

theorem ordinary_at (A:Local ℂ B) (Y:Points B ι v → C B.K) (i:Fin B.f) :
    rightAt A Y (.inr (i,0))= Y (.inr (.inr (.inl i))) := by
  simp [rightAt]

theorem truncation (h:B.Ok) (e:B.e=1) (j:Fin B.d) :
    (Sum.inr (⟨B.p,by unfold Site.P;omega⟩,j):Main B.P B.d)∈B.omitAt h ↔
      B.d-B.r≤j.val := by
  have:=h.ker
  rw [Site.omitAt,dif_pos e,Finset.mem_image]
  constructor
  · rintro ⟨i,_,eq⟩
    simp only [Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff] at eq
    omega
  intro le
  refine ⟨⟨j.val-(B.d-B.r),by omega⟩,Finset.mem_univ _,?_⟩
  rw [Sum.inr.injEq,Prod.mk.injEq]
  exact ⟨rfl, Fin.ext (Nat.add_sub_of_le le)⟩

def links (h:B.Ok) (A:Local ℂ B) (C0:Fin B.g → C B.K) (C1:Fin B.b → C B.K) :=
  LinearIndependent ℂ C0 ∧ LinearIndependent ℂ C1 ∧
  (∀ l:Fin B.g, A.M.f (Fin.castLE h.adj l)= -C0 l) ∧
  (∀ {ι:Type} {v:ℕ} (Y:Points B ι v → C B.K) (i:Fin B.f) (j:Fin B.b),
    rightAt A Y (.inr (i,j.succ))= -C1 j)

theorem give_links (h:B.Ok) (A:Local ℂ B) (C0:Fin B.g → C B.K) (C1:Fin B.b → C B.K)
    (c0:LinearIndependent ℂ C0) (c1:LinearIndependent ℂ C1)
    (e:A.M.f=repeatCols B C0) (f:A.Y=markCols B C1) :
    links h A C0 C1 :=
  ⟨c0,c1,fun j=>by rw [e,repeat_at h],fun Y i j=>marked_at A Y C1 f i j⟩

#print axioms truncation
#print axioms give_links
#print axioms ordinary_at
end
end RectangularH3.U2Jan.High77
