import ShearRotate34
import ShearStrip33
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear.Profile
noncomputable section
variable {s d f h u l : ℕ}

def Tail (P : Profile s d f h) (a : Fin s) (j : Fin l → Col s d f) (S : Lab s d f) :=
  P.Prepared a S → Owned a S → FullHead a S ∧ ∀ i, Done S (j i)

/-- A complete residual column with a pair of distinct reservations is
rotated around one unpaid head tag. The number of residual columns
can equal the number of unpaid tags. -/
theorem all_twos (P : Profile s d f h) (a : Fin s) (hs : 5≤s)
    (he : s=d+3*u+2) (j : Fin h → Col s d f) :
    Pack (h*(d+u*2+2)) (P.Tail a j) := by
  have K := Pack.each (fun k : Fin h => P.rotate_two a hs he k (j k))
  rw [Fintype.card_fin] at K
  exact K.map (fun _ h B H => ⟨(B H).2.2 (fun k => (h k B H).1),fun k => (h k B H).2⟩)

theorem one_twos (P : Profile s d f 2) (a : Fin s) (hs : 5≤s)
    (he : s=d+3*u+2) (j : Fin 1 → Col s d f) :
    Pack (d+u*2+2+1) (P.Tail a j) := by
  apply ((P.rotate_two a hs he 0 (j 0)).zip (P.V 1).single).map
  rintro S ⟨p,q⟩ B H
  refine ⟨(B H).2.2 ?_,fun i => ?_⟩
  · intro k
    fin_cases k
    · exact (p B H).1
    · exact q
  rw [Subsingleton.elim i 0]
  exact (p B H).2

theorem two_singles (P : Profile s d f 2) (a : Fin s) (hs : 5≤s)
    (he : s=d+3*u+1) (j : Fin 2 → Col s d f) :
    Pack (d+u*2+2+(d+u*2+1)) (P.Tail a j) := by
  obtain ⟨p,n,_⟩ := P.palette a hs
  have K := solo a (p false) (fun e => n ⟨false,e.symm⟩) he (j 1)
  apply ((P.rotate_single a hs he (j 0)).zip K).map
  rintro S ⟨r,t⟩ B H
  refine ⟨(r B H).1,?_⟩
  intro i
  fin_cases i
  · exact (r B H).2
  · exact t H

theorem tail_singles (P : Profile s d f h) (a : Fin s) (hs : 5≤s)
    (he : s=d+3*u+1) (j : Fin l → Col s d f)
    (hh : h≤2) (hl : l≤2) (hg : 3≤h+l) :
    ∃ k, 3*k≤2*h+l*(2*s+d)+2 ∧ Pack k (P.Tail a j) := by
  rcases (show h=1 ∨ h=2 by omega) with e|e <;> subst h
  · have e : l=2 := by omega
    subst l
    let z : Bool → Fin 2 := fun b => if b then 1 else 0
    have K := P.rotate_singles a hs he (j ∘ z)
    refine ⟨_,by omega,K.map ?_⟩
    intro S g B H
    refine ⟨(g B H).1,?_⟩
    intro i
    fin_cases i
    · exact (g B H).2 false
    · exact (g B H).2 true
  rcases (show l=1 ∨ l=2 by omega) with e|e <;> subst l
  · refine ⟨_,by omega,(P.rotate_single a hs he (j 0)).map ?_⟩
    intro S g B H
    exact ⟨(g B H).1,fun i => by rw [Subsingleton.elim i 0];exact (g B H).2⟩
  exact ⟨_,by omega,P.two_singles a hs he j⟩

theorem tail_twos (P : Profile s d f h) (a : Fin s) (hs : 5≤s)
    (he : s=d+3*u+2) (j : Fin l → Col s d f)
    (hh : h≤2) (hl : l≤2) (hg : 3≤h+(l*2)%3) :
    ∃ k, 3*k≤2*h+l*(2*s+d)+2 ∧ Pack k (P.Tail a j) := by
  rcases (show h=1 ∨ h=2 by omega) with e|e <;> subst h
  · have e : l=1 := by omega
    subst l
    exact ⟨_,by omega,P.all_twos a hs he j⟩
  rcases (show l=1 ∨ l=2 by omega) with e|e <;> subst l
  · exact ⟨_,by omega,P.one_twos a hs he j⟩
  exact ⟨_,by omega,P.all_twos a hs he j⟩

#print axioms tail_singles
#print axioms tail_twos
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear.Profile
