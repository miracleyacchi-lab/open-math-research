import Cases78
import Thin78
namespace RectangularH3.U2Jan.Box78
open Backwards107 Backwards107.YearEnd Reduction980 HalfBox RankTable
set_option maxRecDepth 85000
set_option maxHeartbeats 55000000
set_option Elab.async false

theorem separate_old : Literal4125.allCases.all (fun t=>decide (t.1<25 ∨ t.2.1<4*t.1))=true := by
  decide +kernel

def unpack78 (w:ℕ):Triple := (Aof w,Bof w,Rof w)
def more78 := set78.toFinset.image unpack78
def cases78 := Literal4125.allCases.toFinset ∪ more78

theorem count_more : more78.card=8192 := by
  refine (Finset.card_image_iff.mpr ?_).trans result78.1
  intro x hx y hy eq
  have u:=(result78.2 x (List.mem_toFinset.mp hx)).1
  have v:=(result78.2 y (List.mem_toFinset.mp hy)).1
  exact u.symm.trans ((congrArg (fun t:Triple=>pack t.1 t.2.1 t.2.2) eq).trans v)

theorem separate : Disjoint Literal4125.allCases.toFinset more78 := by
  apply Finset.disjoint_left.mpr
  intro t h q
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp q
  have old:=of_decide_eq_true (List.all_eq_true.mp separate_old _ (List.mem_toFinset.mp h))
  have new:=(result78.2 _ (List.mem_toFinset.mp hw)).2
  have a:=new.1
  have b:=new.2.1
  simp only [unpack78] at old
  omega

theorem count78 : cases78.card=12317 := by
  rw [cases78,Finset.card_union_of_disjoint separate,Literal4125.all4125.1,count_more]

theorem grids78 (a b r:ℕ) (h:(a,b,r)∈cases78) :
    literalFiniteWindow0031 a b r ∧ ¬Half a b r ∧ expected a b (smallRankHigh0225 a b r)=r ∧
    GridSpan a b (smallRankHigh0225 a b r) r := by
  rcases Finset.mem_union.mp h with j|j
  · exact Literal4125.row_valid (List.mem_toFinset.mp j)
  obtain ⟨w,m,eq⟩:=Finset.mem_image.mp j
  simp only [unpack78,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩:=eq
  obtain ⟨_,_,_,p,q,x,g,_⟩:=result78.2 _ (List.mem_toFinset.mp m)
  exact ⟨p,q,x,g⟩

#print axioms separate_old
#print axioms count78
#print axioms grids78
end RectangularH3.U2Jan.Box78

