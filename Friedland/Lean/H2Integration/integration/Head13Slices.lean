import Head13Words
namespace ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
open Matrix HeadCoreFiniteKernel
open _root_.Friedland.Word.Multiplication.RectProduct
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def testU (w : HeadWords) (i : Fin 8) (j : Fin 416) : Bool :=
  let A := modM (localMatrix (a:=13) (h:=7) (k:=17) HeadCoreAnchor13_23.data i)
  check ((border (b:=416) (c:=637) A).transpose j) (w.U i)
    ((1 : Matrix (Fin 416) (Fin 416) F).transpose j)

def testV (w : HeadWords) (i : Fin 8) (j : Fin 416) : Bool :=
  let A := modM (localMatrix (a:=13) (h:=7) (k:=17) HeadCoreAnchor13_23.data i)
  check ((border (b:=416) (c:=637) A).transpose j) (w.V i)
    ((0 : Matrix (Fin 55) (Fin 416) F).transpose j)

def testR (w : HeadWords) (i : Fin 8) (j : Fin 637) : Bool :=
  let A := modM (localMatrix (a:=13) (h:=7) (k:=17) HeadCoreAnchor13_23.data i)
  check ((center (b:=416) (c:=637) A).transpose j) (w.V i) (unpacked 55 (w.R i) j)

def testZ (w : HeadWords) (j : Fin 637) : Bool :=
  let C := modM (coreMatrix (a:=13) (q:=8) (h:=7) (k:=17) HeadCoreAnchor13_23.data)
  let R := fun i => (unpacked 55 (w.R i)).transpose
  check ((reduced C R).transpose j) w.Z ((1 : Matrix (Fin 637) (Fin 637) F).transpose j)

/-- Every column occurs exactly once. The two sizes are 32 × 13 and 49 × 13. -/
def Pass {n : ℕ} (f : Fin (n*13) → Bool) :=
  ∀ b : Fin n, ∀ j : Fin 13, f (finProdFinEquiv (b,j))=true

theorem Pass.all {n : ℕ} {f : Fin (n*13) → Bool} (h : Pass f) :
    ∀ j,f j=true := by
  intro j
  obtain ⟨⟨r,t⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 13 ≃ _).surjective j
  exact h r t

theorem by_columns (w : HeadWords)
    (hu : ∀ i,Pass (n:=32) (testU w i)) (hv : ∀ i,Pass (n:=32) (testV w i))
    (hr : ∀ i,Pass (n:=49) (testR w i)) (hz : Pass (n:=49) (testZ w)) :
    SquareWidthAnchors.BoundedSquare 13 23 := by
  exact width_of_words w ⟨fun i => (hu i).all,fun i => (hv i).all,fun i => (hr i).all,hz.all⟩
#print axioms by_columns
end
end ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort
