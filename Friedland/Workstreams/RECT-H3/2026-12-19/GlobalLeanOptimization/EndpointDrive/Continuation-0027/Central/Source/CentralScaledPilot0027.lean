import CentralProofPilot0005

namespace RectangularH3.V21Windows

def fullFifthBox0027 : Rect := ⟨2000,2127,1800,1927⟩

theorem full_fifth_box_checked0027 :
    checkCentral (centralLeaf0005 false (List.range 25)) 25 fullFifthBox0027 (.leaf 5)=true := by
  decide +kernel

/-- Arithmetic only, but unrestricted in the actual rank remainder. -/
theorem full_fifth_box_all_residues0027 :
    ∀ b t, OnRect 25 fullFifthBox0027 b t → FifthResidueArithmetic0005 25 b t := by
  intro b t hR
  have hn : actualH0005 25 b t ∈ List.range 25 := by
    rw [List.mem_range]
    unfold actualH0005
    exact Nat.mod_lt _ (by decide)
  rcases central_tree_reflect0005 false (List.range 25) 25 fullFifthBox0027 (.leaf 5)
      full_fifth_box_checked0027 b t hR hn with hf|hf
  · cases hf.1
  · exact hf

def largeFirstBox0027 : Rect := ⟨1300,1427,150,277⟩

theorem first_128_box_checked0027 :
    checkCentral firstOnly0005 200 largeFirstBox0027 (.byT 213 (.leaf 1) (.leaf 1))=true := by
  decide +kernel

theorem first_128_box_sound0027 :
    ∀ b t, OnRect 200 largeFirstBox0027 b t → FirstArithmetic0005 200 b t := by
  intro b t h
  refine checkCentral_sound2320 firstOnly0005 (fun _ _ _ => True)
    FirstArithmetic0005 ?_ 200 (.byT 213 (.leaf 1) (.leaf 1)) largeFirstBox0027
      first_128_box_checked0027 b t h trivial
  intro a R g hg b t hb _
  by_cases he : g=1
  · have hg' : firstCheck0005 a R=true := by simpa [firstOnly0005,he] using hg
    have hf : 25≤a ∧ 0<R.b₀ ∧ 4≤centralS a R.b₀ R.t₁ ∧
        sideL a R.b₁≤centralS a R.b₀ R.t₁*(centralS a R.b₀ R.t₁+1) :=
      of_decide_eq_true hg'
    exact central_first_rect2320 a R hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 hb
  · simp [firstOnly0005,he] at hg

#print axioms full_fifth_box_all_residues0027
#print axioms first_128_box_sound0027

end RectangularH3.V21Windows
