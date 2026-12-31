import ClaudeBandModel
/-! Cor. 6.60 with the existing models: a partition of the r points into
parts of size w t ≤ b with w t * d ≤ k t * E and Σ k t = r - c.  Each part is
a period group from `primitive1063`; `Gale.grid_of_gale_variable_period1225`
combines them.  The band is existential and holds for every b. -/
open RectangularH3 RectangularH3.U2Sector40 RectangularH3.Gale
namespace RectangularH3.ClaudeU2
set_option Elab.async false
set_option maxHeartbeats 4000000

def partition63 (a b c:ℕ) : Prop :=
  b≤expected a b c ∧ c≤expected a b c ∧
  ∃ (q:ℕ) (w k:Fin q→ℕ), (∑ t, w t)=expected a b c ∧ (∑ t, k t)+c=expected a b c ∧
    ∀ t, 0<k t ∧ w t≤b ∧ w t*(deficit a b c-L a b)≤k t*deficit a b c

def bandPart (a b c:ℕ) : Prop :=
  L a b<deficit a b c ∧ 2≤deficit a b c-L a b ∧ deficit a b c-L a b<b-a+2 ∧
  (precut63 a b c ∨ strong84 a b c) ∧ partition63 a b c

theorem gridPartOf {a b c d E w:ℕ} (model:Model1063 a b (expected a b c) d E w)
    (br:b≤expected a b c) (q:ℕ) (wt kt:Fin q→ℕ) (hw:(∑ t, wt t)=expected a b c)
    (hk:(∑ t, kt t)+c=expected a b c)
    (h:∀ t, 0<kt t ∧ wt t≤b ∧ wt t*d≤kt t*E) :
    GridSpan a b c (expected a b c) := by
  have grp:∀ t, M2TruePeriodGroup6592135 a b (expected a b c) (kt t) (wt t):=
    fun t=>primitive1063 model br (h t).1 (h t).2.1 (h t).2.2
  choose e G x y hg using grp
  exact grid_of_gale_variable_period1225 wt kt hw hk e G (fun t=>⟨x t,y t,hg t⟩)

theorem gridPart {a b c:ℕ} (st:Strict a b c) (h:bandPart a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨lt,hd,small,sup,br,cr,q,wt,kt,hw,hk,hp⟩:=h
  have a4:4≤a:=st.1
  have eq:deficit a b c=L a b+(deficit a b c-L a b):=(Nat.add_sub_of_le lt.le).symm
  rcases sup with ⟨m,w,lo,hi,wu⟩|strong
  · exact gridPartOf (model1063 st a4 eq rfl hd small lo hi wu) br q wt kt hw hk hp
  · exact gridPartOf (lower1084 (w:=0) (model84 st lt hd small strong) (by decide)) br q wt kt hw hk hp

#print axioms gridPart
end RectangularH3.ClaudeU2
