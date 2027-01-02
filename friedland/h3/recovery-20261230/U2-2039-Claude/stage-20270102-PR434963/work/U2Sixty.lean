import U2ExactCover
import U2Grid1559
import U2P6_10_26
import U2BandBlocks
import U2FreePatch

namespace RectangularH3.U2Jan.Expanded
open CertificateScope RankTable Endpoint
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
variable {a b c : ℕ}

def sixty : List Triple := (6,10,26)::Check1559.table
theorem count : sixty.length=60 ∧ sixty.Nodup := by decide +kernel
theorem admitted : sixty.all admits=true := by decide +kernel
theorem limitOK : Check1559.table.all (fun p => decide (p.1*p.2.1*p.2.2≤1559))=true :=
  by decide +kernel

theorem valid (h : (a,b,c)∈sixty) : finite a b c := by
  have he := List.all_eq_true.mp admitted _ h
  unfold admits at he
  dsimp only at he
  obtain ⟨lo,up,ab,bd,dd,eq,rv⟩ := of_decide_eq_true he
  obtain ⟨ht,hq,h1,h2,h3,h4,h5,h6⟩ := rv
  rw [←eq] at h1 h2 h3 h4 h6
  exact ⟨_,lo,up,ab,bd,dd,ht,hq,eq,h1,h2,h3,h4,h5,h6⟩

theorem proved (h : (a,b,c)∈sixty) : GridSpan a b c (expected a b c) := by
  have ok := valid h
  rcases List.mem_cons.mp h with eq|h1
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact Binary.packed_grid (a:=6) (b:=10) (c:=26) (r:=39) (by decide) Binary.pass6_10_26
  exact Check1559.grid ok (of_decide_eq_true (List.all_eq_true.mp limitOK _ h1))

def rest : Finset Triple := RankTable.whole \ sixty.toFinset

theorem rest_count : rest.card=55958 := by
  have sub : sixty.toFinset ⊆ RankTable.whole := by
    rintro ⟨a,b,c⟩ h
    exact RankTable.mem.mpr (valid (List.mem_toFinset.mp h))
  rw [rest,Finset.card_sdiff_of_subset sub,RankTable.exact_count,List.toFinset_card_of_nodup count.2,count.1]

theorem small (h : finite a b c) (v : a*b*c≤1559) : (a,b,c)∈sixty :=
  List.mem_cons.mpr (.inr (Check1559.inside h v))

theorem minVol (h : (a,b,c)∈rest) : 1560≤a*b*c := by
  obtain ⟨e,f⟩ := Finset.mem_sdiff.mp h
  exact Nat.lt_of_not_ge (fun v => f (List.mem_toFinset.mpr (small (RankTable.mem.mp e) v)))

theorem reduction :
    Endpoint.H2 ↔ (∀ a b c, (a,b,c)∈rest → Narrow.Left a b c → Radial a b c (expected a b c)) := by
  rw [as_table]
  constructor
  · exact fun h a b c u _ => equivalence.mpr (h a b c (RankTable.mem.mp (Finset.mem_sdiff.mp u).1))
  intro h a b c f
  by_cases ok : (a,b,c)∈sixty
  · exact proved ok
  have inRest : (a,b,c)∈rest :=
    Finset.mem_sdiff.mpr ⟨RankTable.mem.mpr f,fun e => ok (List.mem_toFinset.mp e)⟩
  exact Narrow.reduce (fun bad => equivalence.mp (h _ _ _ inRest bad))

theorem all_sixty :
    sixty.toFinset.card=60 ∧ rest.card=55958 ∧
    ∀ a b c, (a,b,c)∈sixty → (a,b,c)∈RankTable.whole ∧ Radial a b c (expected a b c) :=
  ⟨(List.toFinset_card_of_nodup count.2).trans count.1,rest_count,
    fun _ _ _ h => ⟨RankTable.mem.mpr (valid h),equivalence.mpr (proved h)⟩⟩

#print axioms all_sixty
#print axioms reduction
#print axioms minVol
#print axioms Repeat.lemma810
#print axioms Uniform.all_inputs
#print axioms Window.by_windows
#print axioms Interpolate.simultaneous_free
end RectangularH3.U2Jan.Expanded
