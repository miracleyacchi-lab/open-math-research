import Tables78
namespace RectangularH3.U2Jan.Tables78
open RankTable MultiLedger Endpoint CertificateScope
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
variable {a b c:ℕ}

def Rest (a b c:ℕ) :=
  (a,b,c)∈left ∧ Narrow.Left a b c ∧ PlusPlane.check a b c=false

theorem rest_iff : Endpoint.H2 ↔ ∀ a b c, Rest a b c → Radial a b c (expected a b c) := by
  rw [finite_iff]
  exact ⟨fun h a b c e=>h a b c e.1 e.2.1 e.2.2, fun h a b c x y z=>h a b c ⟨x,y,z⟩⟩

theorem outside (f:finite a b c) (n:Narrow.Left a b c) (v:PlusPlane.check a b c=false)
    (old:(a,b,c)∉Advance157.certified) (new:(a,b,c)∉fresh) : Rest a b c := by
  have m:MultiPlane.check a b c=false:=by
    cases h:MultiPlane.check a b c with
    | false=>rfl
    | true=>exact Bool.noConfusion (v.symm.trans (PlusPlane.extends_check h))
  refine ⟨Finset.mem_sdiff.mpr ⟨RankTable.mem.mpr f,?_⟩,n,v⟩
  intro t
  rcases Finset.mem_union.mp t with u|u
  · rcases Finset.mem_union.mp u with w|w
    · exact Bool.noConfusion (m.symm.trans (List.all_eq_true.mp all_tests.2 _ (List.mem_toFinset.mp w)))
    exact old (List.mem_filter.mp (List.mem_toFinset.mp w)).1
  exact new (List.mem_toFinset.mp u)

theorem minimum (h:Rest a b c) : 2240≤a*b*c := by
  obtain ⟨g,unpaid⟩:=Finset.mem_sdiff.mp h.1
  have v:MultiFinite157.Remaining a b c:=by
    refine ⟨Finset.mem_sdiff.mpr ⟨g,?_⟩,h.2⟩
    intro old
    by_cases hit:MultiLedger.hit (a,b,c)=true
    · exact Bool.noConfusion (h.2.2.symm.trans (PlusPlane.extends_check hit))
    exact unpaid (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr
      (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp old,by simp [hit]⟩))))))
  by_contra! lo
  rcases small (RankTable.mem.mp g) (MultiFinite157.min_volume v) (by omega) with yes|e
  · exact Bool.noConfusion (h.2.2.symm.trans yes)
  rcases List.mem_append.mp e with k|k
  · exact unpaid (Finset.mem_union.mpr (.inr (List.mem_toFinset.mpr k)))
  exact (Finset.mem_sdiff.mp v.1).2 (List.mem_toFinset.mpr k)

theorem edge5 : Rest 5 14 32 := by
  refine outside ?_ ⟨by decide +kernel,?_⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨7,?_⟩
    unfold edgeSeven middle
    dsimp only
    decide +kernel
  rintro ⟨_,_,t,_,z⟩
  rcases z with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> omega

theorem edge7 : Rest 7 10 32 := by
  refine outside ?_ ⟨by decide +kernel,?_⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨7,?_⟩
    unfold edgeSeven middle
    dsimp only
    decide +kernel
  rintro ⟨_,_,t,_,z⟩
  rcases z with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> omega

#print axioms rest_iff
#print axioms minimum
#print axioms edge5
#print axioms edge7
end RectangularH3.U2Jan.Tables78

