import X2ConcreteOutNext2033
import X2SamePairCotypeTop1444
namespace RectangularH3.X2
open LinearMap Module Submodule
variable {k A B H I : Type*} [Field k] [Infinite k]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [AddCommGroup A] [Module k A] [FiniteDimensional k A]
  [AddCommGroup B] [Module k B] [FiniteDimensional k B]

/-- Build the exact outgoing plane through the selected marked kernel,
   keeping both donors and all frame coordinates unchanged. -/
theorem x2_marked_short_tops0411
    (Ui Ug Next : Submodule k H) (P : H→ₗ[k](I→k))
    (Jp : A→ₗ[k] H) (Jj : B→ₗ[k] H)
    (W N : Submodule k A) (Wj : Submodule k B)
    (d m dNext dOut dj : ℕ)
    (hPU : P.ker=Ug) (hGap : finrank k Ui≤finrank k Ug+1)
    (hJpI : Function.Injective Jp) (hJpR : Jp.range=Ui)
    (hNextK : (Next.mkQ.comp Jp).ker=W)
    (hW : finrank k W=d) (hN : finrank k N=m)
    (hNextDim : finrank k Next=dNext)
    (hNext : dNext=d+(finrank k H-finrank k Ui))
    (hOut : dOut=m+(finrank k H-finrank k Ui))
    (hNZ : finrank k Ug<finrank k Ui→∃ x∈N,P (Jp x)≠0)
    (hJI : Function.Injective Jj) (hY : Function.Surjective (P.comp Jj))
    (hJK : (Ui.mkQ.comp Jj).ker=Wj)
    (hWj : finrank k Wj=dj)
    (hDimj : finrank k B-dj=finrank k (H⧸Ui)) :
    Ui⊔Next=⊤ ∧ Jj.range⊔Ui=⊤ ∧ Jj.range⊔Ug=⊤ ∧
      ∃ Out : Submodule k H, finrank k Out=dOut ∧
        (Out.mkQ.comp Jp).ker=N ∧ Out⊔Ui=⊤ ∧ Out⊔Ug=⊤ := by
  let Y := P.comp Jp
  have hRank : finrank k Ui≤finrank k Ug+finrank k (N.map Y) := by
    by_cases hp : finrank k Ug<finrank k Ui
    · obtain ⟨x,hx,hxY⟩ := hNZ hp
      have hNz : 0<finrank k (N.map Y) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨Y x,⟨x,hx,rfl⟩⟩,fun h=>hxY (congrArg Subtype.val h)⟩
      omega
    · omega
  obtain ⟨Out,ho,hOutK,hOutUi,hOutUg⟩ :=
    x2_concrete_out_next2033 Ui Ug N Jp hJpI hJpR P hPU Y rfl hRank
  have hoDim : finrank k Out=dOut := by rw [ho,hN,←hOut]
  have hUiNext : Ui⊔Next=⊤ := by
    apply same_owner_cotype_top_of_exact_dim1444 Ui Next Jp hJpI hJpR _ hNextK
    rw [hW,hNextDim,hNext]
    have hle := Submodule.finrank_le Ui
    omega
  have hJjUi : Jj.range⊔Ui=⊤ := by
    apply same_owner_cotype_top_of_exact_dim1444 Jj.range Ui Jj hJI rfl Wj hJK
    rw [LinearMap.finrank_range_of_inj hJI,hWj]
    have h₂ := Ui.finrank_quotient_add_finrank
    have hle : dj≤finrank k B := by
      rw [←hWj]; exact Submodule.finrank_le Wj
    omega
  have hJjUg : Jj.range⊔Ug=⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,hy⟩ := hY (P x)
    change P (Jj y)=P x at hy
    refine Submodule.mem_sup.mpr ⟨Jj y,⟨y,rfl⟩,x-Jj y,?_,?_⟩
    · rw [←hPU]
      change P (x-Jj y)=0
      rw [map_sub,hy,sub_self]
    · rw [add_comm,sub_add_cancel]
  exact ⟨hUiNext,hJjUi,hJjUg,Out,hoDim,hOutK,hOutUi,hOutUg⟩
#print axioms x2_marked_short_tops0411
end RectangularH3.X2
