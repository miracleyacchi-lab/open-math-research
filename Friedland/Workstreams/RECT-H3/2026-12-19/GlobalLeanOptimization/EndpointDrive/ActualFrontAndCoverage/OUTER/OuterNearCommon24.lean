import OuterNearLiteralChartLocal
import OuterNearActualGrouping

namespace RectangularH3.PaperOuter44.Receiver
open Matrix MvPolynomial
noncomputable section

/-- All 24 actual third groups now use one slope, speed, zero-sum
charge array and middle projection on the same M source labels.
Each group can pick its own square minor in the K middle quotient. -/
theorem near_common_24_source
    {M K d : ℕ} (hM : 5000≤M) (hK : M≤K+6) (hd : d≤6) :
    ∃ (s v : Fin M → ℂ) (w : Fin d → Fin M → ℂ) (Y : Fin K → Fin M → ℂ),
      Function.Injective s ∧ (∀ u, ∑ j,w u j=0) ∧
      ∀ g : Fin 24, ∃ q : CollisionIndex (nearGroup M g) (Fin d) ↪ Fin K,
        (nearGroupBlock Subtype.val q s v w Y).det ≠ 0 := by
  classical
  choose e he hcard using fun g : Fin 24 => near_actual_group_sites hM hK hd g
  have hq (g : Fin 24) :
      Nonempty (CollisionIndex (nearGroup M g) (Fin d) ↪ Fin K) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [CollisionIndex,Nat.add_mul,Nat.add_comm] using hcard g
  let q (g : Fin 24) := Classical.choice (hq g)
  let j₀ : Fin M := ⟨0,by omega⟩
  let s := nearSourceSlope (W:=Fin d) (K:=Fin K) (J:=Fin M)
  let v := nearSourceSpeed (W:=Fin d) (K:=Fin K) (J:=Fin M)
  let w := nearSourceCharge (W:=Fin d) (K:=Fin K) j₀
  let Y := nearSourceProjection (W:=Fin d) (K:=Fin K) (J:=Fin M)
  let er (g : Fin 24) := (literalSites (e g)).evaluation
  have hloc (g : Fin 24) := near_literal_chart_local (e g) (q g) j₀
  obtain ⟨x₀,hx₀,_⟩ := hloc (0:Fin 24)
  obtain ⟨x,hx,hall⟩ := near_common_group_det er (fun g => q g) s v w Y
    ⟨x₀,hx₀⟩ hloc
  refine ⟨eval x ∘ s,eval x ∘ v,fun u => eval x ∘ w u,
    fun k => eval x ∘ Y k,hx,?_,?_⟩
  · intro u
    have hsum := near_source_charge_sum (K:=Fin K) j₀ u
    simpa only [w,Function.comp_apply,map_sum,map_zero]
      using congrArg (eval x) hsum
  · intro g
    refine ⟨q g,?_⟩
    have he' : er g = Subtype.val := funext (he g)
    simpa only [he'] using hall g

#print axioms near_common_24_source
end
end RectangularH3.PaperOuter44.Receiver
