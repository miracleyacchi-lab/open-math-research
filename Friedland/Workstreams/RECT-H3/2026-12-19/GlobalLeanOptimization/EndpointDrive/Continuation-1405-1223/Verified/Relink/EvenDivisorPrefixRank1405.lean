import EvenDivisorPrefixTest1405
import EvenDivisorPrefixTail1405
import FourActualRootRoster1405
namespace RectangularH3.Four.V24
open RectangularH3.EvenDivisor
open Matrix Polynomial Equiv
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- Underfilled last receiver in V24 §6.159: the actual J intervals
give exactly J*m independent conditions. The same selected t/ζ is
used for every interval. The missing tail coordinates are not extra
assumptions, but are used to prove injectivity of the completed square
test; projecting the square isomorphism gives the desired surjection. -/
theorem partial_receiver_surj1405 {l q v k J : ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hJ:0<J)
    (hLen:J*(q*l+v)≤k*l) :
    ∃ (t:Fin (q*l+v)→ℂ) (ζ:Fin (q*l+v)→Fin l→ℂ),
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      Function.Surjective (prefixTest1405 k l (q*l+v) J t ζ) := by
  classical
  obtain ⟨β,t,ζ,hβ,hti,ht0,hζ,hinterp⟩ := actual_root_roster1405 hq hvl
  let m:=q*l+v
  let e:=J*m
  let T : (Fin (k*l)→ℂ) →ₗ[ℂ] (Fin (k*l-e)→ℂ) :=
    { toFun:=fun X i=>X ⟨e+i.val,by have:=i.isLt;change e≤k*l at hLen;omega⟩
      map_add':=by intros; rfl
      map_smul':=by intros; rfl }
  let C := prefixTest1405 k l m J t ζ
  let A := C.prod T
  have hA : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro X hX
    have hc : C X=0 := congrArg Prod.fst (LinearMap.mem_ker.mp hX)
    have ht : T X=0 := congrArg Prod.snd (LinearMap.mem_ker.mp hX)
    let X₀:=flatColumns1405 k l X
    have hTest (i:ℕ) (hi:i<J) : ∃ g:Fin l→ℂ[X],
        (cyclicPolyMatrix1338 (cyclicShiftPerm1338 hvl) β (carryDegrees1338 l q v))*ᵥg=
        intervalPoly1338 X₀ (i*m/l) (intervalWidth1338 l (i*m) ((i+1)*m)) := by
      let f:=intervalPoly1338 X₀ (i*m/l) (intervalWidth1338 l (i*m) ((i+1)*m))
      have htc (u:Fin m) : dotProduct (ζ u) (fun x=>(f x).eval (t u))=0 := by
        have hh:=congrFun hc (⟨i,hi⟩,u)
        rw [prefix_test_readback1405] at hh
        exact hh
      obtain ⟨g,hg,_⟩:=hinterp f _ htc (interval_poly_degree1338 X₀ _ _)
      exact ⟨g,hg⟩
    have hTail (r:ℕ) (hr:r<k) (x:Fin l) (hx:e≤r*l+x.val) : X₀ r x=0 := by
      have hlt : r*l+x.val<k*l := by
        have h1 : (r+1)*l≤k*l := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul,one_mul] at h1
        omega
      let j : Fin (k*l-e):=⟨r*l+x.val-e,by omega⟩
      have hh:=congrFun ht j
      change X ⟨e+j.val,_⟩=0 at hh
      have he : e+j.val=r*l+x.val := by dsimp [j];omega
      change flatColumns1405 k l X r x=0
      rw [flatColumns1405,dif_pos hlt]
      convert hh using 1
      congr 1
      exact Fin.ext he.symm
    have hz := interval_prefix_tail_zero1405 hl hq hv hvl hJ hLen
      (cyclicShiftPerm1338 hvl) (cyclic_shift_val1338 hvl) β hβ X₀ hTest hTail
    funext p
    change X p=0
    let r:=p.val/l
    let x:Fin l:=⟨p.val%l,Nat.mod_lt _ hl⟩
    have hr:r<k := (Nat.div_lt_iff_lt_mul hl).mpr p.isLt
    have he : r*l+x.val=p.val := by
      dsimp [r,x]
      rw [Nat.mul_comm (p.val/l) l]
      have hh:=Nat.mod_add_div p.val l
      omega
    have hh:=hz r hr x
    change flatColumns1405 k l X r x=0 at hh
    rw [flatColumns1405,dif_pos (by rw [he];exact p.isLt)] at hh
    convert hh using 1
    congr 1
    exact Fin.ext he.symm
  have hdim : Module.finrank ℂ (Fin (k*l)→ℂ)=
      Module.finrank ℂ ((Fin J×Fin m→ℂ)×(Fin (k*l-e)→ℂ)) := by
    simp [Module.finrank_prod,Fintype.card_prod,e,m]
    omega
  have hSurj:= (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hA
  refine ⟨t,ζ,hti,ht0,hζ,?_⟩
  intro z
  obtain ⟨X,hX⟩:=hSurj (z,0)
  exact ⟨X,congrArg Prod.fst hX⟩

#print axioms partial_receiver_surj1405
end
end RectangularH3.Four.V24
