import U1ActualN4UnrestrictedFloorOnlyFiveExactPairsAndTheirTrueSaturatedFourPolarsDec27
import M2EffectiveFloorBudget2135
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale RectangularH3.Gale.RawArbitraryFieldDimensionDec26 Module
open scoped BigOperators
noncomputable section
/-- No search through fields, owner embeddings, integer coordinates, or
primes. All the original witnesses have exactly the original order. -/
def N4FiveActualSaturatedPeriodsDec27 : Prop :=
 ∃(k m p prime:ℕ), 0<k ∧ ∃ hp : prime.Prime,
 let _ : Fact prime.Prime := ⟨hp⟩
 k*133≤(k*m+p)*101 ∧
 N4ResidualFiveActualPairsDec27 k (k*m+p) ∧
 ∃(e:Fin (k*m+p)↪Fin 133)(G:Fin k→Fin (k*m+p)→ℤ)(x y:Fin 133→Fin 16→ℤ),
 M2FloorSupport2135 k m p G ∧
 (let z:=fun (i:Fin 133)(j:Fin 16)=>(x i j:ZMod prime)
  let t:=fun (i:Fin 133)(j:Fin 16)=>(y i j:ZMod prime)
  RawFieldDirect2135 e (fun i j=>(G i j:ZMod prime)) z t ∧
  finrank (ZMod prime) (full z t)=123 ∧
  ∃(A:Fin 21↪Fin (k*m+p))(S:Fin 4↪Fin (k*m+p)),(∀i j,A i≠S j) ∧
   (∑i,finrank (ZMod prime) (both z t (e (A i))))=1953 ∧
   finrank (ZMod prime) (↥(⨅j:Fin 4,both z t (e (S j)):Submodule (ZMod prime) (Bank (ZMod prime) 16 16)))=15)
set_option maxRecDepth 8000 in
theorem the_original_effective_floor_raw_period_hit_133_at_n4_iff_its_five_true_saturated_marked_periods_dec27 :
 effectiveFloorRawPeriodHit560185 16 16 32 ↔ N4FiveActualSaturatedPeriodsDec27 :=by
 unfold effectiveFloorRawPeriodHit560185
 rw[show expected 16 16 32=133 by decide]
 constructor
 · rintro ⟨k,m,p,prime,hk,hp,_,pay,e,GI,x,y,fs,raw⟩
   let _ : Fact prime.Prime:=⟨hp⟩
   let G:=fun (i:Fin k)(j:Fin (k*m+p))=>(GI i j:ZMod prime)
   have su:M2FloorSupport2135 k m p G:=by
     intro i j;rcases fs i j with ⟨one,two⟩
     exact ⟨fun s=>by simp only[G,one s,Int.cast_zero],fun s t=>by simp only[G,two s t,Int.cast_zero]⟩
   obtain ⟨pairs,f,rest⟩:=the_true_n4_raw_floor_on_all_fields_has_only_five_physical_periods_and_every_survivor_saturates_its_actual_four_owner_cut_dec27 hk pay e G (fun i j=>(x i j:ZMod prime)) (fun i j=>(y i j:ZMod prime)) raw su
   exact ⟨k,m,p,prime,hk,hp,pay,pairs,e,GI,x,y,fs,raw,f,rest⟩
 · rintro ⟨k,m,p,prime,hk,hp,pay,_,e,G,x,y,fs,raw,_⟩
   exact ⟨k,m,p,prime,hk,hp,by decide,pay,e,G,x,y,fs,raw⟩
#check @the_original_effective_floor_raw_period_hit_133_at_n4_iff_its_five_true_saturated_marked_periods_dec27
#print axioms the_original_effective_floor_raw_period_hit_133_at_n4_iff_its_five_true_saturated_marked_periods_dec27
end
end RectangularH3.Backwards107.YearEnd
