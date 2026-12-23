import FourBlockCrossEight1225
namespace RectangularH3.Four.Multirow
noncomputable section
abbrev RR17 := (Fin 2 × Fin 7) ⊕ Fin 8
abbrev BB17 := Fin 3 × Fin 3
abbrev UU17 := (Fin 2 × Fin 4) ⊕ Unit
abbrev VV17 := Fin 2 × Fin 2

def owner17 : RR17→Fin 3 := Sum.elim (fun p=>p.1.castSucc) (fun _=>2)

def nativeFun17 (t : Fin 3) (i : Fin 7) : RR17 :=
  Fin.lastCases (fun i=>Sum.inr (Fin.castLE (by decide : 7≤8) i))
    (fun u i=>Sum.inl (u,i)) t i

def native17 (t : Fin 3) : Fin 7↪RR17 where
  toFun := nativeFun17 t
  inj' := by
    have hi : ∀ (t : Fin 3) (i j : Fin 7), nativeFun17 t i = nativeFun17 t j → i=j := by decide +kernel
    intro i j h
    exact hi t i j h

def base17 : UU17↪RR17 where
  toFun := Sum.elim (fun p=>Sum.inl (p.1,Fin.castLE (by decide : 4≤7) p.2)) (fun _=>Sum.inr 0)
  inj' := by decide +kernel

def extra17 : VV17↪RR17 where
  toFun := fun p=>Sum.inl (p.1,⟨p.2.val+4,by omega⟩)
  inj' := by decide +kernel

def baseFive17 (t : Fin 2) : Fin 5↪UU17 where
  toFun := Fin.lastCases (Sum.inr ()) (fun p=>Sum.inl (t+1,p))
  inj' := by revert t; decide +kernel

def baseEight17 : (Fin 2×Fin 4)↪UU17 where
  toFun := fun p=>Sum.inl (p.1,p.2+if p.1=0 then 0 else 1)
  inj' := by decide +kernel

def extraTwo17 (t : Fin 2) : Fin 2↪VV17 where
  toFun := fun p=>(t+1,p)
  inj' := by intro p q h; exact congrArg Prod.snd h

def extraFour17 : Fin 4↪VV17 where
  toFun := ![(0,0),(0,1),(1,0),(1,1)]
  inj' := by decide +kernel

def gammaBase17 (l : Fin 2) : UU17→ℂ :=
  Sum.elim (fun p=>gammaForeign1059 l (Fin.castLE (by decide : 4≤5) p.2))
    (fun _=>gammaForeign1059 l 4)

theorem native_owner17 : ∀ t q, owner17 (native17 t q)=t := by decide +kernel

theorem extra_native_owner17 : owner17 (Sum.inr (7:Fin 8))=2 := rfl

theorem extra_native_disjoint17 : Sum.inr (7:Fin 8) ∉ Set.range (native17 2) := by
  intro h; obtain ⟨i,hi⟩ := h
  have hh : ∀ i : Fin 7, native17 2 i ≠ Sum.inr (7:Fin 8) := by decide +kernel
  exact hh i hi

theorem base_native_cover17 : ∀ t p, owner17 (base17 p)=t →
    ∃ q, native17 t q=base17 p := by decide +kernel

theorem extra_native_cover17 : ∀ t p, owner17 (extra17 p)=t →
    ∃ q, native17 t q=extra17 p := by decide +kernel

theorem base_five_foreign17 : ∀ t p, owner17 (base17 (baseFive17 t p))≠t.castSucc := by decide +kernel
theorem base_eight_foreign17 : ∀ p, owner17 (base17 (baseEight17 p))≠2 := by decide +kernel
theorem extra_two_foreign17 : ∀ t p, owner17 (extra17 (extraTwo17 t p))≠t.castSucc := by decide +kernel
theorem extra_four_foreign17 : ∀ p, owner17 (extra17 (extraFour17 p))≠2 := by decide +kernel

theorem base_five_cover17 : ∀ t p, owner17 (base17 p)≠t.castSucc → ∃ q, baseFive17 t q=p := by decide +kernel
theorem base_eight_cover17 : ∀ p, owner17 (base17 p)≠2 → ∃ q, baseEight17 q=p := by decide +kernel
theorem extra_two_cover17 : ∀ t p, owner17 (extra17 p)≠t.castSucc → ∃ q, extraTwo17 t q=p := by decide +kernel
theorem extra_four_cover17 : ∀ p, owner17 (extra17 p)≠2 → ∃ q, extraFour17 q=p := by decide +kernel

theorem gamma_five17 (t : Fin 2) (l : Fin 2) (u : Fin 5) :
    gammaBase17 l (baseFive17 t u)=gammaForeign1059 l u := by
  fin_cases u <;> rfl

theorem gamma_eight17 (l : Fin 2) (p : Fin 2×Fin 4) :
    gammaBase17 l (baseEight17 p)=gammaEight1225 l p := rfl

#print axioms native17
#print axioms base_native_cover17
#print axioms extra_native_cover17
#print axioms base_five_cover17
#print axioms base_eight_cover17
#print axioms extra_two_cover17
#print axioms extra_four_cover17
#print axioms gamma_five17
#print axioms gamma_eight17
end
end RectangularH3.Four.Multirow
