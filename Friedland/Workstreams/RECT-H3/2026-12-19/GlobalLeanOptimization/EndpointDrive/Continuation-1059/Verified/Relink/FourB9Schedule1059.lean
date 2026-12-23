import FourBlockCross1059

namespace RectangularH3.Four.Multirow
noncomputable section

/-- 3 periods of 7 labels each.  Native owner q gets the first triple,
    owner q+1 and q+2 receive one pair each. -/
abbrev RR1059 := Fin 3×Fin 7
abbrev BB1059 := Fin 3×Fin 3
abbrev JJ1059 := Fin 3×Fin 2

def owner1059 (p : RR1059) : Fin 3 :=
  if p.2.val<3 then p.1 else if p.2.val<5 then p.1+1 else p.1+2

def native1059 (t : Fin 3) : Fin 7↪RR1059 where
  toFun i := (if i.val<3 then t else if i.val<5 then t-1 else t-2,i)
  inj' := fun _ _ h=>congrArg Prod.snd h

def crossIndex1059 (q t : Fin 3) (j : Fin 5) : Fin 7 :=
  if t=q+1 then (![5,6,0,1,2] : Fin 5→Fin 7) j
  else (![3,4,0,1,2] : Fin 5→Fin 7) j

private theorem crossIndex_inj1059 :
    ∀ (q t : Fin 3) (i j : Fin 5), crossIndex1059 q t i=crossIndex1059 q t j → i=j := by
  decide +kernel

def crossFive1059 (q t : Fin 3) : Fin 5↪RR1059 where
  toFun j := (q,crossIndex1059 q t j)
  inj' := fun i j h=>crossIndex_inj1059 q t i j (congrArg Prod.snd h)

def crossPairIndex1059 (r : Fin 2) (j : Fin 2) : Fin 7 :=
  if r=0 then (![3,5] : Fin 2→Fin 7) j else (![4,6] : Fin 2→Fin 7) j

private theorem crossPairIndex_inj1059 :
    ∀ (r i j : Fin 2), crossPairIndex1059 r i=crossPairIndex1059 r j → i=j := by
  decide +kernel

def crossTwo1059 (q : Fin 3) (r : Fin 2) : Fin 2↪RR1059 where
  toFun j := (q,crossPairIndex1059 r j)
  inj' := fun i j h=>crossPairIndex_inj1059 r i j (congrArg Prod.snd h)

def gammaInt1059 : Fin 2→Fin 7→ℤ :=
  ![![1,1,1,1,0,1,0],![1,-1,2,0,1,0,1]]

def gammaI1059 (l : JJ1059) (p : RR1059) : ℤ :=
  if l.1=p.1 then gammaInt1059 l.2 p.2 else 0

def gamma1059 (l : JJ1059) (p : RR1059) : ℂ := gammaI1059 l p

theorem native_owner1059 :
    ∀ t j, owner1059 (native1059 t j)=t := by decide +kernel

theorem native_cover1059 :
    ∀ t p, owner1059 p=t → ∃ j : Fin 7, native1059 t j=p := by decide +kernel

theorem crossFive_foreign1059 :
    ∀ q t, q≠t → ∀ j, owner1059 (crossFive1059 q t j)≠t := by decide +kernel

theorem crossTwo_foreign1059 :
    ∀ t r j, owner1059 (crossTwo1059 t r j)≠t := by decide +kernel

theorem crossFive_cover1059 :
    ∀ q t, q≠t → ∀ p : RR1059, p.1=q → owner1059 p≠t →
      ∃ j : Fin 5, crossFive1059 q t j=p := by decide +kernel

theorem crossTwo_cover1059 :
    ∀ (t : Fin 3) (p : RR1059), p.1=t → owner1059 p≠t →
      ∃ r j : Fin 2, crossTwo1059 t r j=p := by decide +kernel

private theorem gamma_five_I_match1059 :
    ∀ q t l j, gammaI1059 (q,l) (crossFive1059 q t j)=
      (![![1,0,1,1,1],![0,1,1,-1,2]] : Fin 2→Fin 5→ℤ) l j := by
  decide +kernel

theorem gamma_five_match1059 (q t : Fin 3) (l : Fin 2) (j : Fin 5) :
    gamma1059 (q,l) (crossFive1059 q t j)=gammaForeign1059 l j := by
  have h := gamma_five_I_match1059 q t l j
  unfold gamma1059
  rw [h]
  fin_cases l <;> fin_cases j <;> norm_num [gammaForeign1059,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply]

private theorem gamma_two_I_match1059 :
    ∀ t r j, gammaI1059 (t,r) (crossTwo1059 t r j)=1 := by decide +kernel

theorem gamma_two_match1059 (t : Fin 3) (r j : Fin 2) :
    gamma1059 (t,r) (crossTwo1059 t r j)=1 := by
  unfold gamma1059
  rw [gamma_two_I_match1059]
  norm_num

theorem gamma_wrong_period1059 (q : Fin 3) (l : Fin 2) (p : RR1059)
    (h : p.1≠q) : gamma1059 (q,l) p=0 := by
  simp [gamma1059,gammaI1059,Ne.symm h]

theorem gamma_two_zero_off1059 :
    ∀ t r p, owner1059 p≠t → (¬∃ j : Fin 2, crossTwo1059 t r j=p) →
      gammaI1059 (t,r) p=0 := by
  decide +kernel

#print axioms native_owner1059
#print axioms native_cover1059
#print axioms crossFive_foreign1059
#print axioms crossTwo_foreign1059
#print axioms crossFive_cover1059
#print axioms crossTwo_cover1059
#print axioms gamma_five_match1059
#print axioms gamma_two_match1059
#print axioms gamma_wrong_period1059
#print axioms gamma_two_zero_off1059
end
end RectangularH3.Four.Multirow
