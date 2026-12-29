import Pack987_13
import Pack987_25
import Pack987_31
import Pack987_36
import Pack987_40
import Pack987_44
namespace Certificate987
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 150000
set_option exponentiation.threshold 32000000

def range (a b:Nat) : Prop := 13≤a ∧ a≤47 ∧ a≤b ∧ (a≤24 → b≤64) ∧ (25≤a → b<4*a)

theorem uniform {a b e:Nat} (v:range a b) (l:first a b≤e) (h:e≤last a b) :
    ∃ j u w, u≤e ∧ e≤w ∧ FCCheck.bill a b u w j=true ∧
      (FCCheck.feas a b u j=true ∨ FCCheck.fan a b u j=true) := by
  have rowsOk:∃k data,cells a b k (first a b) data=true:=by
    obtain ⟨ha,hb,ab,low,high⟩:=v
    by_cases t13:a=13
    · subst a;exact entire13 b ab (by omega)
    by_cases t14:a=14
    · subst a;exact entire14 b ab (by omega)
    by_cases t15:a=15
    · subst a;exact entire15 b ab (by omega)
    by_cases t16:a=16
    · subst a;exact entire16 b ab (by omega)
    by_cases t17:a=17
    · subst a;exact entire17 b ab (by omega)
    by_cases t18:a=18
    · subst a;exact entire18 b ab (by omega)
    by_cases t19:a=19
    · subst a;exact entire19 b ab (by omega)
    by_cases t20:a=20
    · subst a;exact entire20 b ab (by omega)
    by_cases t21:a=21
    · subst a;exact entire21 b ab (by omega)
    by_cases t22:a=22
    · subst a;exact entire22 b ab (by omega)
    by_cases t23:a=23
    · subst a;exact entire23 b ab (by omega)
    by_cases t24:a=24
    · subst a;exact entire24 b ab (by omega)
    by_cases t25:a=25
    · subst a;exact entire25 b ab (by omega)
    by_cases t26:a=26
    · subst a;exact entire26 b ab (by omega)
    by_cases t27:a=27
    · subst a;exact entire27 b ab (by omega)
    by_cases t28:a=28
    · subst a;exact entire28 b ab (by omega)
    by_cases t29:a=29
    · subst a;exact entire29 b ab (by omega)
    by_cases t30:a=30
    · subst a;exact entire30 b ab (by omega)
    by_cases t31:a=31
    · subst a;exact entire31 b ab (by omega)
    by_cases t32:a=32
    · subst a;exact entire32 b ab (by omega)
    by_cases t33:a=33
    · subst a;exact entire33 b ab (by omega)
    by_cases t34:a=34
    · subst a;exact entire34 b ab (by omega)
    by_cases t35:a=35
    · subst a;exact entire35 b ab (by omega)
    by_cases t36:a=36
    · subst a;exact entire36 b ab (by omega)
    by_cases t37:a=37
    · subst a;exact entire37 b ab (by omega)
    by_cases t38:a=38
    · subst a;exact entire38 b ab (by omega)
    by_cases t39:a=39
    · subst a;exact entire39 b ab (by omega)
    by_cases t40:a=40
    · subst a;exact entire40 b ab (by omega)
    by_cases t41:a=41
    · subst a;exact entire41 b ab (by omega)
    by_cases t42:a=42
    · subst a;exact entire42 b ab (by omega)
    by_cases t43:a=43
    · subst a;exact entire43 b ab (by omega)
    by_cases t44:a=44
    · subst a;exact entire44 b ab (by omega)
    by_cases t45:a=45
    · subst a;exact entire45 b ab (by omega)
    by_cases t46:a=46
    · subst a;exact entire46 b ab (by omega)
    by_cases t47:a=47
    · subst a;exact entire47 b ab (by omega)
    omega
  obtain ⟨k,data,ok⟩:=rowsOk
  exact readCells ok l h
#print axioms uniform
end Certificate987
