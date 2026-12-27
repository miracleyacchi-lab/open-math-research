from pathlib import Path
import hashlib,sys
if len(sys.argv)!=3:raise SystemExit('python generate-source.py legacy-root.lean output-directory')
p=Path(sys.argv[1]);d=Path(sys.argv[2]);d.mkdir(exist_ok=True);src=p.read_text()
assert hashlib.sha256(src.encode()).hexdigest()=='95ee923499f47d824f45ad4c0cd9dccd4096d9092815c74c5c3baab01f4320c4'
par='ActualU1U2AndWholeOriginalFourthSixMarkExactDec27';old='original_other_seven_inputs_unchanged_after_actual_fourth_six_mark_sector_dec27'
A='CurrentFirstFiveAfterActualU1U2AndPhysicalFourthSixMarkDec27';B='RemainingAfterActualU1U2AndPhysicalFourthSixMarkDec27'
NA='CurrentFirstFiveAfterActualU1U2U4AndTheFullOriginalAnyOwnerThirdBankDec27';NB='RemainingAfterActualU1U2U4AndTheFullOriginalAnyOwnerThirdBankDec27'
P='RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26';T='Third198AfterKeepingAllFourteenGuardsAndTheTwoTrueOldNineUpperCongruenceFamiliesDec26'
orig=src[src.index('def '+A):src.index('theorem '+old)];assert orig.count(T+' '+P)==1
new=orig.replace(A,NA).replace(B,NB).replace(T+' '+P,T+' (everyScopeOutsideTheTrueOriginalBank89Dec27 '+P+')')
assert new.replace(NA,A).replace(NB,B).replace(T+' (everyScopeOutsideTheTrueOriginalBank89Dec27 '+P+')',T+' '+P)==orig
nm='official_h3_after_actual_u1_u2_u4_and_every_true_original_bank_on_the_complete_third_dec27'
m='ActualH3AfterU1U2U4AndTheGenuineAnyOwnerQuotaBankOnTheEntireThirdDec27'
s='import '+par+'\nimport U3AnyTrueOriginalFiveOrOtherOwnerNativeBankPaysTheEntireThirdAtThoseFormatsForEveryScopeDec27\nnamespace RectangularH3.Backwards107.YearEnd\n'+new+'theorem '+nm+' : H3Exact ↔ '+NB+' := by\n let old := '+old+'\n let g := on_every_unchanged_scope_the_real_third_keeps_only_points_not_paid_by_any_genuine_owner_bank_dec27 '+P+'''
 constructor
 · intro h
   obtain ⟨⟨u1,u2,u3,u4,u5⟩,A,B,C⟩:=old.mp h
   exact ⟨⟨u1,u2,g.mp u3,u4,u5⟩,A,B,C⟩
 · rintro ⟨⟨u1,u2,u3,u4,u5⟩,A,B,C⟩
   exact old.mpr ⟨⟨u1,u2,g.mpr u3,u4,u5⟩,A,B,C⟩
theorem h3exact_of_current_other_inputs_and_third_without_any_original_bank_dec27
    (h : '''+NB+') : H3Exact := '+nm+'.mpr h\nend RectangularH3.Backwards107.YearEnd\n'
(d/(m+'.lean')).write_text(s)
audit='import '+m+'\nnamespace RectangularH3.Backwards107.YearEnd\nexample : H3Exact ↔ '+NB+' := '+nm+'\nexample : '+NB+' → H3Exact := h3exact_of_current_other_inputs_and_third_without_any_original_bank_dec27\n#print axioms '+nm+'\n#print axioms h3exact_of_current_other_inputs_and_third_without_any_original_bank_dec27\nend RectangularH3.Backwards107.YearEnd\n'
(d/'AuditOfficial.lean').write_text(audit)
