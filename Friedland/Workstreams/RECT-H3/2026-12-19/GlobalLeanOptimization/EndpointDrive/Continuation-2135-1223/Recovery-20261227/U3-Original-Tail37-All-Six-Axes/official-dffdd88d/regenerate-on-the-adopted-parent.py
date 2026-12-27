"""Select exactly one unchanged original third scope; all other text/native fields preserved.
Usage: parent.lean SHA256_of_parent.olean outdir, after parent officially adopted.
Does not invoke Lean or count a cut. See rebuild/check in accepted custody.
"""
from pathlib import Path
import hashlib,re,sys,json
p=Path(sys.argv[1]).resolve();expected=sys.argv[2];w=Path(sys.argv[3]).resolve();w.mkdir(parents=True,exist_ok=True)
sha=lambda q:hashlib.sha256(q.read_bytes()).hexdigest();parent_obj=Path(sys.argv[4]).resolve() if len(sys.argv)>4 else p.with_suffix('.olean');assert len(expected)==64 and parent_obj.name==p.with_suffix('.olean').name and sha(parent_obj)==expected
s=p.read_text();t='Third198AfterKeepingAllFourteenGuardsAndTheTwoTrueOldNineUpperCongruenceFamiliesDec26';scope='(everyScopeOutsideTheTrueOriginalBank89Dec27 RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26)';oldslot=t+' '+scope
defs=list(re.finditer(r'^def (\w+)\s*: Prop :=\s*\n',s,re.M));assert defs
eqs=list(re.finditer(r'^theorem (\w+)\s*:\s*H3Exact\s*↔\s*(\w+)\s*:= by',s,re.M));assert len(eqs)==1,[(g.group(1),g.group(2)) for g in eqs]
g=eqs[0];prior,rem=g.group(1),g.group(2);second=next(z for z in defs if z.group(1)==rem)
candidates=[z for z in defs if z.start()<second.start() and oldslot in s[z.start():second.start()] and re.search(r'\b'+z.group(1)+r'\b',s[second.end():g.start()])]
inherited_first={}
if candidates:
 assert len(candidates)==1;first=candidates[0];orig=s[first.start():g.start()];a=first.group(1)
else:
 # The newest adopted finite root may keep the entire previous FirstFive by
 # definitional reference. Recover *only* that direct imported field; never
 # use the previous finite-remainder definition, which had extra obligations.
 assert len(sys.argv)==7,'give inherited FirstFive source and its already verified object SHA'
 old=Path(sys.argv[5]).resolve();osh=sys.argv[6];assert sha(old.with_suffix('.olean'))==osh and ('import '+old.stem+'\n') in s
 oldtxt=old.read_text();z=list(re.finditer(r'^def (\w+)\s*: Prop :=\s*\n',oldtxt,re.M));one=[(d, v)for d,v in zip(z,z[1:]) if oldslot in oldtxt[d.start():v.start()] and re.search(r'\b'+d.group(1)+r'\b',s[second.end():g.start()])];assert len(one)==1
 a=one[0][0].group(1);firsttxt=oldtxt[one[0][0].start():one[0][1].start()];latestRest=s[second.start():g.start()]
 assert oldslot not in latestRest and latestRest.count(a)==1
 orig=firsttxt+latestRest;inherited_first={'direct_import':old.stem,'source_sha':sha(old),'object_sha':osh,'native_name':a,'only_this_named_first_five_taken_from_previous_module':True}
assert orig.count(oldslot)==1 and 'RootPortFourth198' in orig and 'BoxExceptActual199' in orig
newa='FirstFiveWithEveryOriginalGuardAndTheActualBoundedWholeThirdTailDec27';newr='RemainingAfterTheGenuineWholeThirdFiniteBoxAllOtherNativePortsUnchangedDec27';newslot=t+' (strongestOriginalThirdBox600By1213Dec27 '+scope+')'
new=orig.replace(a,newa).replace(rem,newr).replace(oldslot,newslot)
assert new.replace(newa,a).replace(newr,rem).replace(newslot,oldslot)==orig
mod='ActualH3WithTheGenuineEntireThirdOnTheFinite1213BoxAndEveryOtherOriginalPortOnAdopted'+expected[:8].upper()+'Dec27'
q='h3exact_iff_the_true_guarded_third_bounded_by_600_and_1213_all_other_live_original_slots_unchanged_dec27';consumer='official_h3_after_the_true_six_axis_third_tail_and_the_other_seven_original_obligations_dec27'
thname='strongest_whole_original_third_iff_under_600_1213_with_three_actual_certificate_nonhits_dec27'
src=f"""import {p.stem}
import U3TheEntireOriginalThirdWithEveryExistingGuardReducesToASingleBoundedBoxFromTheTrueAllAxisTailDec27
namespace RectangularH3.Backwards107.YearEnd
{new}theorem {q} : H3Exact ↔ {newr} := by
 have prev := {prior}
 have eq3 := {thname} {scope}
 constructor
 · intro h
   obtain ⟨⟨one,two,third,four,five⟩,FA,FB,FC⟩ := prev.mp h
   exact ⟨⟨one,two,eq3.mp third,four,five⟩,FA,FB,FC⟩
 · rintro ⟨⟨one,two,third,four,five⟩,FA,FB,FC⟩
   exact prev.mpr ⟨⟨one,two,eq3.mpr third,four,five⟩,FA,FB,FC⟩
theorem {consumer} (allEight:{newr}) : H3Exact := {q}.mpr allEight
end RectangularH3.Backwards107.YearEnd
"""
(w/(mod+'.lean')).write_text(src)
(w/'Audit.lean').write_text(f"import {mod}\nnamespace RectangularH3.Backwards107.YearEnd\nexample : H3Exact ↔ {newr} := {q}\nexample : {newr} → H3Exact := {consumer}\n#print axioms {q}\n#print axioms {consumer}\nend RectangularH3.Backwards107.YearEnd\n")
(w/'parent-replacement-receipt.json').write_text(json.dumps({'module':mod,'parent':p.stem,'parent_source':sha(p),'parent_object':expected,'inherited_first_five':inherited_first,'old_field':oldslot,'new_field':newslot,'old_root':prior,'other_fields_unchanged_by_reverse_text_substitution':True,'result_status':'source only until strict,exact,axiom,K,cold and external custody'},indent=2)+'\n')
print(mod)
