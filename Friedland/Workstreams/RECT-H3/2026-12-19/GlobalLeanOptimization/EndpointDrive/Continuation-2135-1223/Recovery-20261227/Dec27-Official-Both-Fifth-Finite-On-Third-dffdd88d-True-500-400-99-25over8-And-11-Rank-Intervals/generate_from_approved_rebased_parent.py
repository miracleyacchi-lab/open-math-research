"""Prepare (never run or promote) the official consumer, given the EXACT adopted source.
Use only a parent explicitly accepted by the root, immutable source SHA and predecessor theorem.
Changes the two old fifth fields only; all finite and other leaf text is preserved byte-for-byte.
If an upstream reorganizes the types, stop without fabricating a new parent shape.
"""
from pathlib import Path as P
import argparse,hashlib,re,json
a=argparse.ArgumentParser();a.add_argument('source');a.add_argument('parent_source_sha');a.add_argument('first_five_def');a.add_argument('remaining_def');a.add_argument('official_theorem');a.add_argument('dest');o=a.parse_args();f=P(o.source).resolve();data=f.read_bytes();assert hashlib.sha256(data).hexdigest()==o.parent_source_sha;src=data.decode();d=P(o.dest);d.mkdir(exist_ok=True)
def body(name):
 m=re.search(r'(?ms)^(?:def|abbrev) '+re.escape(name)+r'\s*:\s*Prop\s*:=\s*(.*?)\n(?=(?:theorem|def|abbrev|end|#|/--|/-))',src)
 assert m,name;return m.group(1).rstrip()
x=body(o.first_five_def);r=body(o.remaining_def);heads=['FirstFiveAfterAllTrueFifthWidths500AndUpper400Plus25Over8OnVerifiedParentDec27','RemainingAfterTheTrueFifthIsFiniteBelowWidth500AndAboveTwentyFiveEighthsDec27','official_h3_after_both_true_fifth_arms_finite_below500_and_upper_below400_above_twentyfive_eighths_dec27']
assert r.count(o.first_five_def)==1 and r.lstrip().startswith(o.first_five_def)
spots=[]
for m in re.finditer(r'RootPortFifth198\s*\(',x):
 l=m.end()-1;z=1;i=l+1
 while z:
  assert i<len(x)
  z+=(x[i]=='(')-(x[i]==')');i+=1
 spots.append((l,i,x[l:i]))
assert len(spots)==2
out=x
for l,i,old in reversed(spots):out=out[:l]+'(trueUnpaidFifthAtBothFiniteArmsAndOutsideTheOriginalElevenRankIntervalsDec27 '+old+')'+out[i:]
s='import '+f.stem+'\nimport AllOriginalFifthPortsHaveOnlyWidthUnder500Under400OnTheTrueUpperBranchAndEightETwentyFiveLDec27\nnamespace RectangularH3.Backwards107.YearEnd\n'
s=s.replace('namespace RectangularH3.Backwards107.YearEnd\n','import U5TheOriginalElevenRealGridsPayTheirCompleteTrueCriticalRankIntervalsDec27\nnamespace RectangularH3.Backwards107.YearEnd\n')
s+='def trueUnpaidFifthAtBothFiniteArmsAndOutsideTheOriginalElevenRankIntervalsDec27 (P : Scope) : Scope := fun a b c => trueUnpaidFifthBelow500Above25Over8AndUpperBelow400Dec27 P a b c ∧ ¬originalElevenRealRankTopFormatScopeDec27 a b c\nprivate theorem true_fifth_finite_25_over8_above_and_all_eleven_intervals_removed_dec27 (P : Scope) : RootPortFifth198 P ↔ RootPortFifth198 (trueUnpaidFifthAtBothFiniteArmsAndOutsideTheOriginalElevenRankIntervalsDec27 P) :=\n (true_fifth_port_iff_only_below_width500_below_width400_on_upper_and_deficit_past_25_over8_dec27 P).trans (fifth_only_outside_the_original_eleven_unconditional_rank_intervals_is_exact_dec27 (trueUnpaidFifthBelow500Above25Over8AndUpperBelow400Dec27 P))\n'
s+='def '+heads[0]+' : Prop :=\n '+out+'\n\ndef '+heads[1]+' : Prop :=\n '+r.replace(o.first_five_def,heads[0])+'\n'
s+='''theorem '''+heads[2]+''' : H3Exact ↔ '''+heads[1]+''' := by
 have h := true_fifth_finite_25_over8_above_and_all_eleven_intervals_removed_dec27 '''+spots[0][2]+'''
 have l := true_fifth_finite_25_over8_above_and_all_eleven_intervals_removed_dec27 '''+spots[1][2]+'''
 have ff : '''+o.first_five_def+' ↔ '+heads[0]+''' :=
   and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr h l))))
 exact '''+o.official_theorem+'''.trans (and_congr ff Iff.rfl)
#check @'''+heads[2]+'\n#print axioms '+heads[2]+'\nend RectangularH3.Backwards107.YearEnd\n'
def insert_low(source,second):
 comp='FifthActualRemainingLowBelow192OutsideBothGenuineBanksAtAllWidthsDec27'
 assert second.startswith('('+comp+' ') and second.endswith(')');ledger=second[len(comp)+2:-1]
 old='trueUnpaidFifthAtBothFiniteArmsAndOutsideTheOriginalElevenRankIntervalsDec27';oldth='true_fifth_finite_25_over8_above_and_all_eleven_intervals_removed_dec27'
 srcmod='U5FullFifthLowFrom100AtAnyTrueOriginalScopeDec27';new='trueFinalLowerFifthOnlyBelowWidth100WithBothRealBandsAndOriginalElevenIntervalsDec27';th='true_lower_fifth_original_scope_only_up_to_99_after_the_all_widths_at_least_100_grid_dec27'
 defs='''def NAME (P : Scope) : Scope := fun a b c =>
   OLD (COMP P) a b c ∧ b≤99
private theorem TH (P : Scope) : RootPortFifth198 (COMP P) ↔ RootPortFifth198 (NAME P) := by
 refine (OTH (COMP P)).trans ?_
 constructor
 · intro q a b c s p lo hi ha ua hb miss hard
   exact q s ⟨p.1.1,p.2⟩ lo hi ha ua hb miss hard
 intro q a b c s p lo hi ha ua hb miss hard
 by_cases narrow:b≤99
 · exact q s ⟨⟨p.1,narrow⟩,p.2⟩ lo hi ha ua hb miss hard
 have raw : COMP P a b c := p.1.1.1
 exact RectangularH3.V24Central.lowFrom100 P s ⟨⟨raw.1,by omega⟩,p.2⟩ lo hi ha ua hb miss hard
'''.replace('NAME',new).replace('OLD',old).replace('COMP',comp).replace('OTH',oldth).replace('TH',th)
 a='namespace RectangularH3.Backwards107.YearEnd\n';source=source.replace(a,'import '+srcmod+'\n'+a)
 f='def FirstFiveAfterAllTrueFifthWidths';assert f in source;source=source.replace(f,defs+f)
 token=old+' '+second;assert source.count(token)==1;source=source.replace(token,new+' '+ledger)
 token='have l := '+oldth+' '+second;assert source.count(token)==1;return source.replace(token,'have l := '+th+' '+ledger)

s=insert_low(s,spots[1][2])
n='OfficialH3WithBothTrueFifthArmsFiniteBelow500AndUpperBelow400Beyond25Over8AndAllOtherLivePortsDec27'
outf=d/(n+'.lean');outf.open('x').write(s);(d/'exact-parent.json').open('x').write(json.dumps({'module':f.stem,'sha':o.parent_source_sha,'theorem':o.official_theorem,'ports':[s[2] for s in spots],'other_inputs':'byte unchanged RHS after firstfive field'},indent=2));print(outf)
