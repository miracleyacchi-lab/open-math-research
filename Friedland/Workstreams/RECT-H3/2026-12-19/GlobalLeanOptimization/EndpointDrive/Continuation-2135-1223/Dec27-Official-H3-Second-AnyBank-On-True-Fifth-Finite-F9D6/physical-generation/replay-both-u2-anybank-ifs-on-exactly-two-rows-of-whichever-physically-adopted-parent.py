from pathlib import Path as P
import sys,hashlib,re
p=P(__file__).resolve().parent;r=p.parent
parent,audit_path,expected_sha,mode=map(str,sys.argv[1:5]);assert mode in ['prepare-only','actual-adopted']
src=P(parent).resolve();phys=P(audit_path).resolve()
h=lambda z:hashlib.sha256(z).hexdigest()
s=src.read_text(); dirs=[P(x)for x in phys.read_text().strip().split(':')]; obj=next(q/(src.stem+'.olean') for q in dirs if (q/(src.stem+'.olean')).is_file());assert h(obj.read_bytes())==expected_sha
a=next(z for z in (p/'actual-clipped-14319').glob('U2EveryOriginalSecondOrdinary*Dec27.lean') if '.audit.' not in z.name)
pre='RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26'
new='(everyScopeOutsideTheTrueOriginalBank89Dec27 '+pre+')'
ds=list(re.finditer(r'^def (\w+)\s*:\s*Prop\s*:=\s*([\s\S]*?)(?=\n(?:def|theorem|end)\s)',s,re.M))
assert len(ds)>=2
candidate=[m for m in ds if all(x in m[2] for x in ['U2Second199Outside1225','U2OriginalHighNonpayAtAllTrueVariableIntegerPivotsDec26','Third198AfterKeeping','RootPortFifth198'])]
assert len(candidate)==1,[(k[1],len(k[2]))for k in ds]
f=candidate[0];second=[m for m in ds if f[1] in m[2] and 'BoxExceptActual199' in m[2]];assert len(second)==1;O=second[0]
named=re.findall(r'^theorem (\w+)\s*:\s*H3Exact\s*↔\s*'+O[1]+r'\s*:=',s,re.M);assert len(named)==1,named
q=f[2];start=q.index('(U2Second199Outside1225');end=q.index('Third198AfterKeeping',start);mid=q[start:end]
assert mid.count(pre)==2 and 'everyScopeOutsideTheTrueOriginalBank89Dec27' not in mid
sNew=q[:start]+mid.replace(pre,new)+q[end:];assert sNew.replace(new,pre,0)==sNew
assert sNew[:start]==q[:start] and q[end:]==sNew[sNew.index('Third198AfterKeeping',start):]
tag=expected_sha[:8].upper();First='FirstFiveWithExactlyBothSecondBanksRemovedOnAdopted'+tag+'Dec27';Remaining='AllOriginalPortsOn'+tag+'AfterOnlyBothTrueSecondAnyOwnerBankExclusionsDec27'
result=O[2].replace(f[1],First);assert result.replace(First,f[1])==O[2] and O[2].count(f[1])==1
the='h3exact_iff_all_true_guarded_on_adopted_'+tag.lower()+'_after_the_two_original_second_any_owner_bank_reductions_dec27'
mod='ActualH3AfterTheTwoPhysicalNativeSecondBankExclusionsOnEverySecondScopeOnAdopted'+tag+'Dec27'
ine1,ine2=re.findall(r'^theorem (\w+)',a.read_text(),re.M)
C='(fun a b c => U2FullyPaid679AndTrueScalar661Dec26 a b c ∨ U2UnpaidActualHighAxisStratumDec25 a b c)'
text='import '+src.stem+'\nimport '+a.stem+'\nnamespace RectangularH3.Backwards107.YearEnd\n'
text+='def '+First+' : Prop :=\n '+sNew.strip()+'\n\ndef '+Remaining+' : Prop :=\n '+result.strip()+'\n'
text+='\ntheorem '+the+' : H3Exact ↔ '+Remaining+' := by\n'
text+=' have e1 := '+ine1+' '+C+' '+pre+'\n have e2 := '+ine2+' '+pre+'\n'
text+=' constructor\n · intro h\n   obtain ⟨⟨one,⟨twoA,twoB⟩,three,four,five⟩,FA,FB,FC⟩ := '+named[0]+'.mp h\n   exact ⟨⟨one,⟨e1.mp twoA,e2.mp twoB⟩,three,four,five⟩,FA,FB,FC⟩\n'
text+=' · rintro ⟨⟨one,⟨twoA,twoB⟩,three,four,five⟩,FA,FB,FC⟩\n   exact '+named[0]+'.mpr ⟨⟨one,⟨e1.mpr twoA,e2.mpr twoB⟩,three,four,five⟩,FA,FB,FC⟩\nend RectangularH3.Backwards107.YearEnd\n'
D=p/(mode+'-official-after-u5-then-u2-'+tag);D.mkdir(exist_ok=True)
def put(n,v):
 b=v.encode() if isinstance(v,str) else v
 if (D/n).exists():assert (D/n).read_bytes()==b
 else:(D/n).write_bytes(b)
put(mod+'.lean',text);put(mod+'.audit.lean','import '+mod+'\nnamespace RectangularH3.Backwards107.YearEnd\nexample : H3Exact ↔ '+Remaining+' := '+the+'\n#check @'+the+'\n#print axioms '+the+'\nend RectangularH3.Backwards107.YearEnd\n')
put('unmodified-others-exact-difference.txt','Upstream genuinely selected parent: '+src.stem+' '+expected_sha+'\nOriginal: '+named[0]+'\nBefore:\n'+mid+'\nAfter:\n'+mid.replace(pre,new)+'\nExact prefix and suffix and all three finite boxes compared literally inside generating script.\n')
put('parent-source.sha256',h(src.read_bytes())+'  '+src.name+'\n');put('original-parent-source.lean.txt',src.read_bytes());put('selected-parent-path.txt',phys.read_bytes());print(mod,the,h(text.encode()))
