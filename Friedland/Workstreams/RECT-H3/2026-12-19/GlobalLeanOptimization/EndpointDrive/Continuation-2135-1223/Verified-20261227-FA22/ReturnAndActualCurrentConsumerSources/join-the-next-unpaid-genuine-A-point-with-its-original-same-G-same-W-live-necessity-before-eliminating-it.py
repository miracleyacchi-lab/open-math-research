from pathlib import Path as P
import re,sys,json,subprocess as S,hashlib
h=P(__file__).resolve().parent;wd=P.cwd();pl=json.loads((wd/'pinned-replay-plan.json').read_bytes());a,b,c,r=pl['original_point'];assert r in [212,143];src,phys,pr,ss,ot,dst,*etc=sys.argv[1:];dst=P(dst);pre=dst.with_name(dst.name+'-unadopted-raw-generation-before-real-guard-receiver');assert not dst.exists()and not pre.exists();S.run([sys.executable,str(h/'prepare-next-single-true-Finite-A-receiver-on-the-currently-adopted-four-field-mathematical-root.py'),src,phys,pr,ss,ot,str(pre),*etc],check=True)
n=json.loads((pre/'physical-parent-and-full-port-comparison.json').read_bytes());m=n['new_module'];T=n['new_theorem'];np=n['new_type'];body=(pre/(m+'.lean')).read_text();prior=re.search(r'^theorem '+re.escape(ot)+r'\s*:\s*H3Exact\s*↔\s*(\w+)\s*:=',P(src).read_text(),re.M)[1];srcG='ActualFiniteAAtTheThreeGenuineW193RanksRequiresTheThreeOriginalCriticalGridsOnCaba90c6WithOriginalWAndGDec27';ng='true_original_grid_'+str(r)+'_is_paid_for_every_actual_native_guard';body=body.replace('import FASolved'+str(a),'import '+srcG+'\nimport FASolved'+str(a)).replace(ng+' {G B : Scope} :',ng+f' {{G B : Scope}} (g : GridSpan {a} {b} {c} {r}) :').replace('exact H3FALinear.solved'+str(r),'exact g');last='theorem '+T+' : H3Exact ↔ '+np+' := by';assert body.count(last)==1
caps=f'⟨NativeThreeRemainingCandidatesDec27.exact_latest_FiniteA_arithmetic_port_at_original_rank{r}_dec27,by decide⟩'
for _ in range(1 if r==212 else 2):caps='⟨'+caps+',by decide⟩'
ha=f'Finite{r}.current_actual_finite_supplies_that_contain_the_44c2_73a27e8c_same_G_all_miss_the_genuine_J81_rank{r}_at_{a}_{b}_{c}_dec26'
tr=f'current_genuine_split_after_all_actual_former_points_at_{r}_without_reconstructing_the_old_shape_dec27';body=body[:body.index(last)]+f"""theorem {tr} :
 {prior} ↔ GridSpan {a} {b} {c} {r} ∧ {np} := by
 constructor
 · intro h
   have paid : GridSpan {a} {b} {c} {r} :=
     Finite{r}.native_original_box_at_this_genuine_rank_must_supply_an_actual_grid
       {caps}
       {ha} h.2.1
   exact ⟨paid,h.1,({ng} paid).mp h.2.1,h.2.2⟩
 · rintro ⟨paid,h⟩
   exact ⟨h.1,({ng} paid).mpr h.2.1,h.2.2⟩
{last}
 exact {ot}.trans ({tr}.trans ⟨fun q=>q.2,fun h=>⟨H3FALinear.solved{r},h⟩⟩)
"""+body[body.index('#check @',body.index(last)):];dst.mkdir();bs=body.encode();(dst/(m+'.lean')).write_bytes(bs);n.update(source_sha256=hashlib.sha256(bs).hexdigest(),exact_true_same_guard_discharged=True,true_original_current_gap=tr,three_point_guard_root=pl['scope_genuine_hashes'][srcG]);(dst/'physical-parent-and-full-port-comparison.json').write_text(json.dumps(n,indent=2)+'\n')
