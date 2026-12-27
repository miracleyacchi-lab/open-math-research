from pathlib import Path as P
import hashlib,fcntl,json
d=P(__file__).parent;p=d.parent;s=p/'selected';n='U2AtAnySubsetOfTheOriginalRankListOnlyTheTruePrivateSenderSurvivorsAndItsOwnSharedQuotientsAreNeededForOnePhysicalGaleBlockBeforeIndependentBlocksAreJoinedDec27'
old=next(s.glob('U2AllOriginalPositivePrivateRowsAndEveryTrueSharedRowOf6118*Dec27.lean'));o=old.read_text();t=o
a=t.index('/-- Actual (13)');b=t.index(' (px:',a)
t=t[:a]+'''/-- One physically genuine possibly proper subset of the full rank list.
Every nodal equation still sees *all* r marks. No fitting of the entire
format, partition into rows, globally shared chosen marks, or additional
row rank hypothesis is presumed. The output is actual GaleDirect,
not GridSpan for a fictitious smaller rectangular format. -/
theorem u2_the_real_local_paper_6118_mixed_block_of_any_size_on_a_proper_subset_of_the_existing_rank_roster_is_an_actual_gale_direct_supplier_dec27
 {a b r:ℕ}{X I Y J P:Type}[Fintype X][Fintype I][Fintype Y][Fintype J][Fintype P]
 (slots:((X×I)⊕(((X×P)⊕Y)×J))↪Fin r)
'''+t[b:]
t=t.replace('→GridSpan a b c r:=by','→∃G:(X⊕((X×P)⊕Y))→((X×I)⊕(((X×P)⊕Y)×J))→ℂ,GaleDirect slots G px py:=by')
a=t.index(' let Γ:Matrix');b=t.index(' have orig(',a)
t=t[:a]+''' refine ⟨G,?_⟩
 intro F hF rowEq
 let S:Type:=(X×I)⊕(((X×P)⊕Y)×J)
 have lifts(i:S):∃v:V,v∈U (slots i) ∧ v.val=F i:=
   ((u2_original_nodal_ann_has_a_unique_literal_representation_in_the_actual_common_tensor_coefficient_kernel_and_exact_fixed_owner_polar_dec27 px py (slots i) (F i)).mp (hF i)).exists
 choose v mem hv using lifts
 have tot(k:X⊕((X×P)⊕Y)):∑i:(X×I)⊕(((X×P)⊕Y)×J),G k i • v i=0:=by
   apply V.subtype_injective
   rw [map_zero,map_sum]
   funext bb aa
   simpa only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Submodule.subtype_apply,hv,Pi.zero_apply] using rowEq k bb aa
'''+t[b:]
a=t.index(' have orig(');t=t[:a]+t[a:].replace('v (slots (.inl (x,i)))','v (.inl (x,i))').replace('v (slots (.inr (y,j)))','v (.inr (y,j))').replace('v (slots (.inr (y,k)))','v (.inr (y,k))')
t=t.replace('   obtain ⟨p,rfl⟩:=slots.surjective t\n   rcases p with','   rcases t with')
t=t.replace('actualWholePrivateMarkedGroup6118','actualSinglePrivateMarkedGroup6118')
assert not any(x in t for x in ['sorry','admit','let Γ','grid_of_gale1920','v (slots'])
def put(f,b):
 if f.exists():assert f.read_bytes()==b
 else:f.write_bytes(b)
put(s/(n+'.lean'),t.encode());H=lambda b:hashlib.sha256(b).hexdigest();f=d/'original696-one-lane-heavy-queue.json';req=o.splitlines()[0][7:];assert (s/(req+'.olean')).is_file()
with(d/'queue-configuration-source-additions.lock').open('a')as l:
 fcntl.flock(l,fcntl.LOCK_EX);raw=f.read_bytes();q=json.loads(raw)
 if not any(x['name']==n for x in q):
  q.append(dict(action='warm',name=n,requires=[req],priority=12.18));put(d/'immutable-queue-snapshots'/(H(raw)+'.json'),raw);temp=f.with_suffix('.local-gale-segments');temp.write_text(json.dumps(q,indent=2)+'\n');temp.replace(f)
material={'original_input':old.name,'original_source':H(o.encode()),'local_native_module':n,'local_source':H(t.encode()),'physical_base':[req,H((s/(req+'.olean')).read_bytes())],'notes':'GaleDirect at all original r points only on the locally owned indices; these subsets may be genuinely proper. Distinct local mark witnesses can be joined by the already accepted generic_gale/common_gale_blocks/variable period, not by an intersection of arbitrary nonempty open sets. Distinguish tag-specific same scope from Cut; this source currently unverified.'}
put(d/'reusable-original-6118-proper-native-block-with-all-r-marks-not-a-local-format-or-new-grid-yet.json',(json.dumps(material,indent=2)+'\n').encode());print(n,H(t.encode()))
