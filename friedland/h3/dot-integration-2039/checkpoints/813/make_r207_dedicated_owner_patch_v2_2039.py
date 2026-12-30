from pathlib import Path
from hashlib import sha256

D=Path(__file__).resolve().parent
def H(p): return sha256(p.read_bytes()).hexdigest()
def pin(name,digest):
    p=D/name
    assert H(p)==digest,(name,H(p),digest)
    return p.read_text()
def once(s,a,b):
    assert s.count(a)==1,(a,s.count(a))
    return s.replace(a,b,1)

# Accepted original generator, exact template.
g=pin('generate_r207_owner001_common2039.py',
      'de8b6042fcea79eb8b3977a6db00bf0a5b5a1ece0b72a50529ad60166ba31b20')
g=once(g,'import json,re\n','import json,re,argparse\n')
g=once(g,
"D=Path('.'); P=D/'R5-r207-PackedDataSourceV7-2039'; Q=D/'R5-r207-Owner000PureSplitSource-2039'; A=D/'R5-r207-Owner000PhysicalGenericV4-2039'; W=D/'R5-r207-Owner001PhysicalPureSourceV1-2039'\n",
"""D=Path(__file__).resolve().parent
P=D/'R5-r207-PackedDataSourceV7-2039'
Q=D/'R5-r207-Owner000PureSplitSource-2039'
A=D/'R5-r207-Owner000PhysicalGenericV4-2039'
B0=D/'R5-r207-Owner000ProductBundleActual-2039'
B1=D/'R5-r207-Owner001CommonRightV2Source-2039'
CR=D/'R5-r207-Owner001CommonRightSource-2039'
T1=D/'R5-r207-Owner001PhysicalPureSourceV1-2039'
parser=argparse.ArgumentParser(description='Dedicated-only physical owner source, no proof or rank execution')
parser.add_argument('--owner',type=int,required=True,choices=[2,3,4,9,10,11,12,13,14,15,16])
parser.add_argument('--source-only',required=True,action='store_true')
opt=parser.parse_args();i=opt.owner;t=f'{i:03d}'
W=D/f'R5-r207-Owner{t}PhysicalPureSourceV1-2039'
B=D/f'R5-r207-Owner{t}CommonRightV2Source-2039'
assert not W.exists() and not B.exists()
""")
g=once(g,
"M=json.loads((P/'manifest.json').read_text());i=1;t=f'{i:03d}';assert M['ownerCharts'][i]['rows']==M['ownerCharts'][0]['rows'];W.mkdir(exist_ok=False)\n",
"""# Fail closed on every prior source/manifest and accepted proof seal before creating output directories.
assert hash(D/'generate_r207_owner001_common2039.py')=='de8b6042fcea79eb8b3977a6db00bf0a5b5a1ece0b72a50529ad60166ba31b20'
assert hash(T1/'manifest.json')=='ed981580e7fe4508a628bf9dc4becb7c865b16413fae1f2df7b3d994521d420b'
assert hash(B1/'manifest.json')=='b62aa1ccd1fd4fb803e8be8f4f4b7da384512d6cc61ea221a47f77e4fe39b73c'
oldPure=json.loads((T1/'manifest.json').read_text())
for k,v in oldPure['inputs'].items():
    assert hash(D/k)==v,(k,v)
oldBundle=json.loads((B1/'manifest.json').read_text())['R5R207Owner001Bundle2039']
assert hash(B1/'R5R207Owner001Bundle2039.lean')==oldBundle['sourceSHA']
assert hash(B1/'CheckR5R207Owner001Bundle2039.lean')==oldBundle['typeSHA']
seals={}
def verify_seal(folder,module,digest):
    q=folder/(module+'.PASS')
    assert hash(q)==digest,(q,digest)
    seals[str(q.relative_to(D))]=digest
    for line in q.read_text().splitlines():
        hh,leaf=line.split(None,1);leaf=leaf.strip()
        assert Path(leaf).name==leaf and hash(folder/leaf)==hh,(q,leaf)
verify_seal(B0,'R5R207Owner000Bundle2039','e110e2d59834abefab22aba9a1cce2596269703bfb6d7d2c0c2100d91efd744c')
verify_seal(B0,'CheckR5R207Owner000Bundle2039','18d8d80b1a52e19821d6add8952d899c5a6cc64bbb75690f5c24ef6e48b7700e')
verify_seal(Q,'R5ActualR207Owner000PureData2039','4e2bdec647bbf82f19535bc5e3be25c991e158b1c87a7bbc2dc1dca745bcb8f3')
verify_seal(Q,'CheckR5ActualR207Owner000PureData2039','756316453d648541ee1c81ab92da5e12d4e71ab842ec5b28f5d02b8f2991f1a3')
verify_seal(A,'R5ActualR207Owner0002039','e91cedf570a8f52bb652965ad6b1f5e75602f806b359ffc90d1f383a94e7d3f4')
verify_seal(A,'CheckR5ActualR207Owner0002039','21c892c43adcc4a900796fc1e48b8352d3343187644f128f5e998c24230f78e9')
verify_seal(CR,'FAR5PackedRectCommonRight2039','65c6d27e12a3c3a76532b23cfc0ec0bdae68797323813621e8c786401e38e486')
verify_seal(CR,'CheckFAR5PackedRectCommonRight2039','513074331a5412504ee89c7016eb053b580f3fc5afc1d2c653fbaad9e4e0e1d6')
verify_seal(B1,'R5R207Owner001Bundle2039','848fabb145876278d0d588746efbbe5168e92be3a9b996a51f546b5d665cecad')
verify_seal(B1,'CheckR5R207Owner001Bundle2039','8a6f7e9a085d5450cc490f953d52186c5ea8668ae52b3699b533c4852bd89657')
M=json.loads((P/'manifest.json').read_text())
assert M['key']==[13,21,100,207,66] and M['prime']==1000003
assert M['ownerCharts'][i]['owner']==i
assert M['ownerCharts'][i]['rows']==M['ownerCharts'][0]['rows']
assert M['ownerCharts'][i]['rows']==list(range(12))+list(range(13,33))
records={}
for tag,shape in ((f'owner{t}Projected',[32,132,66]),
                  (f'owner{t}DedicatedPaperA',[32,32,66]),
                  ('owner000Projected',[32,132,66])):
    hits=[z for z in M['products'] if z['name']==tag]
    assert len(hits)==1
    z=hits[0]
    assert z['shape']==shape
    assert hash(P/z['source'])==z['sourceSHA'] and hash(P/z['json'])==z['jsonSHA']
    j=json.loads((P/z['json']).read_text())
    assert [j['m'],j['k'],j['n']]==shape and j['p']==1000003
    records[tag]=(z,j)
prj=records[f'owner{t}Projected'][1]
pa=records[f'owner{t}DedicatedPaperA'][1]
common=records['owner000Projected'][1]
assert all(prj[f]==common[f] for f in ('right','wideRight','base','quotientBase'))
assert pa['right']==prj['rem']
""")
g=once(g,
"def read(p):inputs[str(p)]=hash(p);return p.read_text()\n",
"""def read(p):
 inputs[str(p.relative_to(D))]=hash(p)
 return p.read_text()
""")
# Assemble the actual Projected+PaperA bundle from the accepted owner001 proof body.
# The only replaced numeric content is each original pinned raw 'def data' body.
# Crucially, the Projected validity proof uses the actual owner000 common-right lemma;
# the PaperA validity proof remains literal and owner-specific.
g=once(g,
"pr=raw('Projected')\n",
"""pr=raw('Projected')
pap=raw('DedicatedPaperA')
for z,j in records.values():
 inputs[str((P/z['source']).relative_to(D))]=z['sourceSHA']
 inputs[str((P/z['json']).relative_to(D))]=z['jsonSHA']
template=read(B1/'R5R207Owner001Bundle2039.lean')
checkTemplate=read(B1/'CheckR5R207Owner001Bundle2039.lean')
pattern=r'(?ms)^def data : PackedRectLiteral2039 where\\n.*?(?=^theorem data_valid)'
def one_data(s):
 hits=re.findall(pattern,s);assert len(hits)==1
 return hits[0]
bodies=iter([one_data(pr),one_data(pap)])
assert len(re.findall(pattern,template))==2
bundle=re.sub(pattern,lambda m:next(bodies),template).replace('owner001','owner'+t)
check=checkTemplate.replace('Owner001','Owner'+t).replace('owner001','owner'+t)
assert f'namespace R5Packedr207_owner{t}Projected2039' in bundle
assert f'namespace R5Packedr207_owner{t}DedicatedPaperA2039' in bundle
assert bundle.count('PackedRectLiteral2039.valid_of_common_right2039')==1
assert 'R5Packedr207_owner000Projected2039.data_valid rfl rfl rfl rfl' in bundle
assert bundle.count('theorem data_valid')==2 and bundle.count('theorem data_sound')==2
assert one_data(pr) in bundle and one_data(pap) in bundle
# All original hashes and common equalities have now been checked.
W.mkdir(exist_ok=False);B.mkdir(exist_ok=False)
bm=f'R5R207Owner{t}Bundle2039'
(B/(bm+'.lean')).write_text(bundle)
(B/('Check'+bm+'.lean')).write_text(check)
bundleMeta={
 bm:{'sourceSHA':hash(B/(bm+'.lean')),'typeSHA':hash(B/('Check'+bm+'.lean'))},
 'owner':i,'status':'SOURCE ONLY; no new Lean or rank execution',
 'originalManifestSHA':hash(P/'manifest.json'),
 'generatorSHA':hash(Path(__file__).resolve()),
 'parents':seals,
 'inputs':dict(inputs)}
(B/'manifest.json').write_text(json.dumps(bundleMeta,indent=2)+'\\n')
""")
g=once(g,
"(W/'manifest.json').write_text(json.dumps(dict(status='SOURCE ONLY actual common-right/selection transport, pending new literal checks',inputs=inputs,outputs=outs),indent=2)+'\\n')\nprint(len(outs))\n",
"""(W/'manifest.json').write_text(json.dumps(dict(
 owner=i,status='SOURCE ONLY actual common-right/selection transport, pending new literal checks',
 generatorSHA=hash(Path(__file__).resolve()),
 originalManifestSHA=hash(P/'manifest.json'),
 bundleManifestSHA=hash(B/'manifest.json'),
 parents=seals,inputs=inputs,outputs=outs),indent=2)+'\\n')
print('OWNER',t,'BUNDLE_MANIFEST',hash(B/'manifest.json'),'PURE_MANIFEST',hash(W/'manifest.json'),'PURE_OUTPUTS',len(outs))
""")
# The rest is byte-for-byte the accepted owner001 generator's Lean-source
# construction: true arm reads, 6 pure chunks, PureValid and physical Mixed.

# Accepted original bundle verifier. Preserve exact runtime, lock, stop-first,
# independent K, strict warning gate, type audit and allowed three axioms.
v=pin('verify-r207-owner001-common-right-v2-2039.sh',
      'fa54a5b8a1c12fbf6825e3d9cdc65d7e09e3f15f226b63c5da78bc2572d30b55')
owner_gate="""case "${H3_R207_OWNER_ID:-}" in
  2|3|4|9|10|11|12|13|14|15|16) ;;
  *) echo 'invalid dedicated owner';exit 20;;
esac
printf -v O '%03d' "$H3_R207_OWNER_ID"
export H3_R207_OWNER_ID
[[ "${H3_R207_BUNDLE_MANIFEST_SHA:-}" =~ ^[0-9a-f]{64}$ ]] || { echo 'missing exact bundle manifest SHA';exit 20; }
"""
v=once(v,'set -euo pipefail\n','set -euo pipefail\n'+owner_gate)
v=once(v,'D=R5-r207-Owner001CommonRightV2Source-2039','D=R5-r207-Owner${O}CommonRightV2Source-2039')
v=once(v,
"printf '%s  manifest.json\\n' 'b62aa1ccd1fd4fb803e8be8f4f4b7da384512d6cc61ea221a47f77e4fe39b73c' |sha256sum -c -\n",
"""printf '%s  manifest.json\\n' "$H3_R207_BUNDLE_MANIFEST_SHA" |sha256sum -c -
[ "$#" -eq 1 ] && [ "$1" = "R5R207Owner${O}Bundle2039" ] || { echo 'exact next owner bundle only';exit 20; }
(cd "$W/R5-r207-Owner001CommonRightSource-2039";for m in FAR5PackedRectCommonRight2039 CheckFAR5PackedRectCommonRight2039;do sha256sum -c "$m.PASS" >/dev/null;done)
""")
v=once(v,'import json,hashlib,sys,subprocess\n','import json,hashlib,sys,subprocess,os\n')
v=once(v,
"if m=='R5R207Owner001Bundle2039' and 'FAR5PackedRectCommonRight2039' not in ms:",
"if m==f\"R5R207Owner{int(os.environ['H3_R207_OWNER_ID']):03d}Bundle2039\":")
v=once(v,
"for m in ms:\n assert sha(m+'.lean')",
"assert D['owner']==int(os.environ['H3_R207_OWNER_ID'])\nfor m in ms:\n assert sha(m+'.lean')")
# Accepted pure/physical runner: exact separate source and actual bundle gate.
u=pin('verify-r207-owner001-pure-and-physical-v1-2039.sh',
      'd4e119f7db807840025c5f66720d28124141f3f62e02b224ac3269d3e93627c2')
u=once(u,'set -euo pipefail\n','set -euo pipefail\n'+owner_gate+
"""[[ "${H3_R207_PURE_MANIFEST_SHA:-}" =~ ^[0-9a-f]{64}$ ]] || { echo 'missing exact pure manifest SHA';exit 20; }
export H3_R207_BUNDLE_MANIFEST_SHA H3_R207_PURE_MANIFEST_SHA
""")
u=once(u,'H3_R207_OWNER001_PURE_CHECK_APPROVED','H3_R207_DEDICATED_PURE_CHECK_APPROVED')
u=once(u,'D="$W/R5-r207-Owner001PhysicalPureSourceV1-2039"','D="$W/R5-r207-Owner${O}PhysicalPureSourceV1-2039"')
u=once(u,'B1="$W/R5-r207-Owner001CommonRightV2Source-2039"','B1="$W/R5-r207-Owner${O}CommonRightV2Source-2039"')
u=once(u,
'(cd "$B1";sha256sum -c R5R207Owner001Bundle2039.PASS >/dev/null;sha256sum -c CheckR5R207Owner001Bundle2039.PASS >/dev/null)',
'''(cd "$B1";printf '%s  manifest.json\\n' "$H3_R207_BUNDLE_MANIFEST_SHA" |sha256sum -c -;sha256sum -c "R5R207Owner${O}Bundle2039.PASS" >/dev/null;sha256sum -c "CheckR5R207Owner${O}Bundle2039.PASS" >/dev/null)
(cd "$CR";sha256sum -c FAR5PackedRectCommonRight2039.PASS >/dev/null;sha256sum -c CheckFAR5PackedRectCommonRight2039.PASS >/dev/null)''')
u=once(u,'import hashlib,json,sys,subprocess\n','import hashlib,json,sys,subprocess,os\n')
u=once(u,
"assert sha(d/'manifest.json')=='ed981580e7fe4508a628bf9dc4becb7c865b16413fae1f2df7b3d994521d420b'",
"assert sha(d/'manifest.json')==os.environ['H3_R207_PURE_MANIFEST_SHA']")
u=once(u,
"M=json.loads((d/'manifest.json').read_text());ms=sys.argv[2:];assert len(ms)==len(set(ms));seen=set()",
"""M=json.loads((d/'manifest.json').read_text());ms=sys.argv[2:];assert len(ms)==len(set(ms));seen=set()
i=int(os.environ['H3_R207_OWNER_ID']);t=f'{i:03d}'
assert M['owner']==i and M['bundleManifestSHA']==os.environ['H3_R207_BUNDLE_MANIFEST_SHA']
assert all(m.startswith(f'R5ActualR207Owner{t}') for m in ms)
# All generated source hashes and dependency PASS seals are checked below.
""")
# Do not overwrite any original or prior changed source.
out={
 'generate_r207_dedicated_owner_common_v2_2039.py':g,
 'verify-r207-dedicated-owner-common-right-v2-2039.sh':v,
 'verify-r207-dedicated-owner-pure-and-physical-v1-2039.sh':u
}
for name in out: assert not (D/name).exists(),name
for name,src in out.items():
    q=D/name
    with q.open('x') as f:f.write(src)
    print(name,H(q))
