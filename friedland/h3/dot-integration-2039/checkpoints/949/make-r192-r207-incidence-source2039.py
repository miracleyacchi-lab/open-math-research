# save as make-r192-r207-incidence-source2039.py, run from h3-dot-fa-lead
from pathlib import Path
import hashlib,json,re
W=Path(".")
S={
 "FAV24IncidencePlanV2_2039":"da278566a6e1b6abbdd38813c4a76d9173853593fe91786eb44ba316506b6fe9",
 "FAV24R219IncidenceReceiverArithmeticV3_2039":"3d35ba406be6960b4238a8106fae2ef333243fe2acb3e50bfc2e9c852be618bc",
 "FAV24R219IncidenceOrdinaryArithmeticV2_2039":"ade08e52a32f2abe31dc24710de5ca1eb857b0fa12ea49e259dfdabd4f6e1dff",
 "FAV24R219DetWitnessV3_2039":"24cf57f376ad94c64270b0f46f0f5059074f580461f7d6637d46f471663a0cb5",
 "FAV24IncidenceFixedMarksV6_2039":"65d450f41d60fecf1f4061fa7b27c7f2f0b9e0ffbb3f1cddf34021c3372b1318",
 "FAV24R219IncidenceFinalLocalFillV4_2039":"743102231e6e335e2e59d1f8dcf8d9c73828d8dc7af969689b2e7fc345db4d7a",
 "CheckFAV24R219IncidenceFinalLocalFillV4_2039":"3f2065fca166d6a481bf1a14873c8ffee2b603c41247385eaba4927445d256a4",
}
sh=lambda x:hashlib.sha256(x).hexdigest()
src={}
for name,hash0 in S.items():
    data=(W/(name+".lean")).read_bytes()
    assert sh(data)==hash0,(name,sh(data),hash0)
    src[name]=data.decode("utf-8")
oldmanifest=W/"FA-R219IncidenceFinalDAGSourceManifestV20_2039.json"
assert sh(oldmanifest.read_bytes())=="fe8d385fc5cccad0caa8a5f905aa230d1f05728023868a29f9223181a59c7179"
manifest=json.loads(oldmanifest.read_text())
cases=[
 (192,75,[14]*6+[15]*4+[16]*3,[[2,9],[9,10,11],[1,4],[2,4],[1,2],[10,12],[1,3],[4,12],[3,5],[6,7,11],[6,7,8],[0,5],[0,8]],[2,0,1,1,1,5,2,4,2,0,0,3,4],[8,0,11,10,12,3,7,0,6,0,0,9,5]),
 (207,100,[15]*4+[16]*7+[17,18],[[7,8,10,12],[2,4,12],[6,7,8],[4,5,6],[0,1,3],[0,1,2],[0,7,11],[5,8,9],[4,9,11],[1,6,11],[0,1],[2,3,10],[3,5,9,10]],[0,3,2,2,0,0,3,3,4,3,5,2,0],[0,7,9,10,0,0,4,6,3,8,2,5,0])
]
new={}
exact=[]
gate_order={}
full_order={}
def put(path,content):
    data=content.encode("utf-8")
    if path.exists():
        assert path.read_bytes()==data,("refuse historical source overwrite",str(path))
    else:path.write_bytes(data)
def arr(x):return "#"+json.dumps(x,separators=(",",":"))
for r,c,M,F,d,sp in cases:
    # SECOND independent plain integer gate audit, no matrix.
    a=13;b=21;K=[b-x for x in M]
    assert len(M)==a and sum(M)==r and all(0<x<b for x in M)
    assert max(K)<=min(M)
    for i in range(a):
        assert F[i] and len(set(F[i]))==len(F[i]) and i not in F[i]
        f=sum(K[g]-1 for g in F[i])
        assert f+d[i]+1==M[i]
        assert f+sum(M[g]+1 for g in F[i])==b*len(F[i])
        if d[i]>0: assert sp[i]!=i and sp[i] not in F[i]
    rows=[]
    for g in range(a):
        incoming=[i for i in range(a) if g in F[i]]
        Sg=[i for i in range(a) if d[i]>0 and sp[i]==g]
        O=[i for i in range(a) if i!=g and i not in incoming and i not in Sg]
        T=M[g]+sum(M[i] for i in incoming);ell=c-T
        sm=sum(M[i] for i in Sg);di=sum(d[i] for i in Sg)
        need=max(0,K[g]*ell-(di+1)*sm);avail=sum(M[i] for i in O)
        assert len(Sg)<=1 and T<=c and sm<=ell and need<=avail
        assert all(K[g]<=M[i] for i in O) and len(O)<=ell-sm
        for i in Sg:
            fi=sum(K[h]-1 for h in F[i])
            assert d[i]+1<=K[g] and max(0,K[g]-d[i]-1)<=fi and K[g]-d[i]<=K[i]
        free=ell-sm
        assert free>=4 and len(F[g])<=4
        rows.append([g,K[g],T,ell,sm,di,need,avail,avail-need])
    assert sum(x[-1] for x in rows)==r*(a+b-2)-(a*b-r)*c
    exact.append(dict(r=r,b=b,c=c,M=M,full=F,d=d,special=sp,rows=rows))
    ns=f"R{r}Incidence2039"
    P=f"FAV24R{r}IncidencePlan2039"
    A=f"FAV24R{r}IncidenceReceiverArithmetic2039"
    O=f"FAV24R{r}IncidenceOrdinaryArithmetic2039"
    D=f"FAV24R{r}DetWitness2039"
    X=f"FAV24R{r}IncidenceFixedMarks2039"
    L=f"FAV24R{r}IncidenceFinalLocalFill2039"
    names={
      "FAV24R219IncidenceReceiverArithmeticV3_2039":A,
      "FAV24R219IncidenceOrdinaryArithmeticV2_2039":O,
      "FAV24R219DetWitnessV3_2039":D,
      "FAV24R219IncidenceFinalLocalFillV4_2039":L,
    }
    def patch(s):
        for x,y in names.items():s=s.replace(x,y)
        s=s.replace("R219Incidence2039",ns).replace("grid_r219",f"grid_r{r}").replace("m_lt_22","m_lt_21")
        for x,y in ((219,r),(107,c),(22,21)):
            s=re.sub(r"\b"+str(x)+r"\b",str(y),s)
        return s
    # Literal plan: only nested original structure instance is new.
    q=src["FAV24IncidencePlanV2_2039"]
    q=q[q.index("namespace R219Incidence2039"):]
    q="import FAV24IncidencePlanV2_2039\nnamespace RectangularH3.FA2039S\n"+q
    q=patch(q)
    replacements={
      r"^def m :[^\n]+$":f"def m : Fin 13 → Nat := fun i => {arr(M)}[i.val]!",
      r"^    #\[\[.*\]\]$":"    "+arr(F),
      r"^def next \(i : Fin 13\)[^\n]+$":f"def next (i : Fin 13) : Fin 13 := ({arr([x[0] for x in F])} : Array (Fin 13))[i.val]!",
      r"^def special \(i : Fin 13\)[^\n]+$":f"def special (i : Fin 13) : Fin 13 := ({arr(sp)} : Array (Fin 13))[i.val]!",
      r"^def d \(i : Fin 13\)[^\n]+$":f"def d (i : Fin 13) : Nat := {arr(d)}[i.val]!",
    }
    for pattern,repl in replacements.items():
        q,n=re.subn(pattern,lambda _:repl,q,flags=re.M)
        assert n==1,(r,pattern,n)
    new[P]=q
    new[A]=patch(src["FAV24R219IncidenceReceiverArithmeticV3_2039"].replace("import FAV24IncidencePlanV2_2039","import "+P))
    new[O]=patch(src["FAV24R219IncidenceOrdinaryArithmeticV2_2039"])
    new[D]=patch(src["FAV24R219DetWitnessV3_2039"])
    q=src["FAV24IncidenceFixedMarksV6_2039"]
    q=q[q.index("namespace RectangularH3.FA2039S.R219Incidence2039"):]
    q="\n".join(["import FAV24IncidenceFixedMarksV6ExactTypeV2_2039","import "+A,"import "+O,
                 "open RectangularH3 Matrix","open scoped BigOperators",""])+q
    new[X]=patch(q)
    new[L]=patch(src["FAV24R219IncidenceFinalLocalFillV4_2039"].replace(
        "import FAV24IncidenceFixedMarksV6ExactTypeV2_2039","import "+X,1))
    gate_order[str(r)]=[P,A,O,D]
    full_order[str(r)]=[X,L]
    audit={
      P:["next_mem","no_self","special_away","labels_card","split_card","piv_card","plan"],
      A:["receiverGate","incomingBudget","sourceDims"],
      O:["full_le_four","free_at_least_four","positiveK","smallK_all","pinned_card","avail_card"],
      D:["detWitness"],
      X:["fixedMarks_provenance","ordinary_fixed_apart","special_fixed_apart","ordinary_special_apart"],
      L:["localFill",f"grid_r{r}"]
    }
    for name,decls in audit.items():
        typ=f"import {name}\nopen RectangularH3.FA2039S.{ns}\n"+''.join(
          f"#check @{decl}\n#print axioms {decl}\n" for decl in decls)
        # Explicit target constrains not just a printed inferred type.
        if name==L:
            typ+=f"example : RectangularH3.GridSpan 13 21 {c} {r} := grid_r{r}\n"
        assert "R219Incidence2039" not in new[name] and "grid_r219" not in new[name]
        put(W/(name+".lean"),new[name])
        put(W/("Check"+name+".lean"),typ)
        manifest[name]={"sourceSHA":sh(new[name].encode()),"typeSHA":sh(typ.encode())}
metadata=json.dumps({"status":"source generated, no new Lean or rank evaluation","pins":S,
 "schedules":exact,"gateOrder":gate_order,"fullOrder":full_order},indent=2,ensure_ascii=False)+"\n"
put(W/"FA-R192-R207-IncidenceSourcePlan2039.json",metadata)
newmanifest=json.dumps(manifest,indent=2,ensure_ascii=False)+"\n"
mf="FA-R192-R207-IncidenceDAGSourceManifest2039.json"
put(W/mf,newmanifest)
runner=(W/"verify-r219-incidence-final-dag-v20_2039.sh").read_text()
runner=runner.replace("FA-R219IncidenceFinalDAGSourceManifestV20_2039.json",mf).replace(
 "fe8d385fc5cccad0caa8a5f905aa230d1f05728023868a29f9223181a59c7179",sh(newmanifest.encode()))
put(W/"verify-r192-r207-incidence2039.sh",runner)
print("SOURCE ONLY:",gate_order,full_order)
print("Manifest SHA",sh(newmanifest.encode()))
