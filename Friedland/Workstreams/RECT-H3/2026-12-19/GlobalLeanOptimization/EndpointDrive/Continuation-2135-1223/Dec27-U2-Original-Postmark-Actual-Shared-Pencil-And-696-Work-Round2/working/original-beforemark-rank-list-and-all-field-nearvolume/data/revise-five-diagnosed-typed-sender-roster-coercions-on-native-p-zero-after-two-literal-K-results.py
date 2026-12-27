from pathlib import Path as P
import json
p=P(__file__).parent;s=p/'selected'
reg=p/'reviewed-exact-replacements-native-p0-after-real-frontend.json';dic=json.loads(reg.read_bytes())
def put(g,t):
 if g.exists():assert g.read_text()==t
 else:g.write_text(t)
def rev(orig,prior,sfx,fn):
 f=next(s.glob(prior));o=next(s.glob(orig));g=o.with_name(o.stem+sfx+'.lean');z=fn(f.read_text());assert z!=f.read_text();put(g,z);dic[o.stem]=g.stem;return g
rev('U2EveryOwnerOfTheSameOriginalAdditionalReceiver*WithSameRealR3AdditionalRowsDec27.lean','U2EveryOwnerOfTheSameOriginalAdditionalReceiver*RealTypedMarkEmbeddingR5.lean','RealTypedMarkEmbeddingR6',lambda z:z.replace('dec27 (m:=m) (d:=d) (j:=J.card) (s:=s) (t:=t) (z∘ix)','dec27 (z∘ix)'))
rev('U2OneTruePostMarkSenderInItsOriginal*Dec27.lean','U2OneTruePostMarkSenderInItsOriginal*CorrectFieldOnlyR2.lean','CorrectFieldAndLiteralFiniteImageCardR3',lambda z:z.replace('have u:=Finset.card_image_le (s:=J) (f:=expr)','have u:A.card≤J.card:=Finset.card_image_le').replace('simpa [hj] using F.one_mem','simp [hj]'))
rev('U2TheActualSenderKernelReallyHasDimension*Dec27.lean','U2TheActualSenderKernelReallyHasDimension*UsingActualCanonicalBankPart4R2.lean','UsingTypedFullSparkOverOriginalFieldR3',lambda z:z.replace('  have old:=','  have full:∀n,n≤finrank K (Fin E→K)→∀p:Fin n↪Fin b×Fin H,LinearIndependent K (w∘p):=by simpa only[Module.finrank_pi,Fintype.card_fin] using live\n  have old:=').replace(' w (by simpa only [Module.finrank_pi,Fintype.card_fin] using live) sel',' w full sel'))
reg.write_text(json.dumps(dic,indent=2)+'\n')
