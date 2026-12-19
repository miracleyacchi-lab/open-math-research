"""Reproduce bounded static import traversal. No compilation or arbitrary ambiguity resolution."""
import subprocess as sp,re,collections,sys
PIN_BASE="d367950139538e540e52769a5f49dd9bf3ef0db7"
PIN_ITEM="32066b278cf308f941c30ba94b67afad085b5cc6"
ROOT="Friedland/Workstreams/RECT-H3"
roots = """PaperOrder126 ReferenceExclusionsSlim136 OfficialCore107 BoundaryPlateau PlateauEndpoint
MidLowerResult NarrowFinal28 U35Final CenteredCyclicNumeric CenteredSeparated CenteredHistogramLabels
EarlyScope127 EarlyDiagonal127 ThirdUnified109 ThirdWingGate110 ThirdThinRemainder109
FirstAxesTerminal127 PairComplete36 SixOneReceiverToGrid145 SmallDeficit87
SplitGeneralReceiverOpen186 OuterNearReceiverMinor54 OuterNearReceiverFrame59
ProjectiveDescendedContact142 ProjectiveDominantAfterRadials108
HigherSameRealizedCharge143 CoreFanPointwisePhysicalUpper566
CoreFanMotionGaleMax351 CoreFanMotionRowRange294 CoreFanMotionSupportRank297 CoreFanMotionSupportCovector549
CoreFanSameGramRationalWordArc605 CoreFanCanonicalVerticalRead597 CoreFanHighChartTests596
CoreFanActualRealCancellation624 CoreFanSameGramOwnedPhysicalSections629 CoreFanGridTerminal206
PencilGrid39 MixedTerminal40 FlagBand34 AspectTerminal36 WideAllThird35 WideBackFinal30
SmallWideFastCatalog148 ProjectedLift ProjectedTangent SmallModGrid""".split()
canon = {"Target":"/2026-12-16/paper/Lean/Target.lean",
"CoreFanSameGramRationalWordArc605":"/Lean-Item4-Checkpoint/src/CoreFanSameGramRationalWordArc605.lean",
"BoundaryPlateau":"/PaperProofFromH3-LeanRound127/Axes/BoundaryPlateau.lean"}
blobs=collections.defaultdict(dict)
for pin in (PIN_BASE,PIN_ITEM):
 for ent in sp.check_output(["git","ls-tree","-z","-r",pin,"--",ROOT]).split(b"\0"):
  if not ent:continue
  h,path=ent.decode().split("\t",1)
  if not path.endswith(".lean"): continue
  _,_,oid=h.split()
  mod=path.rsplit("/",1)[1][:-5]
  blobs[mod].setdefault(oid,[]).append((pin,path))
out=set()
rows=[]
def walk(m):
 if m in out: return
 out.add(m)
 if m.startswith(("Mathlib.","Lean.","Batteries.","Init.","Std.")) or m in {"Mathlib","Lean","Init","Std"}:
  rows.append((m,"toolchain","-","-",""));return
 opts=blobs[m]
 if m in canon:
  selected={k:v for k,v in opts.items() if any(path.endswith(canon[m]) for _,path in v)}
  if selected:opts=selected
 if len(opts)!=1:
  states="AMBIGUOUS" if opts else "NOT_INDEXED"
  rows.append((m,states,"-","|".join(k+":"+v[0][1] for k,v in list(opts.items())[:6]),""))
  return
 blob,refs=next(iter(opts.items()))
 pin,path=refs[0]
 s=sp.check_output(["git","cat-file","blob",blob]).decode()
 imports=[]
 for ln in s.splitlines():
  r=re.match(r"^\s*(?:public\s+)?import\s+(.+)",ln)
  if r:imports+=r[1].split("--",1)[0].split()
 rows.append((m,pin,blob,path,",".join(imports)))
 for k in imports:walk(k)
for r in roots:walk(r)
print("module\tpin-or-boundary\tblob\tpath-or-candidates\tdirect-imports")
for t in sorted(rows): print(*t,sep="\t")
print(collections.Counter(r[1] if len(r[1])!=40 else "EXACT_BLOB" for r in rows),file=sys.stderr)
