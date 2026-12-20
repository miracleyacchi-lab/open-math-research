from pathlib import Path
import json
out=Path("h3-paper-v4-audit")
p=Path("h3-next-physical/publish")
old={"ThirdAllocA17B0","ThirdAllocA17B1Residual0",*[f"ThirdAllocA17B0Residual{i}" for i in range(4)],
     "BandActualFront","BandPhysicalWindows","BandRowOperations","BandPairPilotRow1","BandPairPilotRow134","ThirdAllocA19B0Residual3",
     "SixOneD1ThirdBlocks","SixOneOddBudgetD1","SixOneD1ClusterMinor","SixOneD1CommonMinor","SixOneActualOrdinary143",
     "LowDeficitSingleCentreRouted"}
for f in (p/"raw-dirs.txt",p/"raw-dirs-02.txt"):
    old.update(x.split("-")[0] for x in f.read_text().split())
old.update(x.split("\t")[0] for x in (out/"PRIOR-RAW-PASS.tsv").read_text().splitlines()[1:])
items=[(x,json.loads(x.read_text())) for x in Path("h3-durable-restart/sealed").glob("*/receipt.json")]
items.sort(key=lambda x:(x[1]["key"]["module"],x[0].parent.name))
new=[(x,j) for x,j in items if j["key"]["module"] not in old]
(out/"NEW-RAW-DIRS.txt").write_text("".join(x.parent.name+"\n" for x,j in new))
s="module\tposition\tsource_sha256\tstrict_sec\tkernel_sec\n"
for x,j in new:
    k=j["key"]; s+="\t".join([k["module"],k["position"],k["source"],str(j["strict"]["seconds"]),str(j["kernel"]["seconds"])])+"\n"
(out/"NEW-RAW-PASS.tsv").write_text(s)
third=sum(len(j["key"]["position"].split(":")[1].split(",")) for _,j in items if j["key"]["module"].startswith("ThirdAlloc") and ":append-only" not in j["key"]["position"])
band=sum(j["key"]["module"].startswith("BandPairPilotRow") for _,j in items)
print(f"Third arithmetic {third}/160\nBAND pair rows {band}/135\nNew raw receipts {len(new)}\nFIRSTAXES/UPPER47: "+", ".join(j["key"]["module"] for _,j in new if j["key"]["module"].startswith(("SixOne","Upper47"))))
