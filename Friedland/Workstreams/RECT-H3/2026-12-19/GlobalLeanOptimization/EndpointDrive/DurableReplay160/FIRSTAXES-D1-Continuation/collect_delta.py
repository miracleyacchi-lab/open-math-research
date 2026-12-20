from pathlib import Path
import json,re
root=Path("h3-next-physical/publish"); dst=root/"D1"
base=Path("h3-durable-restart/sealed")
known={"ThirdAllocA17B0", "ThirdAllocA17B1Residual0", *(f"ThirdAllocA17B0Residual{i}" for i in range(4)),
       "BandActualFront","BandPhysicalWindows","BandRowOperations",
       "LowDeficitSingleCentreRouted","BandPairPilotRow1","BandPairPilotRow134","ThirdAllocA19B0Residual3"}
for f in (root/"raw-dirs.txt",root/"raw-dirs-02.txt"):
    if f.exists(): known.update(n.split("-")[0] for n in f.read_text().split())
rows=[(p.parent.name,json.loads(p.read_text())) for p in sorted(base.glob("*/receipt.json"))]
chosen=[(n,r) for n,r in rows if r["key"]["module"] not in known and (r["key"]["module"].startswith(("ThirdAlloc","SixOne","BandPairPilotRow")))]
(dst/"raw-dirs.txt").write_text("".join(n+"\n" for n,_ in chosen))
s="module\tposition\tsource_sha256\tstrict_s\tkernel_s\n"
for _,r in chosen:
    k=r["key"];s+="\t".join([k["module"],k["position"],k["source"],str(r["strict"]["seconds"]),str(r["kernel"]["seconds"])])+"\n"
(dst/"RAW-PASS.tsv").write_text(s)
third=[r["key"]["position"].split(":")[1] for _,r in rows if r["key"]["module"].startswith("ThirdAlloc") and ":append-only" not in r["key"]["position"]]
B=[r["key"]["module"] for _,r in rows if r["key"]["module"].startswith("BandPairPilotRow")]
print("finite negative arithmetic =",sum(len(p.split(",")) for p in third))
print("literal BAND pair rows =",len(B))
print("new raw receipts =",len(chosen))
print("FIRSTAXES =",[r["key"]["module"] for _,r in rows if r["key"]["module"].startswith("SixOne")])
