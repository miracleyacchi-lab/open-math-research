from pathlib import Path
import re,sys,hashlib
def fuse(base,extra,derived=False):
    if not derived and hashlib.sha256(base.encode()).hexdigest()!="0bf7f5d2e60f313f38bf99647df38f2c7381a34b63ba0dec4d08e243db9c4499":
        raise ValueError("expected the verified single-pole body")
    chunks=[base]
    for text in extra:
        text=re.sub(r"(?m)^import (?:RectPole|Multi)\n","",text)
        text=re.sub(r"(?s:/-.*?-/)|--[^\n]*","",text)
        for k,v in re.findall(r'local notation "(s|t)" => (.*)',text):
            text=text.replace('local notation "'+k+'" => '+v,'')
            a=text.index('def LeftOpen' if derived else 'theorem extend_joint_nodes')
            b=text.index('end ResearchVerification.Friedland.RectH2.AlignedSingleProduct',a)
            text=text[:a]+re.sub(r"\b"+k+r"\b",v,text[a:b])+text[b:]
        chunks.append(text)
    body="\n".join(chunks)
    body="\n".join(x.rstrip() for x in body.splitlines() if x.strip())+"\n"
    body=body.replace(" : ",":").replace(" := ",":= ").replace(" → ","→").replace("→g≠","→ g≠").replace("→ComplexWitness","→ ComplexWitness")
    print(len(body.encode()),hashlib.sha256(body.encode()).hexdigest())
    return body
if __name__=="__main__":
    folder=Path(__file__).resolve().parent
    body=fuse(Path(sys.argv[1]).read_text(),[(folder/p).read_text() for p in ("Multi.lean","Poles.lean")])
    with Path(sys.argv[2]).open("x") as out: out.write(body)
