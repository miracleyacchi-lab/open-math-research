#!/usr/bin/env python3
"""Write the short tag/receiver instantiations from checked R0 templates."""
import argparse,json,re
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("receipt",type=Path)
p.add_argument("tags_template",type=Path)
p.add_argument("receiver_template",type=Path)
p.add_argument("--receiver",type=int,required=True)
p.add_argument("--output",type=Path,required=True)
q=p.parse_args()
z=json.loads(q.receipt.read_text())
g=q.receiver
x=next(t for t in z["receivers"] if t["receiver"]==g)
a,b,c,r=(z[k] for k in ("a","b","c","rank"))
u,n,s,w=len(x["unit_slots"]),len(x["bank_slots"]),len(x["columns"]),x["width"]
assert n+u==s and w==b-z["owner_counts"][g]
old=(a,b,c,g)==(17,76,147,0)
new=f"PairedCatalogInputA{a}B{b}C{c}"
middle="PairedCatalogPilotMiddle190" if old else f"{new}MiddleR{g}"
tags="PairedCatalogPilotTags191" if old else f"{new}TagsR{g}"
receiver="PairedCatalogPilotReceiver190" if old else f"{new}ReceiverR{g}"
def sub(src):
 # These templates contain no concrete integer lists.
 src=src.replace("PairedCatalogPilotMiddle190",middle).replace("PairedCatalogPilotTags191",tags)
 src=src.replace("tag_eq_of_readback 0","tag_eq_of_readback INDEXMARK").replace("(0 : Fin 17)","(INDEXMARK : Fin 17)")
 d={17:a,76:b,147:c,798:r,54:s,33:u,21:n,30:w}
 src=re.sub(r"\b(17|76|147|798|54|33|21|30)\b",lambda h:str(d[int(h[0])]),src)
 # New module names already include the correct index and therefore don't match R0,
 # except for nonbaseline g=0, in which case this replacement is the identity.
 src=src.replace("InputA17B76C147",f"InputA{a}B{b}C{c}").replace("Pilot17_76_147",f"Pilot{a}_{b}_{c}")
 src=src.replace("R0",f"R{g}").replace("INDEXMARK",str(g))
 src=src.replace("pilot1776147_receiver0",f"pilot{a}{b}{c}_receiver{g}")
 return src
q.output.mkdir(exist_ok=True,parents=True)
(q.output/(tags+".lean")).write_text(sub(q.tags_template.read_text()))
(q.output/(receiver+".lean")).write_text(sub(q.receiver_template.read_text()))
