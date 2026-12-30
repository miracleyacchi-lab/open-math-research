#!/usr/bin/env python3
"""SOURCE ONLY. Fix explicit theorem type in selected still-unverified
r207 packed product source, same data, proof term and theorem predicate.
No execution until actual radial pilot confirms exact syntax/proof;
then parent authorizes a batch of named remaining original modules."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,subprocess

def h(p):return sha256(p.read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser()
    p.add_argument('packed',type=Path);p.add_argument('acceptedPilot',type=Path);p.add_argument('fresh',type=Path)
    p.add_argument('products',nargs='+')
    a=p.parse_args()
    if os.environ.get('H3_R207_PRODUCT_SOURCE_CORRECTION_APPROVED')!='1':raise SystemExit('explicit parent selected correction approval required')
    # Exact actual radial pilot proof must have both accepted manifests.
    m='R5Packedr207_radialRREF2039'
    assert h(a.acceptedPilot/(m+'.lean'))=='abfce48b6305bcf6578338f8a6cdc3eb78e21fb5253726361dd83360526918d4'
    for k in [m,'Check'+m]:
        subprocess.run(['sha256sum','-c',k+'.PASS'],cwd=a.acceptedPilot,check=True,stdout=subprocess.DEVNULL)
    mp=a.packed/'manifest.json'
    assert h(mp)=='6b1c9d2e1717893ed25e90d7b4f2e5da016ca14314fa3d3f2a66d204fa32d026'
    z=json.loads(mp.read_text());assert z['key']==[13,21,100,207,66] and z['prime']==1000003
    products={x['name']:x for x in z['products']};assert len(products)==128
    assert len(a.products)==len(set(a.products)) and all(n in products and n!='radialRREF' for n in a.products)
    a.fresh.mkdir(exist_ok=False)
    meta={}
    for n in a.products:
        x=products[n];src=a.packed/x['source'];assert h(src)==x['sourceSHA']
        m,k,n=x['shape'];p=z['prime'];before=f'theorem data_sound := data.sound {m} {n} {k} {p} data_valid'
        after=f'theorem data_sound : data.L {m} {k} {p} * data.R {n} {k} {p} = data.result {m} {n} {p} := data.sound {m} {n} {k} {p} data_valid'
        old=src.read_text();assert old.count(before)==1
        text=old.replace(before,after)
        assert text.replace(after,before)==old
        dst=a.fresh/src.name;dst.write_text(text)
        meta[dst.name]={'oldSHA':h(src),'newSHA':h(dst),'oldLine':before,'newLine':after,'shape':x['shape']}
    (a.fresh/'manifest.json').write_text(json.dumps({'status':'source-only explicit theorem type correction, original product data/proof body byte unchanged; radial pilot required actual accepted; corrected module not yet verified','inputSHA':h(mp),'pilotSourceSHA':'abfce48b6305bcf6578338f8a6cdc3eb78e21fb5253726361dd83360526918d4','modules':meta},indent=2)+'\n')
if __name__=='__main__':main()
