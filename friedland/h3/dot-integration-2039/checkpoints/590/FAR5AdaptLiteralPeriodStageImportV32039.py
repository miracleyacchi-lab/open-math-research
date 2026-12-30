#!/usr/bin/env python3
"""SOURCE ONLY adapter, preserve exact generated source old directory.
Only change direct import of failed band stage helper to accepted
V3 module; no proof body/data or FQN changes, no rank/Lean execution."""
from pathlib import Path
from hashlib import sha256
import json,os,argparse

def h(p):return sha256(p.read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser();p.add_argument('original',type=Path);p.add_argument('fresh',type=Path);a=p.parse_args()
    if os.environ.get('H3_R207_STAGE_IMPORT_ADAPT_APPROVED')!='1':raise SystemExit('explicit parent import-only adaptation approval')
    m=a.original/'source_manifest.json';assert h(m)=='bc8865835f845fd2496d7652e08010f42064b64b1de533e7f6863883b33687be'
    M=json.loads(m.read_text());a.fresh.mkdir(exist_ok=False)
    entries={};changes=0
    for n,s in M['modules'].items():
        src=a.original/n;assert h(src)==s
        raw=src.read_text()
        corrected=raw.replace('import FAR5LiteralBandedStageData2039\n','import FAR5LiteralBandedStageDataV32039\n')
        if corrected!=raw:
            changes+=1
            assert corrected.replace('import FAR5LiteralBandedStageDataV32039\n','import FAR5LiteralBandedStageData2039\n')==raw
        dst=a.fresh/n;dst.write_text(corrected)
        entries[n]={'oldSHA':s,'newSHA':h(dst),'changed':corrected!=raw}
    assert changes==2
    (a.fresh/'source_manifest.json').write_text(json.dumps({'status':'source-only import adaptation to LiteralBandedStageDataV3, same theorem names/bodies/data; other 27 sources unchanged.','oldManifestSHA':h(m),'inputSHA':M['inputSHA'],'modules':{n:x['newSHA'] for n,x in entries.items()},'exactDiff':entries},indent=2)+'\n')
if __name__=='__main__':main()
