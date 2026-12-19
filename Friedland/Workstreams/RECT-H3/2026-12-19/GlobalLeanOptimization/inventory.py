"""Read-only public source/blob inventory; presence is not verification.
Run from open-math-research after fetching the pinned refs; --list emits TSV.
"""
import argparse
import collections
import pathlib
import subprocess

REFS={
    'main':'c47b148dbdaca0e5167b77da283095be52876767',
    'foundations':'9445f2db0e73e816ea7a2013cda402fdcaac96ba',
    'non-equality':'250ff5bd457571789a7a969407d3b3bed12a0b3d',
    'wave36':'d367950139538e540e52769a5f49dd9bf3ef0db7',
    'eleven':'44444ad2b37ab88b1f32330e544027de08c1e8cb',
    'item4':'32066b278cf308f941c30ba94b67afad085b5cc6',
}
root='Friedland/Workstreams/RECT-H3'
parser=argparse.ArgumentParser()
parser.add_argument('--list', action='store_true')
args=parser.parse_args()
union=set()
if args.list: print('ref\tsnapshot\tblob\tclass\tpath')
else: print('ref snapshot all lean log-ish paper/md data/other')
for name,h in REFS.items():
    data=subprocess.check_output(['git','ls-tree','-rz','--full-tree',h,'--',root])
    summary=collections.Counter()
    for part in data.decode().split('\0'):
        if not part: continue
        header,path=part.split('\t',1)
        _,typ,oid=header.split()
        if typ!='blob': continue
        p=pathlib.PurePosixPath(path)
        if p.suffix=='.lean': kind='lean'
        elif p.suffix in {'.log','.stats'} or 'VERIFIED-' in p.name: kind='log-ish'
        elif p.suffix in {'.md','.pdf','.tex'}: kind='paper/md'
        else: kind='data/other'
        union.add((oid,kind))
        summary[kind]+=1
        if args.list: print(name,h,oid,kind,path,sep='\t')
    if not args.list:
        print(name,h,sum(summary.values()),*(summary[k] for k in ('lean','log-ish','paper/md','data/other')))
if not args.list:
    print('unique-blob totals', dict(collections.Counter(k for _,k in union)))
