#!/usr/bin/env python3
"""Offline delta audit for the nine previously verified square-H2 groups.
Use a SHA-verified earlier full-closure audit plus the six precise candidate
archives; do not compile or rewrite any Lean proof. This is not final kernel
acceptance: rerun the full replay on the V10-generated receipt.
"""
import argparse,hashlib,json,zipfile,re
from collections import defaultdict
from pathlib import Path
from audit_final_replay_inputs import collect,need,filehash
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--archives',type=Path,default=Path('.'))
    p.add_argument('--report',type=Path,default=Path('preserved_groups_audit.json'))
    p.add_argument('--inventory',type=Path,default=Path('square_checkpoint_inventory_2020.json'))
    p.add_argument('--source',type=Path,default=Path('preflight_1707.zip'))
    p.add_argument('--prior-audit',type=Path,default=Path('replay_audit_21.zip'))
    a=p.parse_args()
    inv=json.loads(a.inventory.read_text())
    oldzip=a.source
    audit=a.prior_audit
    need(filehash(oldzip)==inv['source_preflight']['sha256'],'source ZIP digest')
    need(filehash(audit)=='1a30510a8e6ee02ee1aa64d882242918ddb06bfca924d9fc7e742c34848c0bac','audit ZIP digest')
    with zipfile.ZipFile(oldzip) as z: old=json.loads(z.read('source_receipt.json'))
    with zipfile.ZipFile(audit) as z: prev=json.loads(z.read('replay.json'))
    need(prev['candidate_archives']==prev['present_archives']==150 and not prev['absent_artifacts'],'incomplete previous audit')
    catalog={x['id']:x for x in inv['artifacts']}
    baseid=16837508013
    base=a.archives/f'checkpoint_{baseid}.zip'
    need(filehash(base)==catalog[baseid]['sha256'],'baseline digest')
    with zipfile.ZipFile(base) as z: b=json.loads(z.read('receipt.json'))
    roots={case:row['module'] for case,row in b['cases'].items() if case!='8_33'}
    need(len(roots)==9 and all(b['cases'][k]['kernel_accepted'] is True for k in roots),'baseline verdict')
    root_hashes={n:b['checked'][n]['source'] for n in roots.values()}
    need(all(root_hashes[n]==old['split_cases'][k]['original'] for k,n in roots.items()),'source identity')
    gone={m for m in old['closure'] if any(re.match(re.escape(n)+r'Part',m) for n in roots.values())}
    expected={m:root_hashes.get(m,h) for m,h in old['closure'].items() if m not in gone}
    need(len(gone)==567 and len(expected)==15032 and gone<=set(prev['missing_modules']),'closure delta')
    deps={d for n in roots.values() for d in b['checked'][n]['dependencies']}
    ids={prev['chosen_artifact'][d] for d in deps}|{baseid}
    options=defaultdict(list);versions=set()
    for i in sorted(ids):
        zpath=a.archives/f'checkpoint_{i}.zip'
        need(filehash(zpath)==catalog[i]['sha256'],'archive digest '+str(i))
        with zipfile.ZipFile(zpath) as z:collect(z,catalog[i],expected,old,options,versions)
    checked={}
    for d in sorted(deps):
        matches=[x for x in options[d] if x[2]==prev['chosen_artifact'][d]]
        need(len(matches)==1,'chosen artifact identity '+d)
        checked[d]=matches[0][1]
    for n in roots.values():
        matches=[x for x in options[n] if x[2]==baseid]
        need(len(matches)==1,'baseline root '+n)
        need(all(checked[d]==h for d,h in matches[0][0].items()),'dependency object mismatch '+n)
    result={'status':'BASELINE_GROUP_DELTA_AUDIT_PASS','prior_archive_audit_sha256':filehash(audit),'baseline_artifact':baseid,
        'exact_restored_root_hashes':root_hashes,'direct_dependencies_matched':len(checked),'archives':sorted(ids),
        'unchanged_prior_accepted_modules':prev['dependency_hash_closed_modules'],
        'projected_closure_modules':len(expected),'projected_dependency_hash_closed_modules':prev['dependency_hash_closed_modules']+len(roots),
        'obsolete_split_modules_removed':len(gone),'projected_missing_modules':len(expected)-prev['dependency_hash_closed_modules']-len(roots),
        'source_only_not_kernel_acceptance':True}
    a.report.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
