import tempfile,sys,json,contextlib,io
from pathlib import Path
from sync import *

def main():
    with tempfile.TemporaryDirectory() as td:
        d=Path(td);bare=d/'remote.git';repo=d/'clone'
        subprocess.run(['git','init','--bare','-q',str(bare)],check=True)
        subprocess.run(['git','clone','-q',str(bare),str(repo)],check=True,stderr=subprocess.PIPE)
        git(repo,['config','user.name','Test']);git(repo,['config','user.email','test@example.invalid'])
        git(repo,['switch','-c',BRANCH]);
        for p in (LEDGER,INDEX):
            x=repo/p;x.parent.mkdir(parents=True,exist_ok=True);x.write_bytes(b'Existing original\n\n\n')
        git(repo,['add','.']);git(repo,['commit','-qm','base']);git(repo,['push','-q','origin','HEAD:'+REF]);base=out(repo,['rev-parse','HEAD']);
        # Uncommitted user working files remain untouched by commit-tree operations.
        dirty=repo/LEDGER;dirty.write_bytes(b'USER WORKTREE MUST NOT CHANGE\n')
        b='<!-- test-sync-marker -->\nNew research\n';ent={'marker':'<!-- test-sync-marker -->','text':b,'sha256':sha(b.encode())};blocks={LEDGER:[ent],INDEX:[ent]};p=ROOT+'reports/test/README.md';payload={p:b'proof\n'}
        with contextlib.redirect_stdout(io.StringIO()):
            assert sync(repo,'origin',payload,blocks,False)['status']=='DRY_RUN_NO_PUSH'
            assert fetch(repo,'origin')==base
            assert sync(repo,'origin',payload,blocks,True)['status']=='SYNC_VERIFIED'
            assert sync(repo,'origin',payload,blocks,True)['status']=='VERIFIED_ALREADY_SYNCED'
        h=fetch(repo,'origin');assert read_blob(repo,h,LEDGER)==b'Existing original\n\n\n'+b.encode();assert read_blob(repo,h,INDEX)==read_blob(repo,h,LEDGER);assert read_blob(repo,h,p)==payload[p]
        assert dirty.read_bytes()==b'USER WORKTREE MUST NOT CHANGE\n' and out(repo,['rev-parse','HEAD'])==base
        try:plan(repo,h,{p:b'different'},blocks);raise AssertionError('overwrite accepted')
        except SyncError:pass
        # Simulate a concurrent fast-forward before the first push.
        nextp=ROOT+'reports/test/second.md';p2={nextp:b'second proof\n'};race=build_commit(repo,h,{LEDGER:read_blob(repo,h,LEDGER)+b'Concurrent researcher entry\n'})
        git(repo,['push','-q','origin',race+':'+REF]);oldcommit=build_commit(repo,h,{nextp:b'second proof\n'})
        assert git(repo,['push','origin',oldcommit+':'+REF],check=False).returncode!=0
        with contextlib.redirect_stdout(io.StringIO()):assert sync(repo,'origin',p2,blocks,True)['status']=='SYNC_VERIFIED'
        newest=fetch(repo,'origin');assert b'Concurrent researcher entry' in read_blob(repo,newest,LEDGER);assert read_blob(repo,newest,nextp)==p2[nextp]
    print(json.dumps({'status':'SYNC_LOCAL_TESTS_ACCEPTED','dry_run_no_push':True,'append_preserves_bytes':True,'idempotence':True,'no_overwrite':True,'no_worktree_or_branch_mutation':True,'concurrent_nonfastforward_rejected':True,'concurrent_entry_preserved':True}))
if __name__=='__main__':main()
