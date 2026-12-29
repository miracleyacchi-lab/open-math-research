"""Observed final R1 preproof producer duplicate only. All other paths failclosed."""
from pathlib import Path as P
import sys,os,json,collections,hashlib
def normalize(search,lean_bin,out):
 old=search.split(':')
 assert old and all(x and P(x).is_absolute() and P(x).is_dir() for x in old),'unexpected empty/relative/missing historical physical provider'
 bin=P(lean_bin);assert bin.is_absolute()and bin.is_dir()and (bin/'lean').is_file()and os.access(bin/'lean',os.X_OK)
 fixed=str(bin.parent/'lib'/'lean');assert P(fixed).is_absolute()and P(fixed).is_dir()
 counts=collections.Counter(old);dup={k:n for k,n in counts.items()if n>1}
 assert dup=={fixed:2},('unexpected historical provider duplicate; only known exact fixed runtime lib/lean twice permitted',dup,fixed)
 # Same lexical absolute and physical directory. Never canonicalize a distinct path
 # to make it equal. No new path, no deletion of any distinct path.
 ix=[i for i,v in enumerate(old)if v==fixed];assert len(ix)==2
 first,second=(P(old[i])for i in ix);assert str(first)==str(second)==fixed and first.samefile(second)
 a,b=first.stat(),second.stat();assert (a.st_dev,a.st_ino)==(b.st_dev,b.st_ino)
 kept=old[:ix[1]]+old[ix[1]+1:];assert len(kept)==len(set(kept)) and kept==list(dict.fromkeys(old))
 assert kept[ix[0]]==fixed and set(kept)==set(old)
 # The original fixed native/standard/facet/header/CI gates remain untouched.
 p=P(out);assert p.is_absolute()and not p.exists();p.write_text(json.dumps({'status':'observed sole exact lexical and physical duplicate fixed runtime provider, retained first and all other ordering; original CI gates unchanged','actual_fixed_runtime_duplicate_path':fixed,'actual_original_paths_in_order':old,'actual_kept_paths_in_order':kept,'actual_removed_only_second_position':ix[1],'actual_same_existing_physical_dir_stat':{'st_dev':a.st_dev,'st_ino':a.st_ino},'actual_all_unique_existing_provider_paths':True,'actual_no_distinct_path_omitted':True},sort_keys=True,indent=2)+'\n')
 print('ACTUAL_OBSERVED_EXACT_DUPLICATE_ONLY_FIXED_RUNTIME_PROVIDER_FIRST_PRIORITY_RETAINED',fixed,ix, file=sys.stderr,flush=True)
 return ':'.join(kept)
if __name__=='__main__':print(normalize(*sys.argv[1:]))
