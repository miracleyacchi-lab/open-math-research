"""Observed preproof path-gate repair only. Retain all existing absolute paths in same order.
The sole absent path permitted is the pinned Mathlib's optional unbuilt Cli package lib/lean,
which contains no required registered standard module. Empty, relative, missing other, and
broken symlink paths fail. Actual native header/full facet SHA/124 root closure still independently required."""
import sys,pathlib,hashlib,json,gzip
P=pathlib.Path
search,optional,standard,standardSha,receipt=sys.argv[1:];optional,standard,receipt=map(P,(optional,standard,receipt))
with standard.open('rb')as f:assert hashlib.file_digest(f,'sha256').hexdigest()==standardSha
std=json.loads(gzip.decompress(standard.read_bytes()));assert len(std)==5432
assert not any(m=='Cli' or m.startswith('Cli.')for m in std), 'Cli has actual registered required standard provider'
assert optional.is_absolute() and optional.parts[-6:]==('packages','Cli','.lake','build','lib','lean')
assert (optional.parents[3]).is_dir(),('required underlying pinned Cli package source absent',str(optional.parents[3]))
kept=[];omitted=[]
for x in search.split(':'):
 if not x or not P(x).is_absolute():raise ValueError(('empty or nonabsolute search path',repr(x)))
 p=P(x)
 if p.is_dir():kept.append(x);continue
 if p.exists()or p.is_symlink() or p!=optional:
  raise ValueError(('MISSING_MANDATORY_OR_UNEXPECTED_NATIVE_SEARCH_DIR',str(p),'only optionally absent Cli dir allowed',str(optional)))
 omitted.append(x)
assert kept and len(omitted)<=1
# Never skip a required native or standard module; the original header closure resolver
# remains unchanged after this normalization. An actual needed Cli import will fail there.
r={'status':'Only known non-existent optional Lake Cli build search dir may be omitted; all original native full closure/facet CI gates still mandatory','exact_omitted':omitted,'all_unchanged_existing_paths':kept,'registered_fixed_standard_sha256':standardSha,'required_standard_Cli_module_count':0}
receipt.write_text(json.dumps(r,sort_keys=True,indent=2)+'\n')
for x in omitted:print('OBSERVED_NONEXISTENT_OPTIONAL_CLI_SEARCH_DIR_ONLY',x,file=sys.stderr)
print(':'.join(kept))
