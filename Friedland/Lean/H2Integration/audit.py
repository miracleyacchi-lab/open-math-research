"""Audit every #print axioms request, including unqualified names after open."""
from pathlib import Path
import sys,re
source,log=[Path(x).read_text() for x in sys.argv[1:]]
names=re.findall(r'(?m)^#print axioms (\S+)',source)
records=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
if not names or len(names)!=len(records):
    raise SystemExit('Missing declaration-specific axiom output')
for name,(full,deps) in zip(names,records):
    if not (full==name or full.endswith('.'+name)):
        raise SystemExit('Different declaration '+full+' / '+name)
    extra={x.strip() for x in deps.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}
    if extra:
        raise SystemExit(f'Unexpected axioms for {full}: {extra}')
print('Audited',len(names),'declarations in',sys.argv[1])
