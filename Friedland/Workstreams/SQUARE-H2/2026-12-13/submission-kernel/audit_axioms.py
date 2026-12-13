#!/usr/bin/env python3
"""Fail-closed explicit axiom audit for the small simplified proof modules."""
import re, sys
from pathlib import Path
allowed={"propext","Classical.choice","Quot.sound"}
text=Path(sys.argv[1]).read_text()
for name in sys.argv[2:]:
    m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",text,re.S)
    if m is None:
        if "'"+name+"' does not depend on any axioms" not in text:
            raise SystemExit("MISSING AXIOM RESULT "+name)
    else:
        actual={a.strip() for a in m.group(1).split(",") if a.strip()}
        if not actual<=allowed:
            raise SystemExit("FORBIDDEN AXIOM "+name+" "+str(actual-allowed))
    print("TARGET_AXIOM_ALLOWLIST_OK",name)
