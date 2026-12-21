from hashlib import sha256
from pathlib import Path
import re
import sys
src=Path(sys.argv[1]).read_bytes()
L=list(map(int,re.search(rb'def win0LWords.*?#\[([0-9,\s]+)\]',src,re.S)[1].split(b',')))
assert len(L)==24*24
unknown=[9]+list(range(12,24))
print('Source SHA256',sha256(src).hexdigest())
print('Pilot pair: normalized cells',135*169,'; separate square pivot + AN output cells',135*135+135*34)
print('Window0 dimensions: 24×30, L is 24×24, nnz(L)',sum(bool(x) for x in L))
print('Window0: normalized output cells',24*30,'; raw products',30*sum(bool(x) for x in L))
print('Window0: terms involving the 13 unresolved A rows',30*sum(bool(L[i*24+j]) for i in range(24) for j in unknown),'versus unresolved A cells',len(unknown)*30)
