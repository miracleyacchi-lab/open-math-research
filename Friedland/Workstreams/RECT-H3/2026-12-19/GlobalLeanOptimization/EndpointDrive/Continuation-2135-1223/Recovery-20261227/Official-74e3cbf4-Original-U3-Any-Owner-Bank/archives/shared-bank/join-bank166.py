from pathlib import Path
import hashlib
d=Path(__file__).resolve().parent; parts=[]
for s,n in (l.split('  ') for l in (d/'bank166.SHA256SUMS').read_text().splitlines()):
 v=(d/n).read_bytes();assert hashlib.sha256(v).hexdigest()==s,n;parts.append(v)
v=b''.join(parts);assert hashlib.sha256(v).hexdigest()=='ce512cf342d81753832445b09c0256fae9b62886e00e6baf95ce5055d58ddeec'
(d/'H3-U3-U5-Original-89-Shared-Physical-Bank-And-Eleven-Unconditional-GridSpans-Dec27.tar.xz').write_bytes(v)
