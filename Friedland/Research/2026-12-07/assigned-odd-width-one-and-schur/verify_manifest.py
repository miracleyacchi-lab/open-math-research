from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
M=json.loads((ROOT/'MANIFEST.json').read_text())
for row in M['files']:
 b=(ROOT/row['path']).read_bytes()
 assert len(b)==row['bytes'],row['path']
 assert hashlib.sha256(b).hexdigest()==row['sha256'],row['path']
 assert blob(b)==row['git_blob'],row['path']
S=json.loads((ROOT/'SOURCE_MANIFEST.json').read_text())
for row in S['sources']:
 assert blob((ROOT/row['path']).read_bytes())==row['git_blob'],row['path']
print('ALL_BUNDLE_FILES_AND_PINNED_SOURCES_MATCH',len(M['files']),len(S['sources']))
