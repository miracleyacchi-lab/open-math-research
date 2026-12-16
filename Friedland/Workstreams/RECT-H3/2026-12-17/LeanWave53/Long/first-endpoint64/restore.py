"""Materialize only the manifest's Lean source files into a new directory."""
import csv,hashlib,pathlib,re,subprocess,sys
P=pathlib.Path
if len(sys.argv)!=3:sys.exit('usage: python3 restore.py /path/to/open-math-research build')
here=P(__file__).resolve().parent
base=(here/'BASE_COMMIT').read_text().strip()
if not re.fullmatch('[a-f0-9]{40}',base):sys.exit('bad base revision')
out=P(sys.argv[2])
out.mkdir()
count=0
with (here/'SOURCE_INDEX.tsv').open() as stream:
 for item in csv.DictReader(stream,delimiter='\t'):
  name=item['module']
  if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*',name):sys.exit('bad module: '+name)
  mode,path=item['source'].split(':',1)
  if mode=='HEAD' and path.startswith(('Friedland/Workstreams/RECT-H3/2026-12-16/paper/','Friedland/Workstreams/RECT-H3/2026-12-17/')) and path.endswith('.lean') and '..' not in path.split('/'):
   data=subprocess.check_output(['git','-C',sys.argv[1],'show',base+':'+path])
  elif mode=='LOCAL' and path=='Sources/'+name+'.lean':
   data=(here/path).read_bytes()
  else:sys.exit('invalid source path: '+path)
  if hashlib.sha256(data).hexdigest()!=item['sha256'] or hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()!=item['git_blob']:
   sys.exit('source hash mismatch: '+name)
  with (out/(name+'.lean')).open('xb') as file:file.write(data)
  count+=1
print('Reconstructed and checked',count,'Lean modules.')
