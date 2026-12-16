"""Independent end-to-end serialization replay of untrusted candidate packets.
Use a fresh scratch directory, never the source tree, as a staging area."""
from pathlib import Path
import tempfile,subprocess,sys,os,hashlib,shutil
here=Path(__file__).resolve().parent
source=here.parent if here.name=='short-tools29' else here
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(*args):subprocess.run(args,check=True,stdout=subprocess.DEVNULL)
def one(seedtag,where,folder):
    base=source/'five-tools'/'seeds'
    script=Path('five-speed')/'compact_gen.py'
    stamp='smallchar-5-'+seedtag+'.log'
    inp=next(base.glob(seedtag+'-*.in'))
    expected=folder+'W29B'+str(where)+'.lean'
    with tempfile.TemporaryDirectory() as temp:
        os.chdir(temp)
        Path('five-tools').symlink_to(source/'five-tools',target_is_directory=True)
        shutil.copytree(source/'five-speed','five-speed')
        run('c++','-std=c++17','-O3','five-speed/inverse5.cpp','-o','five-speed/inverse5')
        run(sys.executable,script,inp,base/stamp,str(where),str(where+1))
        run(sys.executable,source/'five-speed'/'five_slim.py',seedtag)
        if folder.startswith('Zip'):
            run(sys.executable,here/'zip29.py',seedtag,str(where),str(where+1))
        else:
            sys.path.insert(0,str(here))
            from mixed29 import gen
            gen(where)
        result=Path(expected)
        if (source/expected).exists():assert digest(result)==digest(source/expected)
        print(digest(result),expected)
    os.chdir(here)
if __name__=='__main__':
    for args in [('12-69-70',0,'Zip12_69_70'),('12-69-70',1,'Zip12_69_70'),('10-92-97',0,'Mixed10_92_97')]:
        one(*args)
