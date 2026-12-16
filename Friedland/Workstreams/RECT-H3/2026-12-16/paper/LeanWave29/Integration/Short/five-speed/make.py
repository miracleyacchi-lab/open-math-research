"""Optional deterministic C++ equivalent of inverse() for the base generator."""
from pathlib import Path
import sys,subprocess,numpy as np
PATH=Path(__file__).resolve().parent
sys.path.insert(0,str(PATH.parent/'five-tools'))
import orbit_five28 as g
def accelerated(M):
 r,v=M.shape
 out=subprocess.run([str(PATH/'inverse5'),str(r),str(v)],input=np.ascontiguousarray(M,dtype=np.uint8).tobytes(),stdout=subprocess.PIPE,check=True).stdout
 return np.frombuffer(out,dtype=np.uint8).reshape((v,r))
g.inverse=accelerated
if __name__=='__main__':
 g.render(*sys.argv[1:3],*map(int,sys.argv[3:]))
