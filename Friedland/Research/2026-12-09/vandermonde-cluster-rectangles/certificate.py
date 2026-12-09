from node2 import check
from itertools import product

def main():
 cases=[]
 for a,s,n0 in [(3,3,3),(3,4,4)]+[(4,s,s-1) for s in range(4,13)]+[(5,s,n0) for s,n0 in [(5,3),(6,4),(7,5),(8,5)]]+[(6,s,n0) for s,n0 in [(6,3),(7,3),(8,5),(9,5)]]+[(7,7,3),(7,8,4)]:
  for n in range(n0,2*n0):
   z=[check(a,s,n,p) for p in (1009,1013)]
   ok=any(isinstance(x[0],int) and x[0]==x[1] for x in z)
   print(a,s,n,'PASS' if ok else 'FAIL',z,flush=True)
   cases.append((a,s,n,ok))
 print('total',len(cases),'pass',sum(x[-1] for x in cases),flush=True)
 print('fails',[x[:3] for x in cases if not x[-1]],flush=True)
if __name__=='__main__':main()
