from gap_search import search,Q
import json
CASES=[(3,1,'2'),(3,2,'2'),(3,2,'3/2'),(3,2,'5/4'),(3,3,'2'),(7,2,'2'),(7,3,'2'),(13,2,'2'),(19,2,'2'),(19,3,'2'),(19,4,'2'),(31,2,'2'),(31,3,'2'),(43,2,'2'),(43,3,'2')]

def main():
    rows=[search(B,K,Q(T),20000,10**7) for B,K,T in CASES]
    for r in rows:
        if r['status']=='CLOSED' and r['T']=='2':
            d=Q(r['delta']);a=1
            while 2*(Q(1,2**a)+Q(1,5**41)+Q(1,2**a*5**41))>=d:a+=1
            r['a_cap_e_ge_41']=a-1
    print(json.dumps({'cases':rows,'closed':sum(r['status']=='CLOSED' for r in rows),'open':sum(r['status']!='CLOSED' for r in rows)},indent=2))
if __name__=='__main__':main()
