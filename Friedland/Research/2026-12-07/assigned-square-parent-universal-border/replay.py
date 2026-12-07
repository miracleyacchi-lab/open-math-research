"""Replay only the successful, fixed witnesses; do not infer anything from failed seeds."""
import json,hashlib
from verify3 import trial
from verify101 import border
H1=[('spans',(7,7,19),100),('spans',(7,8,22),100),('spans',(7,9,25),100),('spans',(7,10,28),100),('spans',(7,15,45),103),('spans',(7,28,90),100),('grid',(7,5,17,1),102),('border',(7,9,25),104),('border',(7,10,28),104),('border',(7,15,45),112)]
H2=[('spans',(3,4,6),113),('spans',(4,4,7),115),('spans',(4,5,9),107),('spans',(8,8,24),100),('spans',(8,9,27),100),('spans',(8,10,31),100),('spans',(8,15,50),100),('spans',(8,16,54),100)]
def record(kind,args,seed):
    r,n,w=trial(kind,args,seed);assert r==n
    print('GF3',kind,args,'seed',seed,'rank',r,'/',n,flush=True)
    return {'kind':kind,'args':args,'seed':seed,'rank':r,'target':n,'witness':w,'p':3}
def main():
    out=[record(*x) for x in H1]
    for m,r in ((28,90),(85,289)):
        rr,n,nc,w=border(7,m,r,350);assert rr==n
        print('GF101 border',(7,m,r),'seed',350,'rank',rr,'/',n,flush=True)
        out.append({'kind':'border','args':[7,m,r],'seed':350,'rank':rr,'target':n,'witness':w,'p':101})
    out.append(record('cross',(7,2),103))
    h2=[record(*x) for x in H2]
    for name,witnesses in [('H1',out),('H2',h2)]:
        raw=(json.dumps(witnesses,separators=(',',':'))+'\n').encode()
        print(name,'count',len(witnesses),'SHA256',hashlib.sha256(raw).hexdigest(),flush=True)
    import eight_tail
    print('ALL_ASSIGNED_SUBCASE_CERTIFICATES_REPLAYED',flush=True)
if __name__=='__main__':main()
