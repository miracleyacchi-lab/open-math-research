"""Odd wide B2. Exact arithmetic and star routing checks, not a formal proof."""
from collections import Counter

def T(d):
    return d*(d-1)//2

def cd(x, y):
    return (x+y-1)//y

def formats(bound):
    for b in range(12,bound+1):
        for a in range(12,b+1):
            L = a+b-2
            for t in range(4,a//3+1):
                for delta in range(1,min(2*T(t),L-2*t),2):
                    E = t*(L-t+1)+delta
                    R = a*b-E
                    lo = max(b+1, (R-1)*L//(E+1)+1, R//t+1)
                    hi = min((a-1)*(b-1)-1, R*L//E)
                    for c in range(lo,hi+1):
                        assert cd(a*b*c,L+c)==R
                        yield a,b,c,t,delta

def audit(a,b,c,t,delta,full):
    L = a+b-2
    R = cd(a*b*c,L+c)
    E = a*b-R
    m = delta//2
    H = T(t)-m
    w = t*c-R
    N = cd(w,t-1)
    v = c-N
    s = t-w+(N-1)*(t-1)
    D = lambda j: E-j*(L-j+1)
    assert 1<=s<t and v>=max(10,3*N)
    vp = v-int(N==1)
    if N==1:
        assert delta>t-1 and T(s)<=m
    if delta<=t-1:
        mode = 'large_bridge'
    elif H!=2:
        mode = 'prefix'
        p = next(i for i in range(1,t) if T(i+1)>=H)
        g = T(p+1)-H
        U = set(range(1,p+1))
        if g==1:
            U.remove(2); U.remove(p); U.add(p+1)
        elif g:
            U.remove(g)
        assert 1 in U and sum(U)==H and max(U)<t
        if N>=2 and H>1 and 2 not in U:
            assert v>=5*N
        if U=={1,4}:
            assert v>=7*N
    else:
        mode = 'quartets' if t==4 else 'mixed'
        assert v>=4*N+6
    if not full:
        return mode
    sizes = [t]*v+[1]*(N-1)+[s]
    rem = list(map(D,sizes))
    ordinary = [set() for _ in sizes]
    routed = {}
    slots = []
    def send(g,w,k):
        assert g!=k and 1<=w<sizes[g] and (g,w) not in routed
        routed[g,w]=(k,)
        if k!=c:
            rem[k]-=2*w
            ordinary[k].add(g)
    def place(i,g,w):
        send(g,w,(i+2)%v)
    def pair_list(ids,d):
        for j in range(1,len(ids),2):
            slots.append((d,(ids[j-1],ids[j])))
        return ids[-1:] if len(ids)%2 else []
    small_odd = [i for i in range(v,c) if rem[i]%2]
    if N>=2:
        for z in range(1,s):
            send(c-1,z,v)
    if mode=='large_bridge':
        leftover = pair_list(list(range(v)),delta)
        if leftover:
            if small_odd:
                slots.append((delta,(leftover[0],small_odd.pop())))
            else:
                slots.append(((delta+1)//2,tuple(leftover)))
        pair_list(small_odd,1)
    else:
        start = 0
        if N==1:
            for z in range(1,s):
                place(v-1,c-1,z)
            need = m-T(s)
            for z in range(t-1,0,-1):
                if need>=z:
                    place(v-1,v-1,z)
                    need-=z
            assert not need
        if mode=='prefix':
            for i in range(vp):
                for z in range(1,t):
                    if z not in U:
                        place(i,i,z)
        elif mode=='mixed':
            for i in range(0,vp-1,2):
                for z in range(3,t):
                    place(i+int(z==3),i,z)
                for z in range(2,t):
                    place(i+int(z!=4),i+1,z)
            if vp%2:
                for z in range(1,t):
                    if z!=2:
                        place(vp-1,vp-1,z)
        else:
            start = 2*(vp//4)
            for i in range(start):
                place(i,i,3)
            for i in range(vp//2):
                place(start+i,2*i,2); place(start+i,2*i+1,2)
            for i in range(start+vp//2,vp):
                place(i,i,1); place(i,i,3)
            pair_list([(i+2)%v for i in range(start)],3)
        leftover = pair_list([(i+2)%v for i in range(start,v)]+small_odd,1)
        if leftover and leftover[0]<v:
            slots.append((1,tuple(leftover)))
    available = {}
    bridged = set()
    for w,ids in slots:
        if w not in available:
            available[w]=[g for g in range(v) if (g,w) not in routed]
            assert len(available[w])>=3
        pool = available[w]
        pos = next(i for i in range(len(pool)-1,-1,-1) if pool[i] not in ids)
        g = pool.pop(pos)
        if len(ids)==1:
            send(g,w,ids[0])
            continue
        assert not bridged.intersection(ids)
        bridged.update(ids)
        routed[g,w]=ids
        for k in ids:
            rem[k]-=w
    assert all(z in (0,-1) for z in rem[:v])
    assert all(z>=0 for z in rem[v:])
    assert all(rem[k]%2==0 for k in bridged)
    assert sum(z%2 for z in rem)<=1
    free = [(g,w) for w in range(t-1,0,-1) for g in range(v) if (g,w) not in routed]
    cap = [cd(z,2) for z in rem]
    cap.append(sum(w for _,w in free)-sum(cap))
    assert cap[c]>=0
    if N==1:
        cap[c-1]+=cap[c]; cap[c]=0
    else:
        freq = Counter(w for _,w in free)
        partial=0
        for z in sorted(freq):
            assert partial>=N*(z-1)
            partial+=z*freq[z]
    k = v
    prev = 0
    for g,z in free:
        if z!=prev:
            k=v
            prev=z
        while cap[k]<z:
            k+=1
        send(g,z,k)
        cap[k]-=z
    assert not any(cap) and len(routed)==R-c and max(rem)<=0
    assert all(rem[k]==0 or (N==1 and k==v and rem[k]<0) for k in bridged)
    overlap = any(g in ordinary[x] or g in ordinary[y] or x in ordinary[y] or y in ordinary[x]
                  for (g,w),ids in routed.items() if len(ids)==2 for x,y in [ids])
    for sz in set(sizes):
        A,B = a-sz,b-sz
        assert A>=2*t and R-sz-1>=A+B-1
        for r in range(2,2*t+1):
            loss = (2*t-r)**2//4
            extra = 2*loss+int(r<2*t)
            assert D(sz)*loss <= ((A-r)*(B-r)-extra)*t*(t-1)
    return dict(mode=mode,overlap=overlap,a=a,b=b,c=c,R=R,t=t,delta=delta,sizes=sizes,schedule=[(g,sizes[g]-1-w,list(ids)) for (g,w),ids in routed.items() if c not in ids])


import json
if __name__=="__main__":
    found={}
    for args in formats(21):
        plan=audit(*args,True)
        if plan["overlap"] and plan["mode"] not in found and plan["mode"] in ("prefix","large_bridge","quartets"):
            found[plan["mode"]]=plan
    assert found.keys()=={"prefix","large_bridge","quartets"},found.keys()
    print(json.dumps(list(found.values())))
