"""Exhaust incidence patterns and replay a full-rank multihomogeneous certificate."""
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'support-cuts-20261204'))
from verify_order_mass import KNOWN, factor


def hitmask(edges, nodes):
    return sum(1 << j for j, edge in enumerate(edges) if edge & nodes)


def distinct_disjoint_hits(k, edges):
    hits = [hitmask(edges, mask) for mask in range(1 << k)]
    return all(hits[left] != hits[right] for left in range(1,1 << k)
               for right in range(1,left) if not left & right)


def every_component_nonbipartite(k, edges):
    neighbors=[set() for _ in range(k)]
    for e in edges:
        i,j=[v for v in range(k) if e & (1 << v)]
        neighbors[i].add(j)
        neighbors[j].add(i)
    colors={}
    for start in range(k):
        if start in colors:
            continue
        colors[start]=0
        queue=[start]
        conflict=False
        while queue:
            i=queue.pop()
            for j in neighbors[i]:
                if j not in colors:
                    colors[j]=1-colors[i]
                    queue.append(j)
                elif colors[j]==colors[i]:
                    conflict=True
        if not conflict:
            return False
    return True


def component_rank(rows, target_degree):
    # Every pair X_i,Z_i has this target degree. A monomial is uniquely
    # specified by its X_i exponents; the Z_i exponents are complementary.
    k=len(target_degree)
    target=list(product(*(range(t+1) for t in target_degree)))
    index={mon:i for i,mon in enumerate(target)}
    pivots={}
    for shape,xy in rows:
        for shift in product(*(range(t-d+1) for t,d in zip(target_degree,shape))):
            col=0
            for term in xy:
                m=tuple(s+u for s,u in zip(shift,term))
                col ^= 1 << index[m]
            while col:
                p=col.bit_length()-1
                if p not in pivots:
                    pivots[p]=col
                    break
                col ^= pivots[p]
    return len(pivots),len(target)


def packet_matrix(edges, t, k):
    zero=(0,)*k
    forms=[]
    for edge in edges:
        d=tuple(int(bool(edge & (1<<i))) for i in range(k))
        forms.append((d,[d,zero]))
    forms.append(((1,)*k,[zero]))  # Mod-2 special fiber of the last row
    return component_rank(forms,(t,)*k)


if __name__=='__main__':
    for number in KNOWN:
        assert prod(p**e+1 for p,e in factor(number).items()) == 2*number
    total=0
    for k in range(2,6):
        possible=[(1<<i)|(1<<j) for i,j in combinations(range(k),2)]
        for mask in range(1<<len(possible)):
            edges=[e for j,e in enumerate(possible) if mask & (1<<j)]
            if any(not any(e & (1<<i) for e in edges) for i in range(k)):
                continue
            assert distinct_disjoint_hits(k,edges)==every_component_nonbipartite(k,edges)
            total+=1
    print('five known full identities; exhaustive nonisolated graphs on 2..5 types:',total)
    triangle=[3,5,6]
    path=[3,6]
    for degree in range(1,5):
        positive=packet_matrix(triangle,degree,3)
        negative=packet_matrix(path,degree,3)
        print('degree',degree,'triangle rank/size',positive,'path rank/size',negative)
        assert negative[0]<negative[1]
    assert positive[0]==positive[1]
