"""Generate only the three precise seven-row residual progressions."""
groups = {}
for delta, begin, end in ((8,78,130),(9,79,91),(10,78,80)):
    for b in range(begin,end+1,2):
        a,c=7,b+delta
        L=a+b-2
        E=a*b-(a*b*c+L+c-1)//(L+c)
        assert c>L and c<(a-1)*(b-1) and E>2*b
        groups.setdefault((a,b,E),[]).append(c)
assert sum(map(len,groups.values()))==36
for (a,b,E),cs in sorted(groups.items()):
    print(a,b,max(cs))

