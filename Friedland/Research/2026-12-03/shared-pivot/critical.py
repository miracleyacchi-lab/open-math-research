from verify import construct
for p in (1009,1013):
    # a,b,c = 3,4,4, expected r=6; and 8,14,34, expected r=71.
    construct(3,4,[1,1],2,1,p,20261203+p,'reuse')
    construct(8,14,[2,2],3,3,p,20261203+p,'two-axis')
print('ALL_CRITICAL_LOCAL_ACCEPTED')
