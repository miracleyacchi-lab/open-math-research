# Regression and arithmetic audit (2026-12-15)

Exact finite-field tests (F_1009), from verify.py with seed 202612150849; these do not replace the characteristic-zero proof. Initial trivial zero-core check raised an empty-array index dtype error locally; shape corrected, entire suite rerun.

    matching 3 2 groups 4 all independent-cover OK
    matching 4 3 groups 6 all independent-cover OK
    matching 5 4 groups 8 all independent-cover OK
    matching 5 3 groups 8 all independent-cover OK
    matching 6 4 groups 10 all independent-cover OK
    matching 7 5 groups 12 all independent-cover OK
    matching 7 4 groups 12 all independent-cover OK
    matching 8 5 groups 14 all independent-cover OK
    matching 9 6 groups 16 all independent-cover OK
    matching 9 5 groups 16 all independent-cover OK
    matching 11 8 groups 20 all independent-cover OK
    block 1 1 3 3 E 4 eval 2 rank 0/0 (zero conormal)
    block 1 1 3 5 E 7 eval 5 rank 6 / 6 attempt 0
    block 1 2 4 4 E 6 eval 6 rank 12 / 12 attempt 0
    block 1 2 4 6 E 8 eval 12 rank 28 / 28 attempt 0
    block 1 3 5 5 E 8 eval 12 rank 40 / 40 attempt 0
    block 1 3 5 7 E 10 eval 20 rank 70 / 70 attempt 0
    block 2 1 5 5 E 8 eval 12 rank 20 / 20 attempt 0
    block 2 1 5 7 E 11 eval 19 rank 40 / 40 attempt 0
    block 2 2 6 6 E 10 eval 20 rank 60 / 60 attempt 0
    block 2 2 6 8 E 13 eval 29 rank 96 / 96 attempt 0
    block 2 3 7 7 E 12 eval 30 rank 126 / 126 attempt 0
    block 2 3 7 9 E 14 eval 42 rank 182 / 182 attempt 0
    block 3 1 7 7 E 12 eval 30 rank 84 / 84 attempt 0
    block 3 1 7 9 E 15 eval 41 rank 126 / 126 attempt 0
    block 3 2 8 8 E 14 eval 42 rank 168 / 168 attempt 0
    block 3 2 8 10 E 17 eval 55 rank 232 / 232 attempt 0
    block 3 3 9 9 E 16 eval 56 rank 288 / 288 attempt 0
    block 3 3 9 11 E 19 eval 71 rank 378 / 378 attempt 0
    split matching 4 1 b 22 all independent-cover OK
    block 4 1 9 9 E 22 eval 50 rank 216 / 216 attempt 0
    split matching 6 1 b 34 all independent-cover OK
    block 6 1 13 13 E 34 eval 122 rank 780 / 780 attempt 0
    split matching 8 2 b 46 all independent-cover OK
    split matching 12 3 b 71 all independent-cover OK
    split matching 16 4 b 96 all independent-cover OK
    summary: 11 whole-core matching cases; 5 split matching cases; 20 full conormal block checks (one trivial)

## Arithmetic comparison

Previous elementary dense-network bound versus new Segre bounds, plus width-one matrix blocks in both cases, trying all three axis choices. Only this pair of methods, not all past research. Output:

    total 4745 old 260 new 260 additional 0

Replay (Python):

    def plan(A,d,c,r,new):
        E=A*d-r; opts={}
        for k in range(min(A,d,r)+1):
            if r-k>=(A-k)*(d-k):
                opts[1]=(k,0,0);break
        for D in range(1,min(A,d)//2+1):
            for R in range(1,min(A,d)-2*D+1):
                h=D+R;K=2*D+R
                if h>c or K>r:continue
                s=A+d-2*K
                bcore=(2*K-2 if new else K)
                if new and D%2==0 and D>=4*R:bcore=max(bcore,6*D-4+(2 if R==1 else R))
                if E<=bcore+s*K//h:
                    if h not in opts or K<opts[h][0]:opts[h]=(K,D,R)
        inf=10**9;dp=[0]+[inf]*c;prev=[None]*(c+1)
        for w in range(1,c+1):
            for h,(k,D,R) in opts.items():
                if w>=h and dp[w-h]+k<dp[w]:dp[w]=dp[w-h]+k;prev[w]=(h,k,D,R)
        if dp[c]>r:return None
        out=[];w=c
        while w:
            h,k,D,R=prev[w];out.append((h,k,D,R));w-=h
        return (A,d,c,dp[c],out)
    def solve(a,b,c,r,new):
        for A,d,w in [(a,b,c),(a,c,b),(b,c,a)]:
            p=plan(A,d,w,r,new)
            if p:return p
        return None
    total=old=new=0; examples=[]
    for a in range(4,16):
        for b in range(a,16):
            for c in range(b+1,(a-1)*(b-1)):
                r=(a*b*c+a+b+c-3)//(a+b+c-2)
                p=solve(a,b,c,r,False);q=solve(a,b,c,r,True)
                total+=1;old+=bool(p);new+=bool(q)
                assert not p or q
                if q and not p and len(examples)<15:examples.append((a,b,c,r,q))
    print('total',total,'old',old,'new',new,'additional',new-old)
    for e in examples: print(e)

Proof commit: 26c7772192a16dd011db5b7f3d525ad4f7f314e3.
Verify commit: cea91795f6accf501f7b1a4fe4494cc4d5ef282c.
Verified code blob: 7b86e122e4770b382b9e991a5db5ae27bbb3e766 (matches executed local file).
No full H3 proof, no official submission.
