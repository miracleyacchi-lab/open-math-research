# Independent audit: even-min D1 exact prior central consumer
Exact source /agent_notes/AOP-EvenMin-D1-ExactPriorCentralConsumer-20270102.md SHA256 147ac821e90f46a56a166b81738135ae7ed00dd21071a05ab02c852798b717c0 (verified local copy). PASS. Arithmetic and exact prior scope reuse only, no geometric replay.

Take M>=3,A=2M,B=n>=20M²,C=A+B-1,C0=A+B-2,r0=AB/2. h=floor((M-1)/2)>=1,j=h+1=ceil(A/4), A-4h=2 (M odd) or4 (M even), hence A>=4h+2. Literal critical ratio r0+AB/(4B+4A-6). Fraction <A/4<=j, >h by (A-4h)B>h(4A-6), since LHS>=40M² and RHS<=4M². True floor r0+h and ceil r0+j strictly. These are exactly ordinary shape (2M,n,n+2M-1), D=1 in current notation.

Verified exact immutable source hashes and theorem headers from CP0992, CP1001, CP1018:
- /tmp/aop-cp0992/PROOF.md SHAac427db58ca48e75aaad835a485d28fb288af5c9927c6936bb35d68aa1b6183f: B=4N, even A>=4h+2,h>=1; N>=2Lsel+hRres, raw lower inequality.
- /tmp/aop-cp1018/EVEN-B-LOWER-PROOF.md SHA257e6a7b28553cf88ab785bc6bb060d7a58d6217634fb334f7f46d84cdd18688: B=4N+2,A>=5,A>=4h+1 (even >=4h+2), capacity +2h, same raw.
- /tmp/aop-cp1018/ODD-B-PROOF.md SHAe7b9df93c9c77583bc7f1a9f827c1d9822256e09c114aa8c76bb69e60976f335: even A>=6, B=2m+3 odd, N=floor(m/2),l=m mod2. Lower capacity +(3+2l)h, A>=4h+2, raw; upper j=ceil(A/4),m>=j,N>=(M-1)+l ceil((A-2j)/2), strict true ceiling. Its A6 special h=1 included literally.
- /tmp/aop-cp1001/UPPER-BASE-PROOF.md SHA4ab75f5cc3d23b4d56b96772cd58953165bbeadd280008b5c283fd57658698d8: B=4N,m=B/2>=j,A>=3, same strict critical guard.
- /tmp/aop-cp1001/LONE-GROUP-PROOF.md SHAeb0385f075657e77e085c5cfab94aa763c981dc98267d06b0ca913801cd7d05b: B=4N+2,A>=5,m>=j,N>=A-2j, same strict true ceiling.
Thus every residue covered by EXACT prior accepted lower and upper. No other hypotheses missing from these theorem statements.

For any residue B we have N>=(B-6)/4>=5M²-1.5, while h<=M/2, Lsel=h(A+h-3)<=5M²/4, Rres=ceil((A-h)/(A-4h))<=M (M integer, denom>=2). Max lower requirement 2Lsel+hRres+5h<=3M²+2.5M <5M²-1.5 for every M>=3 (difference 2M²-2.5M-1.5 positive at3 and increasing). Upper m>= (B-3)/2>=j<=M; N>=2M exceeds A-2j and odd requirement (M-1)+l ceil((A-2j)/2)<=2M. Raw lower inequality holds by exact floor. Strict upper critical guard (A-4(j-1))B>(j-1)(4A-6) same already proved. Thus both genuine ordinary endpoints proven, all ranks by deletion/append. Exact scope M>=3,n>=20M²,D=1, no smaller n or odd-min inference. M2 not needed. No numerical computation or duplicate proof.
