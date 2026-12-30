# A=2 grouped literal row sign: exact finite G from ordinary/active residue arithmetic

30 December 2026. Pure exact arithmetic improvement to AOP-A2-GroupedLiteral-SingleRemainderList-SmallerG-ExactResiduals.md. Same balanced actual base schedule with a0=floor(e'/s), common true X opens, strongest G-cycle Hall, and true residual group matching. ROW sign only (the floor compiler uses h_used=h). No tensor scan, no global numeric B claim.

Under row sign D'=h sP, t>P ordinary donors, s=n+1. Ordinary balanced capacity D_j are freely assigned to donor indices in row sign, each <=E by prior effective dimension construction. Balanced base degrees b_j take floor/ceil with given total. We can assign larger D_j first to the donors having larger b_j. The following exact small residue tests certify all individual 0<=r_j=D_j-s b_j<=sG. Active residual automatically 0<=r_A<s<=sG for G>=1.

## 1. No active effective dimension (e'=0)

Then btot=P(h-G). Write btot=t b+u, 0<=u<t. The actual balanced degrees are b or b+1, exactly u higher. Total ordinary dimension D_o'=hsP=s[tb+u+PG]. Hence balanced D_j equal s b+R or s b+R+1, with R=floor[s(u+PG)/t], v=(s(u+PG)) mod t, exactly v larger. Align the larger capacities to higher degree first. The four exact residual values/counts are
   r=R+1-s, count=min(u,v);
   r=R-s,   count=max(0,u-v);
   r=R+1,   count=max(0,v-u);
   r=R,     count=t-u-max(0,v-u).
All counts nonnegative and sum t. For each positive count require corresponding residual in [0,sG]. Independently of h, u is among multiples of gcd(P,t) in [0,t-1]; testing all those finite residues suffices. (It may test some h not actually feasible, harmless.) The assignment of higher D_j to higher b_j preserves all prior effective capacities since donors' coordinate W_j freely chosen at row sign; no external moment parameter coupling.

## 2. Active effective dimension (e'>0)

In this case all ordinary D_j=E by exact row effective construction. Write E=s k+v, 0<=v<s. From hsP=tE+e' and r_A=e' mod s, r_A is the least nonnegative residue of -t v mod s; U=(t v+r_A)/s integer. Ordinary degree total btot=P(h-G)-a0 = (tE+r_A)/s-PG=t k+U-PG. Let q=floor((U-PG)/t) (possibly negative) and w=(U-PG)-t q in [0,t-1]. Then degrees k+q (count t-w>0), k+q+1 (count w). Residuals respectively
       v-s q, v-s(q+1).
Test first always and second if w>0, in [0,sG]. Test all v=0,..,s-1. No unknown width remains, all integer.

## 3. Exact uniform G and source use

A positive G passing both finite sets gives all genuine residual individual caps for EVERY actual row-sign width with that t,P,s. Choose the least such G by testing G from1 to the previous analytic sufficient G=max(ceil((t+1)/P),ceil(t/(t-P)),1); termination guaranteed by accepted previous bound, or retain that bound fail-closed. This is only residue arithmetic on t+s possible classes, no actual shape/rank enumeration. Retain exact E>=GsP+s tG, h-G>=tG, (t-P)E/(sP)-G>=tG, actual G-cycle boundary Hall and old row support rank proof. Since total residual D'-sP(h-G)=GsP and all individual <=Gs, actual G remaining row groups fill exactly by prior Hall. All conditional physical gates unchanged. No new numeric B_a promotion.