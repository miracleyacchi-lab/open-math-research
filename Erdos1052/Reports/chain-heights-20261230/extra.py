"""Avoid full factorization when at most one new terminal base is available."""
from pathlib import Path
import subprocess, sys
s=subprocess.check_output([sys.executable, str(Path(__file__).with_name("prefix.py"))],text=True)
a='    vector<U> add=factors(m);'
assert s.count(a)==1
s=s.replace(a,'''    vector<U> add;
    if(st.todo.size()+1>=size_t(s)){
        U r=m;
        for(U t:st.todo)while(r%t==0)r/=t;
        if(r>1){
            if(st.todo.size()==size_t(s))return;
            U q=base(r);
            if(!q)return;
            add.push_back(q);
        }
    }else if(m>SV*SV){
        // Rare branch if the even row shrinks the possible support first.
        // Fall back to exact trial division, caching only completed results.
        static map<U,vector<U>> cache;
        auto it=cache.find(m);
        if(it!=cache.end())add=it->second;
        else{
            U r=m;
            for(U p=3;p*p<=r;p+=2)if(r%p==0){
                add.push_back(p);
                do{r/=p;}while(r%p==0);
            }
            if(r>1)add.push_back(r);
            cache[m]=add;
        }
    }else add=factors(m);''')
print(s,end="")
