"""Restart at the first recorded uncompleted b=13 prefix, replaying all its ancestors.
The candidate order is unchanged for s>1, and the rejected next prime support
at the target is checked directly by terminal.py. No resumption for other jobs.
"""
import sys, subprocess
from pathlib import Path
s=subprocess.check_output([sys.executable,str(Path(__file__).with_name("extra.py"))],text=True)
marker="vector<Record> prefix;"
s=s.replace(marker,marker+"""
bool reached=false;
const vector<Record> seek13={{5,5},{7,13},{11,11},{17,17},{19,37},{31,61},
                            {53,53},{71,71},{2861,2861},{55997,55997},{133176607,133176607}};
""")
s=s.replace("    ++trials[s];","""    if(!reached&&x!=seek13.at(prefix.size()).x)return;
    ++trials[s];""")
s=s.replace("    ++cnt[s];","""    if(!reached&&!prefix.empty()){
        auto expected=seek13.at(prefix.size()-1);
        if(prefix.back().x!=expected.x||prefix.back().y!=expected.y)return;
        if(prefix.size()==seek13.size()){
            reached=true;
            cout<<"reached b13 s2 exact prefix"<<endl;
        }
    }
    ++cnt[s];""")
s=s.replace("    init();","""    assert(sizeB==13&&minimumFirst==5&&maximumFirst==1000&&leastRestrict==3&&
           maxRestrict==1000&&!firstTail&&!secondTail);
    init();""")
s=s.replace('    cout<<"b "<<sizeB','    assert(reached);    cout<<"suffix b "<<sizeB')
print(s,end="")
