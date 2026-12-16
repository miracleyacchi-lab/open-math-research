"""Paired diagnostic replay, separate from the exact certificate.
Records operands via return snapshots and every explicit Python comparison
in box or its callees. It does not instrument internal library comparisons.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import ast,csv,hashlib,sys,subprocess,difflib
from exact import Divisions
if not __debug__:
    raise SystemExit("Assertions must be enabled.")
if len(sys.argv)!=2:raise SystemExit("usage: python3 audit.py /path/to/open-math-research")
folder=Path(__file__).resolve().parent
path='Friedland/Workstreams/RECT-H3/2026-12-16/fortyeight-and-hall-windows/fortyeight.py'
sha='58927f725f961e631b70391e5c009c50cb93fe14'
src=subprocess.check_output(['git','-C',sys.argv[1],'show',sha+':'+path])
assert hashlib.sha256(src).hexdigest()=='fd8a6ef0d6e18dd92fbf3fbf1cf443dee4e7b0008155200a15e9b48856486a4b'
fixed=src.replace(b"return (k/max(min(2,", b"return (F(k)/max(min(2,")
assert fixed!=src
diff="".join(difflib.unified_diff(src.decode().splitlines(True),fixed.decode().splitlines(True),
            fromfile="a/"+path,tofile="b/"+path))
assert (folder/'rational.diff').read_text()==diff
print("One-line patch SHA256 (resulting source):",hashlib.sha256(fixed).hexdigest())
class Observe(ast.NodeTransformer):
    def visit_Call(self,node):
        self.generic_visit(node)
        if isinstance(node.func,ast.Name) and node.func.id=="exact_div":
            node.args.insert(0,ast.Constant(node.lineno))
        return node
    def visit_Compare(self,node):
        self.generic_visit(node)
        return ast.copy_location(ast.Call(ast.Name('_record',ast.Load()),
            [ast.Constant(node.lineno),ast.Constant(node.col_offset),node],[]),node)
    def visit_Return(self,node):
        self.generic_visit(node)
        return ast.copy_location(ast.Return(ast.Call(ast.Name('_returned',ast.Load()),
            [ast.Call(ast.Name('locals',ast.Load()),[],[]),node.value or ast.Constant(None)],[])),node)
class Runner:
    def __init__(self,rational,source=src):
        t=ast.parse(source)
        edit=Divisions()
        t=edit.visit(t)
        assert edit.total==142
        t=ast.fix_missing_locations(Observe().visit(t))
        self.rational=rational
        self.comps=[]
        self.env=dict(__name__='audit',_record=self.record,_returned=self.returned,exact_div=self.divide)
        exec(compile(t,'fortyeight_observed.py','exec'),self.env)
    def record(self,line,col,b):
        self.comps.append((line,col,b))
        return b
    def returned(self,local,v):
        if 'QB' in local and 'xi' in local:
            self.last=local
        return v
    def divide(self,line,n,d):
        if self.rational:
            assert type(n) in (int,F) and type(d) in (int,F)
            return F(n,d)
        v=n/d
        if type(v)==float and type(n)!=float and type(d)!=float:
            self.starts.add(line)
        return v
    def run(self,key):
        self.last={}
        self.comps=[]
        self.starts=set()
        return self.env['box'](*key)
ordinary=Runner(False)
exact=Runner(True)
patched=Runner(False,fixed)
def verify(name,keys):
    counts=Counter()
    changes=Counter()
    lines=Counter()
    cs=0
    max_err={}
    for key in keys:
        left=ordinary.run(key);right=exact.run(key)
        fixed_tag=patched.run(key)
        assert fixed_tag==right and not patched.starts and [(ln,col-3 if ln==73 else col,v) for ln,col,v in patched.comps]==exact.comps
        if left!=right:changes['label']+=1
        if ordinary.comps!=exact.comps:changes['trace']+=1
        cs+=len(ordinary.comps)
        if ordinary.starts:
            counts['floating']+=1
            lines.update(ordinary.starts)
        d=ordinary.last
        for k in ('beta','M','H','cost','right','rho','T'):
            if type(d.get(k))==float:
                counts[k]+=1
                v=abs(F(d[k])-exact.last[k])
                if v:counts[k+'_different']+=1
                max_err[k]=max(max_err.get(k,0),v)
        if left in ('mixed','mixedL') and any(type(d[k])==float for k in ('cost','T','right','rho')):
            counts['mixed_final']+=1
        if left=='submersion' and any(type(d[k])==float for k in ('M','h','rho0','D1')):
            counts['submersion_final']+=1
    print(name,'cases',len(keys),'explicit comparison results',cs)
    print('float origins (source line: cases)',sorted(lines.items()))
    print('float and changed value counts',sorted(counts.items()))
    print('tag changes',changes['label'],'explicit comparison trace changes',changes['trace'])
    print('all recorded absolute errors < 10^-8:',all(v<F(1,10**8) for v in max_err.values()),flush=True)
    assert not changes
    print('one-line patch: all observed division results rational; same comparison traces and tags as exact',flush=True)
    assert not (set(lines)-{73})
with (folder/'boxes.tsv').open() as stream:
    cases=[tuple(con(r[k]) for con,k in zip((int,int,F,F,int,F,F),('a','A','x','z','s','lo','hi')))
           for r in csv.DictReader(stream,delimiter='\t')]
verify('direct',cases)
import compare
verify('expanded',compare.old_inputs)
verify('first compression',compare.new_inputs)
