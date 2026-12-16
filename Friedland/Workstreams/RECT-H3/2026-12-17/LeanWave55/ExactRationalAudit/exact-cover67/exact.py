"""Check all ordinary divisions in the hash-pinned interval code using Fraction."""
import ast
from fractions import Fraction as F
from collections import Counter
import hashlib
import sys
if not __debug__:
    raise SystemExit("Assertions must be enabled.")
def exact_div(n,d):
    assert type(n) in (int,F) and type(d) in (int,F)
    return F(n,d)
class Divisions(ast.NodeTransformer):
    def __init__(self):
        self.total=0
    def visit_BinOp(self,node):
        self.generic_visit(node)
        if not isinstance(node.op,ast.Div):
            return node
        self.total+=1
        return ast.copy_location(ast.Call(ast.Name("exact_div",ast.Load()),[node.left,node.right],[]),node)
def build(src):
    assert hashlib.sha256(src).hexdigest()=="fd8a6ef0d6e18dd92fbf3fbf1cf443dee4e7b0008155200a15e9b48856486a4b"
    t=ast.parse(src)
    assert not any(isinstance(b,ast.Constant) and type(b.value)==float for b in ast.walk(t))
    assert all(not isinstance(b,ast.AugAssign) or not isinstance(b.op,ast.Div) for b in ast.walk(t))
    assert not any(isinstance(b,ast.Name) and b.id=="exact_div" for b in ast.walk(t))
    edit=Divisions()
    t=ast.fix_missing_locations(edit.visit(t))
    assert not any(isinstance(b,ast.Div) for b in ast.walk(t))
    env={"__name__":"rational_paper","exact_div":exact_div}
    exec(compile(t,"fortyeight_rational.py","exec"),env)
    print("Rationalized division sites:",edit.total)
    return env
