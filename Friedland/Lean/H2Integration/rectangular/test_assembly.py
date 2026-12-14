"""Dependencies of the three narrowed proof drafts used to include orphaned commands."""
import json,unittest
from assemble_pieces import prune_orphans,HERE

class Scope(unittest.TestCase):
    def test_only_without_body(self):
        prefix='variable [NeZero A] in\n'
        end='end FourierMatching\n'
        self.assertEqual(prune_orphans(prefix+end),end)
        body=prefix+'theorem t : True := True.intro\n'+end
        self.assertEqual(prune_orphans(body),body)

    def test_referenced_open(self):
        line='open ConormalFiniteLift (slice_add slice_smul)\n'
        self.assertEqual(prune_orphans(line),'')
        used=line+'theorem h := slice_smul\n'
        self.assertEqual(prune_orphans(used),used)

    def test_only_missing_input(self):
        empty='variable (L:I→Matrix W (Input s) ℂ) (lam:I→ℂ)\nend\n'
        self.assertEqual(prune_orphans(empty),'end\n')
        used='abbrev Input := Fin\n'+empty
        self.assertEqual(prune_orphans(used),used)

    def test_index(self):
        route=json.loads((HERE/'route.json').read_bytes())
        for prefix in ('zero_',''):
            plan=json.loads((HERE/(prefix+'pieces.json')).read_bytes())
            lint=json.loads((HERE/(prefix+'slice_lint.json')).read_bytes())
            self.assertEqual(set(plan),set(lint['files']))
            for key,data in plan.items():
                self.assertEqual(route['files'][key]['sha256'],data['sha256'])
                self.assertEqual(lint['files'][key],{k:route['files'][key][k] for k in ['sha256','bytes','lint']})

if __name__=='__main__':unittest.main()
