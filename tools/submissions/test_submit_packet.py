"""Local integrity, Git-tree preservation, and submission-resume guard tests. No network."""
import argparse
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import submit_packet as sp


def packet_at(root, sources=None, prerequisites=None):
    sources = sources or {'proofs/Example.H1.lean': b'import Mathlib\nexample : True := True.intro\n'}
    rows = []
    for path, data in sources.items():
        target = root / 'files' / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        rows.append({'file': path, 'bytes': len(data), 'sha256': sp.sha256(data), 'git_blob': sp.blob_id(data)})
    sums = ''.join(row['sha256'] + '  ' + row['file'] + '\n' for row in sorted(rows, key=lambda r: r['file'])).encode()
    (root / 'SHA256SUMS').write_bytes(sums)
    manifest = {'files': rows, 'submission_files': len(rows), 'total_source_bytes': sum(map(len, sources.values())),
                'packet_source_set_sha256': sp.sha256(sums)}
    (root / 'SUBMISSION_MANIFEST.json').write_text(json.dumps(manifest), encoding='utf-8')
    if prerequisites:
        (root / 'DEPENDENCIES.json').write_text(json.dumps({'base_reduction_dependencies': prerequisites}), encoding='utf-8')
    return manifest


class LocalCase(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.packet = self.root / 'packet'
        self.packet.mkdir()

    def tearDown(self):
        self.temporary.cleanup()

    def test_offline_default_creates_nothing(self):
        packet_at(self.packet)
        before = {p.relative_to(self.root).as_posix() for p in self.root.rglob('*')}
        p = subprocess.run([sys.executable, str(Path(sp.__file__)), '--packet', str(self.packet)],
                           capture_output=True, text=True, check=True)
        self.assertEqual(json.loads(p.stdout)['status'], 'offline_plan')
        self.assertEqual(before, {p.relative_to(self.root).as_posix() for p in self.root.rglob('*')})

    def test_changed_source_is_refused(self):
        packet_at(self.packet)
        (self.packet / 'files/proofs/Example.H1.lean').write_text('changed', encoding='utf-8')
        with self.assertRaises(sp.Stop):
            sp.validate_packet(self.packet)

    def test_canonical_listing_required(self):
        packet_at(self.packet)
        sums = self.packet / 'SHA256SUMS'
        sums.write_bytes(sums.read_bytes().rstrip(b'\n'))
        with self.assertRaisesRegex(sp.Stop, 'canonical listing'):
            sp.validate_packet(self.packet)

    def test_traversal_is_rejected_before_read(self):
        manifest = packet_at(self.packet)
        manifest['files'][0]['file'] = '../secret.lean'
        (self.packet / 'SUBMISSION_MANIFEST.json').write_text(json.dumps(manifest), encoding='utf-8')
        with self.assertRaisesRegex(sp.Stop, 'Unsafe source path'):
            sp.validate_packet(self.packet)

    def test_duplicate_json_keys_rejected(self):
        packet_at(self.packet)
        p = self.packet / 'SUBMISSION_MANIFEST.json'
        p.write_text(p.read_text().replace('{', '{"files": [], ', 1), encoding='utf-8')
        with self.assertRaisesRegex(sp.Stop, 'Duplicate JSON key'):
            sp.validate_packet(self.packet)

    def test_symlink_not_followed(self):
        packet_at(self.packet)
        file = self.packet / 'files/proofs/Example.H1.lean'
        external = self.root / 'outside.lean'
        external.write_bytes(file.read_bytes())
        file.unlink()
        try:
            file.symlink_to(external)
        except OSError:
            self.skipTest('This platform does not permit test symlinks')
        with self.assertRaisesRegex(sp.Stop, 'Symlink'):
            sp.validate_packet(self.packet)

    def test_unlisted_file_refused(self):
        packet_at(self.packet)
        (self.packet / 'files/proofs/forgotten.lean').write_text('extra', encoding='utf-8')
        with self.assertRaisesRegex(sp.Stop, 'different file sets'):
            sp.validate_packet(self.packet)

    def make_git(self, missing_unrelated_blob=False):
        work = self.root / 'work'
        work.mkdir()
        git = sp.Git(work, 'example/upstream', 'example')
        text = b'kept source\n'
        blob = git.run('hash-object', '-w', '--stdin', data=text).decode().strip()
        tree = git.run('mktree', data=('100644 blob ' + blob + '\tParent.R1.lean\n').encode()).decode().strip()
        readme = '1' * 40 if missing_unrelated_blob else blob
        root_tree = git.run('mktree', '--missing', data=(
            '100644 blob ' + readme + '\tREADME.md\n040000 tree ' + tree + '\treductions\n').encode()).decode().strip()
        base = git.run('commit-tree', root_tree, data=b'fixture\n').decode().strip()
        return git, base, blob, readme

    def test_git_commit_preserves_unrelated_content(self):
        git, base, blob, readme = self.make_git()
        packet_at(self.packet, prerequisites=[{'file': 'reductions/Parent.R1.lean', 'git_blob': blob}])
        packet = sp.validate_packet(self.packet)
        made = git.make_commit(base, packet)
        entries = git.entries(made['commit'])
        self.assertEqual(entries['README.md'], ['100644', 'blob', readme])
        self.assertEqual(git.entries(made['commit'] + ':reductions')['Parent.R1.lean'][2], blob)
        git.audit_commit(base, made['commit'], packet)

    def test_missing_unrelated_blob_does_not_trigger_fetch(self):
        git, base, blob, readme = self.make_git(missing_unrelated_blob=True)
        packet_at(self.packet)
        made = git.make_commit(base, sp.validate_packet(self.packet))
        self.assertEqual(git.entries(made['commit'])['README.md'][2], readme)

    def test_existing_upstream_source_is_never_overwritten(self):
        git, base, blob, _ = self.make_git()
        packet_at(self.packet, {'reductions/Parent.R1.lean': b'different content'})
        with self.assertRaisesRegex(sp.Stop, 'already exists'):
            git.make_commit(base, sp.validate_packet(self.packet))

    def test_prerequisite_fingerprint_change_stops(self):
        git, base, _, _ = self.make_git()
        packet_at(self.packet, prerequisites=[{'file': 'reductions/Parent.R1.lean', 'git_blob': '2' * 40}])
        with self.assertRaisesRegex(sp.Stop, 'prerequisite changed'):
            git.make_commit(base, sp.validate_packet(self.packet))

    def test_work_state_cannot_change_destination(self):
        packet_at(self.packet)
        work = self.root / 'work'
        work.mkdir()
        (work / 'state.json').write_text(json.dumps({'identity': {'fork': 'another/repository'}}), encoding='utf-8')
        args = argparse.Namespace(upstream='example/upstream', fork='example/fork', branch='submission/test',
                                  submit=False, work_dir=work, packet=self.packet, object_cache=None)
        with patch.object(sp.API, 'call', side_effect=AssertionError('Network is forbidden')):
            with self.assertRaisesRegex(sp.Stop, 'different packet or destination'):
                sp.submit(args, sp.validate_packet(self.packet))

    def test_concurrent_work_lock_is_refused_and_released_on_stop(self):
        packet_at(self.packet)
        work = self.root / 'work'
        work.mkdir()
        args = argparse.Namespace(upstream='example/upstream', fork='example/fork', branch='submission/test',
                                  submit=False, work_dir=work, packet=self.packet, object_cache=None)
        with self.assertRaisesRegex(sp.Stop, 'simulated rate limit'):
            with sp.exclusive_work_lock(work):
                with patch.object(sp.API, 'call', side_effect=AssertionError('Network is forbidden')):
                    with self.assertRaisesRegex(sp.Stop, 'Work directory is locked'):
                        sp.submit(args, sp.validate_packet(self.packet))
                self.assertTrue((work / '.lock').exists())
                self.assertFalse((work / 'state.json').exists())
                raise sp.Stop('simulated rate limit')
        self.assertFalse((work / '.lock').exists())
        with sp.exclusive_work_lock(work):
            self.assertTrue((work / '.lock').exists())


class FakeCommands:
    def __init__(self, stdout, code=1):
        self.stdout, self.code, self.calls = stdout, code, []

    def run(self, arguments, **kwargs):
        self.calls.append(arguments)
        return subprocess.CompletedProcess(arguments, self.code, stdout=self.stdout, stderr=b'')


class ProtocolCase(unittest.TestCase):
    def test_secondary_rate_limit_stops_without_retry(self):
        commands = FakeCommands(b'HTTP/2.0 403 Forbidden\r\nRetry-After: 60\r\n\r\n'
                                b'{"message":"You have exceeded a secondary rate limit"}')
        with tempfile.TemporaryDirectory() as folder:
            api = sp.API(Path(folder), commands)
            with self.assertRaisesRegex(sp.Stop, 'Retry-After=60'):
                api.call('repos/example/repository/pulls')
        self.assertEqual(len(commands.calls), 1)

    def test_ambiguous_post_error_is_not_retried(self):
        commands = FakeCommands(b'HTTP/2.0 502 Bad Gateway\n\n{"message":"Server Error"}')
        with tempfile.TemporaryDirectory() as folder:
            api = sp.API(Path(folder), commands)
            with self.assertRaisesRegex(sp.Stop, 'does not establish that nothing changed'):
                api.call('repos/example/repository/pulls', 'POST', {'title': 'reviewed'})
        self.assertEqual(len(commands.calls), 1)

    def test_missing_ref_is_distinct_from_other_api_errors(self):
        commands = FakeCommands(b'HTTP/2.0 404 Not Found\n\n{"message":"Not Found"}')
        with tempfile.TemporaryDirectory() as folder:
            self.assertIsNone(sp.API(Path(folder), commands).call('repos/example/repo/git/ref/heads/new', allow_missing=True))

    def test_pr_reuse_requires_exact_remote_files(self):
        packet = {'digest': 'a' * 64, 'sources': {'proofs/A.lean': b'proof'},
                  'blobs': {'proofs/A.lean': 'b' * 40}}
        pr = {'number': 123, 'state': 'open', 'draft': False, 'html_url': 'https://github.com/example/upstream/pull/123',
              'changed_files': 1, 'head': {'sha': 'c' * 40, 'ref': 'submission/test', 'repo': {'full_name': 'example/fork'}},
              'base': {'ref': 'main', 'repo': {'full_name': 'example/upstream'}}}
        rows = [{'filename': 'proofs/A.lean', 'sha': 'b' * 40, 'status': 'added'}]
        live_head = ['c' * 40]
        class FakeAPI:
            def call(self, path):
                if '/git/ref/' in path:
                    return {'object': {'sha': live_head[0]}}
                return copy.deepcopy(rows if '/files?' in path else pr)
        receipt = sp.verify_pr(FakeAPI(), 'example/upstream', 'example/fork', 'submission/test', packet, 123)
        self.assertEqual(receipt['verified_files'], 1)
        self.assertFalse(receipt['official_acceptance'])
        with self.assertRaisesRegex(sp.Stop, 'PR head changed'):
            sp.verify_pr(FakeAPI(), 'example/upstream', 'example/fork', 'submission/test', packet, 123, 'd' * 40)
        live_head[0] = 'e' * 40
        with self.assertRaisesRegex(sp.Stop, 'Fork head changed during'):
            sp.verify_pr(FakeAPI(), 'example/upstream', 'example/fork', 'submission/test', packet, 123)
        live_head[0] = 'c' * 40
        rows[0]['sha'] = 'd' * 40
        with self.assertRaisesRegex(sp.Stop, 'identities differ'):
            sp.verify_pr(FakeAPI(), 'example/upstream', 'example/fork', 'submission/test', packet, 123)

    def test_draft_or_closed_pr_does_not_report_formal_acceptance(self):
        packet = {'digest': 'a' * 64, 'sources': {'proofs/A.lean': b'proof'}, 'blobs': {'proofs/A.lean': 'b' * 40}}
        for state, draft, expected in [('open', True, 'existing_draft_pr_review_required'),
                                       ('closed', False, 'existing_closed_pr_review_required')]:
            class FakeAPI:
                def call(self, path):
                    if '/git/ref/' in path:
                        return {'object': {'sha': 'c' * 40}}
                    if '/files?' in path:
                        return [{'filename': 'proofs/A.lean', 'sha': 'b' * 40, 'status': 'added'}]
                    return {'number': 123, 'state': state, 'draft': draft, 'html_url': 'https://example.invalid',
                            'changed_files': 1, 'head': {'sha': 'c' * 40, 'ref': 'submission/test', 'repo': {'full_name': 'example/fork'}},
                            'base': {'ref': 'main', 'repo': {'full_name': 'example/upstream'}}}
            result = sp.verify_pr(FakeAPI(), 'example/upstream', 'example/fork', 'submission/test', packet, 123)
            self.assertEqual(result['status'], expected)
            self.assertFalse(result['official_acceptance'])


if __name__ == '__main__':
    unittest.main()
