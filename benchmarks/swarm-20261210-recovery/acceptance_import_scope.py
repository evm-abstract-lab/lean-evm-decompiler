#!/usr/bin/env python3
"""Trace explicit Lean module-header imports from the base's fixed candidate target."""
import argparse
from collections import Counter, defaultdict, deque
import hashlib
import json
from pathlib import Path
import re
import subprocess


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def digest(data):
    return hashlib.sha256(data).hexdigest()


def imports(source):
    """Read the header up to the first body command, skipping nested Lean comments."""
    result = []
    depth = 0
    for number, line in enumerate(source.splitlines(), 1):
        clean = []
        i = 0
        while i < len(line):
            if line.startswith('/-', i):
                depth += 1
                i += 2
            elif depth and line.startswith('-/', i):
                depth -= 1
                i += 2
            elif depth:
                i += 1
            elif line.startswith('--', i):
                break
            else:
                clean.append(line[i])
                i += 1
        line = ''.join(clean).strip()
        if not line or line in ('module', 'prelude'):
            continue
        header = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)', line)
        if header:
            result.append((header[1], number))
        elif re.match(r'(?:(?:public|private|meta)\s+)*import\b', line):
            raise ValueError(f'unsupported import header at line {number}: {line}')
        else:
            break
    return result


def shortest(graph, start, goal):
    queue = deque([(start, [start])])
    seen = {start}
    while queue:
        node, path = queue.popleft()
        if node == goal:
            return path
        for child in graph.get(node, []):
            if child not in seen:
                seen.add(child)
                queue.append((child, path + [child]))
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('candidate', 'base', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    for name in ('candidate-revision', 'base-revision'):
        parser.add_argument('--' + name, required=True)
    args = parser.parse_args()
    repos = {'candidate': (args.candidate, args.candidate_revision),
             'approved_base': (args.base, args.base_revision)}
    manifest = json.loads(git(args.base, 'show', args.base_revision + ':lake-manifest.json'))
    for item in manifest['packages']:
        name = item['name']
        repos[name] = (args.candidate / '.lake' / 'packages' / name, item['rev'])

    owners = defaultdict(list)
    revisions = {}
    for label, (repo, rev) in repos.items():
        commit = git(repo, 'rev-parse', '--verify', rev + '^{commit}').decode().strip()
        if commit != rev:
            raise ValueError(f'{label} needs an exact commit')
        revisions[label] = {'commit': commit, 'tree': git(repo, 'rev-parse', rev + '^{tree}').decode().strip()}
        for row in git(repo, 'ls-tree', '-rz', rev).split(b'\0'):
            if not row:
                continue
            mode_type_id, path = row.split(b'\t', 1)
            if not path.endswith(b'.lean'):
                continue
            path = path.decode()
            module = path[:-5].replace('/', '.')
            owners[module].append((label, path, mode_type_id.split()[2].decode()))

    template_path = 'verification/Acceptance.lean'
    template = git(args.base, 'show', args.base_revision + ':' + template_path)
    roots = imports(template.decode())
    queue = deque(name for name, _ in roots)
    graph = {}
    locations = {}
    boundary = set()
    while queue:
        module = queue.popleft()
        if module in graph or module in boundary:
            continue
        if module not in owners:
            boundary.add(module)
            continue
        if len(owners[module]) != 1:
            raise ValueError(f'ambiguous tracked source for {module}: {owners[module]}')
        label, path, blob = owners[module][0]
        repo, _ = repos[label]
        children = imports(git(repo, 'cat-file', 'blob', blob).decode())
        graph[module] = [name for name, _ in children]
        locations[module] = {'repository': label, 'path': path, 'blob': blob}
        queue.extend(graph[module])

    targets = {}
    for module in ('Decompiler.Memory.RangeFlow', 'Decompiler.Memory.ByteFlow',
                   'Decompiler.Memory.BytePreservedRegionsFacts', 'Decompiler.Reading.Cooperative',
                   'Decompiler.Render'):
        if len(owners[module]) != 1:
            raise ValueError(f'ambiguous target source for {module}: {owners[module]}')
        label, path, blob = owners[module][0]
        paths = {start: trail for start, _ in roots if (trail := shortest(graph, start, module))}
        targets[module] = {'repository': label, 'path': path, 'blob': blob,
                           'reachable_in_scanned_git_sources': module in graph,
                           'shortest_paths_from_reaching_fixed_roots': paths}
    source_ids = '\n'.join(f'{m}\t{v["repository"]}\t{v["path"]}\t{v["blob"]}'
                           for m, v in sorted(locations.items())) + '\n'
    report = {
        'schema': 1, 'script_sha256': digest(Path(__file__).read_bytes()),
        'repository_revisions': revisions,
        'fixed_target': {'module': 'DecompilerBaseAcceptance', 'repository': 'approved_base',
                         'path': template_path, 'sha256': digest(template)},
        'fixed_direct_imports': [dict(module=name, template_line=line, **locations[name],
                                      direct_imports=graph[name]) for name, line in roots],
        'targets': targets,
        'walked_source_counts': dict(sorted(Counter(x['repository'] for x in locations.values()).items())),
        'walked_sources_total': len(graph), 'walked_source_identities_sha256': digest(source_ids.encode()),
        'boundary_modules': sorted(boundary),
        'scope': ('Static walk of explicit module-header import statements read from exact Git blobs of '
                  'the candidate, approved base, IR, EVM, and batteries. Paths omit the common first edge '
                  'from the fixed acceptance template to each listed root. Unresolved module names '
                  'are listed as boundaries. It does not traverse the pinned toolchain internals or '
                  'measure elaborator plugins, dynamically loaded modules, native execution, '
                  'theorem dependencies, or end-to-end rendered-text semantics.'),
    }
    args.output.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
