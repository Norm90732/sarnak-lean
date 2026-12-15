#!/usr/bin/env python3
"""Rebuild Sarnak from the included sources. Only Mathlib's pinned dependencies are fetched."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
proof = root / 'proof'
chowla = root / 'upstream' / 'chowla'
grh = root / 'upstream' / 'grh' / 'grh-compact'
build = root / 'build'
logs = build / 'logs'
expected = ('propext', 'Classical.choice', 'Quot.sound')
results = ['LFunction_ne_zero_of_half_lt_re', 'SarnakClosure.ordinary',
           'SarnakClosure.even_correlations', 'SarnakClosure.mobius_even',
           'SarnakBlocks.concentration_of_even', 'SarnakBlocks.sarnak_of_even_correlations',
           'SarnakClosure.weighted_concentration', 'SarnakClosure.sarnak']
pin = '56a005855ea17e0b0958f73ec801ae140b0a1679'
env = os.environ.copy()
env.pop('LEAN_PATH', None)
env.pop('LEAN_SRC_PATH', None)
env.pop('LEAN_SYSROOT', None)
env.pop('ELAN_TOOLCHAIN', None)
env.setdefault('LEAN_NUM_THREADS', '4')
env['LEAN_ABORT_ON_PANIC'] = '1'

def capture(cmd, cwd=proof):
    return subprocess.check_output(list(map(str,cmd)), cwd=cwd, text=True, env=env).strip()

def note(msg):
    line = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()) + '  ' + msg
    print(line, flush=True)
    with (logs / 'run.log').open('a') as out:
        print(line, file=out)

def run(key, cmd, cwd, extra=None, outfile=None):
    outlog = logs / (key+'.log')
    command = list(map(str,cmd))
    note('Starting '+key)
    with outlog.open('wb') as record:
        if outfile:
            with outfile.open('wb') as data:
                result = subprocess.run(command, env=dict(env, **(extra or {})), cwd=cwd,
                                        stdout=data, stderr=record)
        else:
            result = subprocess.run(command, env=dict(env, **(extra or {})), cwd=cwd,
                                    stdout=record, stderr=subprocess.STDOUT)
    if result.returncode != 0:
        note(f'{key} exited with {result.returncode}')
        raise SystemExit(outlog.read_text(errors='replace')[-4000:])
    note('Passed '+key)
    return outlog

def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(2**20), b''):
            h.update(block)
    return h.hexdigest()

def check_sources():
    if (root/'SHA256SUMS').exists():
        for entry in (root/'SHA256SUMS').read_text().splitlines():
            sha,name = entry.split('  ',1)
            if digest(root/name)!=sha:
                raise SystemExit('File differs from the release: '+name)
        note('Release checksums passed')
    for directory in [proof,chowla,grh]:
        if (directory/'lean-toolchain').read_text().strip()!='leanprover/lean4:v4.35.0':
            raise SystemExit('Unexpected Lean toolchain')
    manifest = lambda p: json.loads((p/'lake-manifest.json').read_text())['packages']
    deps = manifest(chowla)
    if manifest(grh)!=deps or next(d['rev'] for d in deps if d['name']=='mathlib')!=pin:
        raise SystemExit('Unexpected Mathlib dependency set')
    target = (proof/'originals/S_wp_sarnak_conjecture.lean.txt').read_text().split('theorem main :\n')[1].split(' := by')[0]
    step = (proof/'originals/SubmittedReduction.lean.txt').read_text().split('def H2 : Prop :=\n')[1].split('\n\n')[0]
    types = (proof/'ExactTargets.lean').read_text()
    if ('def Sarnak : Prop :=\n'+target+'\n\n' not in types
        or 'def WeightedBlocks : Prop :=\n'+step+'\n\n' not in types
        or 'theorem sarnak :\n'+target+' :=\n' not in (proof/'Sarnak.lean').read_text()):
        raise SystemExit('Source and target do not match')
    note('Sarnak and H2 match the original propositions')
    version = capture(['lean','--version'])
    if '4.35.0' not in version:
        raise SystemExit(version)
    note(version)

def check_axioms(file, names):
    text = file.read_text()
    found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", text)
    if [n for n,_ in found]!=names or any(set(s.strip() for s in ax.split(','))!=set(expected) for _,ax in found):
        raise SystemExit('Unexpected axiom report: '+text)
    print(text.strip(),flush=True)
    note('Allowed axioms only for '+', '.join(names))

def prepare():
    pkgs = chowla/'.lake/packages'
    if not (pkgs/'mathlib/.lake/build/lib/lean/Mathlib.olean').is_file():
        run('mathlib-cache',['lake','exe','cache','get'],chowla)
    link = grh/'.lake/packages'
    link.parent.mkdir(parents=True,exist_ok=True)
    if not link.exists():
        link.symlink_to(os.path.relpath(pkgs,link.parent), target_is_directory=True)
    for project in [grh,chowla]:
        for dep in json.loads((project/'lake-manifest.json').read_text())['packages']:
            path = project/'.lake/packages'/dep['name']
            if capture(['git','rev-parse','HEAD'],path) != dep['rev']:
                raise SystemExit('Dependency revision mismatch for '+dep['name'])
    note('All Mathlib dependency revisions match')
    run('grh',['lake','build','+Main:olean'],grh)
    run('chowla',['lake','build','+Chowla:olean'],chowla)

def assemble():
    path = capture(['lake','env','printenv','LEAN_PATH'],chowla)
    out = build/'lean'
    out.mkdir(parents=True, exist_ok=True)
    paths = os.pathsep.join([str(out),str(grh/'.lake/build/lib/lean'),path])
    extra = {'LEAN_PATH': paths}
    args = ['lean','-j2','-DautoImplicit=false','-DwarningAsError=true']
    for name in ['ExactTargets','SarnakBlocks','FromAffine','FromHalfPlane','Sarnak']:
        run(name,args+['-o',out/(name+'.olean'),name+'.lean'],proof,extra)
    checks=run('audit',args+['Audit.lean'],proof,extra)
    check_axioms(checks,results)
    # Only this separate comparison imports the original statement, whose proof is a placeholder.
    test=build/'compare'
    mod=Path('OMAStatements/S_wp_sarnak_conjecture')
    (test/mod.parent).mkdir(parents=True,exist_ok=True)
    shutil.copy2(proof/'lean-toolchain',test/'lean-toolchain')
    shutil.copy2(proof/'originals/S_wp_sarnak_conjecture.lean.txt',test/mod.with_suffix('.lean'))
    shutil.copy2(proof/'originals/Compare.lean.txt',test/'Compare.lean')
    comp={'LEAN_PATH': str(test)+os.pathsep+paths}
    run('statement-only',['lean','-o',mod.with_suffix('.olean'),mod.with_suffix('.lean')],test,comp)
    report=run('original-type',args+['Compare.lean'],test,comp)
    check_axioms(report,['ExactSarnak'])
    return extra

def replay(extra):
    tools=Path(capture(['lean','--print-prefix']))/'bin'
    data=build/'Sarnak.ndjson'
    run('export',[tools/'leanexport','Sarnak','--','SarnakClosure.sarnak',
                  'SarnakClosure.weighted_concentration'],proof,extra,data)
    sha=digest(data)
    (build/'Sarnak.ndjson.sha256').write_text(sha+'  Sarnak.ndjson\n')
    note('Export size '+str(data.stat().st_size)+' bytes, SHA-256 '+sha)
    # Each kernel receives exactly the same proof terms. Run sequentially to limit RAM.
    run('con-ron',[tools/'con-ron','--verified','--jobs=4',data], proof)
    run('kernel',[tools/'leanchecker','--from-export',data], proof)
    if digest(data)!=sha:
        raise SystemExit('Proof export changed during replay')
    note('Full proof replay completed')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build-only',action='store_true',help='Omit the independent proof replay')
    args=parser.parse_args()
    logs.mkdir(parents=True, exist_ok=True)
    check_sources()
    prepare()
    extra=assemble()
    if not args.build_only:
        replay(extra)
    note('Finished')
if __name__=='__main__':
    main()
