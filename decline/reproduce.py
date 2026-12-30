"""Check the relative links and run documented local tests one at a time.

Invocation is explicit and never interpreted by a command shell. Only
scripts inside this directory and the project's Lean binary are accepted.
"""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
from urllib.parse import unquote

ROOT=Path(__file__).resolve().parent
LEAN=shutil.which('lean') or 'lean'


def commands():
    seen={}
    docs=links=lines=0
    for file in sorted(ROOT.rglob('*.md')):
        if 'tmp' in file.relative_to(ROOT).parts:
            continue
        docs+=1
        contents=file.read_text(encoding='utf-8')
        for url in re.findall(r'\[[^\]\n]*\]\(([^)\n]+)\)',contents):
            if url.startswith(('https://','http://','#')):
                continue
            target=(file.parent/unquote(url.split('#')[0])).resolve()
            if not target.is_relative_to(ROOT.parent) or not target.exists():
                raise ValueError((file,url))
            links+=1
        for row in contents.splitlines():
            line=row.strip()
            if line.startswith('python '):
                match=re.fullmatch(r'python -B (?:-u )?(?:\.\\)?([A-Za-z0-9_]+\.py)((?: --(?:depth|random|kv|seed) [0-9]+| --partial)*)',line)
                if not match:
                    raise ValueError((file,line))
                script,extra=match.groups()
                argv=(sys.executable,'-B','-u',script,*extra.split())
            elif line.startswith('lean '):
                match=re.fullmatch(r"lean -j1 (?:\.\\)?([A-Za-z0-9_]+\.lean)",line)
                if not match:
                    raise ValueError((file,line))
                script=match[1]
                argv=(LEAN,'-j1',script)
            else:
                continue
            path=(file.parent/script).resolve()
            if not path.is_file() or not path.is_relative_to(ROOT):
                raise ValueError((file,line))
            lines+=1
            seen[file.parent,argv]=line
    for folder,argv in seen:
        print('verified',folder.relative_to(ROOT),*argv[2:] if argv[0]==LEAN else argv[3:])
    print('documents',docs,'relative links',links,'test commands',lines,
          'distinct commands',len(seen),flush=True)
    return seen


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--links-only',action='store_true')
    p.add_argument('--filter',default='')
    args=p.parse_args()
    tasks=commands()
    if args.links_only:
        return
    failures=[]
    count=0
    for (cwd,argv),command in tasks.items():
        if args.filter and args.filter not in command:
            continue
        count+=1
        print('run',cwd.relative_to(ROOT),command,flush=True)
        result=subprocess.run(argv,cwd=cwd,capture_output=True,
                              encoding='utf-8',errors='replace')
        output=result.stdout+result.stderr
        suspect='sorryAx' in output or 'declaration uses' in output and 'sorry' in output
        if result.returncode or suspect:
            print(output[-2000:])
            failures.append(command)
        elif argv[0]==LEAN:
            print('ok',output.count('axioms'),'axiom reports',flush=True)
        else:
            print('ok',output.strip().splitlines()[-1][:150] if output.strip() else '',flush=True)
    print('executed',count,'failed',len(failures))
    if failures:
        raise RuntimeError(failures)
    print('PASS')


if __name__=='__main__':
    main()
