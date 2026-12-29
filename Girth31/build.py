"""Build the local DAG from source in a fresh directory. No project cache."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import os
import subprocess

files = {p.stem: p for p in Path('.').glob('*.lean') if p.stem not in {'Bad', 'KernelAudit'}}
deps = {name: {line.split()[1] for line in path.read_text().splitlines()
               if line.startswith('import ') and line.split()[1] in files}
        for name, path in files.items()}
if list(Path('.').glob('*.olean')):
    raise SystemExit('Expected a fresh directory without .olean files')

def build(name):
    args = ['lean']
    if name != 'Base':
        args += ['-DwarningAsError=true']
    args += ['-o', name + '.olean', name + '.lean']
    print('Compiling', name, flush=True)
    result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if name != 'Base' or result.returncode:
        print(result.stdout, end='', flush=True)
    result.check_returncode()

jobs = int(os.environ.get('GIRTH_JOBS', '2'))
todo, done, running = set(files), set(), {}
with ThreadPoolExecutor(jobs) as pool:
    while todo or running:
        ready = [n for n in todo if deps[n] <= done]
        for name in sorted(ready, key=lambda n: (n not in ('Base','Checks','Data','WindowData'), n))[:jobs-len(running)]:
            todo.remove(name)
            running[pool.submit(build, name)] = name
        if not running:
            raise SystemExit('Unresolved imports: ' + str(todo))
        for f in wait(running, return_when=FIRST_COMPLETED).done:
            f.result()
            done.add(running.pop(f))
print(f'PASS built {len(done)} local modules', flush=True)
