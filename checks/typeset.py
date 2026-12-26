"""Build the article in a fresh directory and copy the PDF next to the source."""
import os
import re
import shutil
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / 'paper'
TMP = ROOT / 'tmp'
TMP.mkdir(exist_ok=True)
work = Path(tempfile.mkdtemp(prefix='tex-', dir=TMP))
env = os.environ.copy()
for k in ('TEMP', 'TMP', 'TMPDIR', 'TEXMFVAR', 'TEXMFCONFIG', 'TEXMFCACHE'):
    env[k] = str(work)
env['SOURCE_DATE_EPOCH'] = '1798243200'
for name in ['main.tex', 'refs.bib', 'cycles.tex', 'joins.tex', 'finite.tex']:
    shutil.copyfile(PAPER / name, work / name)
def run(*args):
    out = subprocess.run(args, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = out.stdout.decode(errors='replace')
    if out.returncode:
        print(log[-2500:])
        out.check_returncode()
    return log

print('work:', work.relative_to(ROOT))
latex = ['pdflatex', '-no-shell-escape', '-interaction=nonstopmode', '-halt-on-error', 'main.tex']
print(run('pdflatex', '--version').splitlines()[0])
run(*latex)
print(run('bibtex', 'main').strip())
run(*latex)
run(*latex)
report = (work / 'main.log').read_text(encoding='utf8', errors='replace')
problems = re.findall(r'(?m)^.*(?:\bWarning:|\b[Uu]ndefined\b|[Oo]verfull|[Uu]nderfull|Missing character|multiply defined|Output written).*$',
                      report)
print('\n'.join(problems))
bbl = (work / 'main.bbl').read_text(encoding='utf8')
refs = re.findall(r'\\bibitem\{(.*?)\}', bbl)
print('References:', len(refs), ', '.join(refs))
if not refs or any(x for x in problems if 'Underfull' not in x and 'Output written' not in x):
    raise SystemExit('Inspect the TeX log before replacing the article.')
shutil.copyfile(work / 'main.pdf', PAPER / 'main.pdf')
