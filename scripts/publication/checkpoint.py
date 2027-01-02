"""Rebuild the content manifest from the index. Do not automatically add untracked files."""
from pathlib import Path
import subprocess, hashlib, sys
root=Path(__file__).resolve().parents[2]
def git(*args):
    return subprocess.check_output(['git',*args],cwd=root)
paths=sorted(x for x in git('ls-files','-z').decode().split('\0') if x and x!='SHA256SUMS')
def entry(path):
    p=root/path
    if p.is_symlink() or not p.resolve().is_relative_to(root):
        raise ValueError(path)
    return hashlib.sha256(p.read_bytes()).hexdigest()+'  '+path+'\n'
if git('diff','--name-only','--','.',':!SHA256SUMS'):
    sys.exit('Stage the intended tracked edits first. No manifest written.')
(root/'SHA256SUMS').write_bytes(''.join(map(entry,paths)).encode())
subprocess.run([sys.executable,'-B','scripts/check.py'],cwd=root,check=True)
