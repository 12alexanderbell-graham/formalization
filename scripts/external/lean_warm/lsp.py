#!/usr/bin/env python3
"""Warm Lean checker for closure writing (run 2026-12-09T0428Z, annex LIV; written by a closure worker of that run).

Why: a cold `lean` on a closure at OpenAI's pin spends about 3.5 minutes loading Mathlib before it checks one line;
three closure workers of run 2026-12-09T0428Z each re-checked dozens of times. This keeps one `lean --server` with the
imports loaded and re-elaborates the file on every change: 3-20 s per check instead of 4 minutes.
How: start it once per work dir, then use chk.sh. The work dir needs a file `leanpath` holding the LEAN_PATH (e.g.
`<scratch dir with challenge/readings oleans>:$(cd <pin> && lake env printenv LEAN_PATH)`); LEAN_BIN names the
toolchain's bin dir (default: the pin's v4.34.1). Advisory only: the binding check is a cold `lean` run and the replay.
  LEAN_BIN=... nohup python3 scripts/external/lean_warm/lsp.py <work dir> &      then   chk.sh <work dir> <file.lean>
Stop it with `pkill -f "lsp.py <work dir>"` and then its `lean --server` child (`$!` after `cd ... && nohup ... &` is not
the server's PID; a closure worker of run 2026-12-09T0428Z found that out).
"""
import json, subprocess, sys, os, time, threading
G = os.path.abspath(sys.argv[1])
SRC = os.path.join(G, "cur.lean"); OUT = os.path.join(G, "cur.out")
env = dict(os.environ)
env['LEAN_PATH'] = open(os.path.join(G,'leanpath')).read().strip()
env['PATH'] = os.environ.get('LEAN_BIN', os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.34.1/bin')) + ':' + env['PATH']
p = subprocess.Popen(['lean', '--server', '-DautoImplicit=false'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=env, cwd=G)
def send(obj):
    b = json.dumps(obj).encode()
    p.stdin.write(b'Content-Length: %d\r\n\r\n' % len(b) + b); p.stdin.flush()
def recv():
    h = {}
    while True:
        line = p.stdout.readline()
        if not line: sys.exit(1)
        line = line.decode().strip()
        if not line: break
        k, v = line.split(':', 1); h[k.strip()] = v.strip()
    return json.loads(p.stdout.read(int(h['Content-Length'])))
uri = 'file://' + SRC
send({'jsonrpc':'2.0','id':0,'method':'initialize','params':{'processId':None,'rootUri':'file://'+G,'capabilities':{}}})
state = {'diags': [], 'done': False, 'version': 0}
lock = threading.Lock()
def reader():
    while True:
        m = recv()
        meth = m.get('method')
        if meth == 'textDocument/publishDiagnostics' and m['params']['uri'] == uri:
            if m['params'].get('version', state['version']) == state['version']:
                state['diags'] = m['params']['diagnostics']
        elif meth == '$/lean/fileProgress' and m['params']['textDocument']['uri'] == uri:
            if m['params']['textDocument'].get('version') == state['version'] and not m['params']['processing']:
                state['done'] = True
threading.Thread(target=reader, daemon=True).start()
time.sleep(1)
send({'jsonrpc':'2.0','method':'initialized','params':{}})
last = None; t0 = 0
while True:
    try: mt = os.stat(SRC).st_mtime
    except FileNotFoundError: time.sleep(0.5); continue
    if mt != last:
        last = mt; text = open(SRC).read()
        state['version'] += 1; state['done'] = False; state['diags'] = []; t0 = time.time()
        if state['version'] == 1:
            send({'jsonrpc':'2.0','method':'textDocument/didOpen','params':{'textDocument':{'uri':uri,'languageId':'lean4','version':1,'text':text}}})
        else:
            send({'jsonrpc':'2.0','method':'textDocument/didChange','params':{'textDocument':{'uri':uri,'version':state['version']},'contentChanges':[{'text':text}]}})
        if os.path.exists(OUT): os.remove(OUT)
        written = False
    if not written and state['done']:
        time.sleep(0.5)
        with open(OUT+'.tmp','w') as f:
            f.write('elapsed %.1fs version %d\n' % (time.time()-t0, state['version']))
            for d in sorted(state['diags'], key=lambda d:d['range']['start']['line']):
                sev = {1:'error',2:'warning',3:'info',4:'hint'}.get(d.get('severity'),'?')
                f.write('%d:%d %s: %s\n' % (d['range']['start']['line']+1, d['range']['start']['character'], sev, d['message']))
        os.rename(OUT+'.tmp', OUT); written = True
    time.sleep(0.3)
