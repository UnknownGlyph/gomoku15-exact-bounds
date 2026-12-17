#!/usr/bin/env python3
"""Independent structural checker for the gomoku15 lower-bound proof trees.

Written from scratch for this verification; shares no code with the repo.
Run with: python3 -I struct_check.py <dataset> <data_dir> <out_facts.jsonl>
dataset in: h8_slant | global_w23 | puyue_w31

Semantics of a position: (B, W, turn, rem). turn 1 = black to move, 2 = white to move.
rem = plies still allowed (black wins only by completing >=5 at one of its moves
within rem plies). A position "is FALSE" if white can stop black from winning within rem.
Monotonicity (adding black stones, same W/turn/rem, never hurts black) is used for
supersets: FALSE(superset) => FALSE(subset).
"""
import ast, json, os, sys, collections

N = 15
def sq(s):
    x = ord(s[0]) - 65; y = int(s[1:]) - 1
    assert 0 <= x < N and 0 <= y < N and len(s) <= 3, s
    return y * N + x
def name(q):
    return chr(65 + q % N) + str(q // N + 1)

LINES = []
for y in range(N):
    for x in range(N):
        for dx, dy in ((1, 0), (0, 1), (1, 1), (1, -1)):
            if 0 <= x + 4 * dx < N and 0 <= y + 4 * dy < N:
                LINES.append(tuple((y + k * dy) * N + x + k * dx for k in range(5)))
assert len(LINES) == 572
CELL_LINES = [[] for _ in range(N * N)]
for li, L in enumerate(LINES):
    for q in L:
        CELL_LINES[q].append(li)

def lst(v):
    if isinstance(v, str):
        v = ast.literal_eval(v)
    return v

def has_five(S):
    return any(all(q in S for q in L) for L in LINES)

def five_cells(own, opp):
    """empty cells where `own` would complete five (window with 4 own, 0 opp)."""
    out = set()
    for L in LINES:
        c = sum(1 for q in L if q in own)
        if c == 4 and not any(q in opp for q in L):
            for q in L:
                if q not in own:
                    out.add(q)
    return out

def white_double_threat_move(B, W):
    """exists empty x such that W+x has >=2 distinct five-completion cells (not blocked by B)."""
    occ = B | W
    cand = set()
    for L in LINES:
        if not any(q in B for q in L) and sum(1 for q in L if q in W) == 3:
            cand.update(q for q in L if q not in W)
    for x in cand:
        if x in occ:
            continue
        W2 = W | {x}
        if len(five_cells(W2, B) - occ - {x}) >= 2:
            return True
    return False

def black_move_loses_by_force(B, W, m):
    """Sound refutation of black move m: after m, black has no five and no four,
    and white either completes five next move or makes a double five-threat."""
    B2 = B | {m}
    if has_five(B2):
        return False
    occ = B2 | W
    if five_cells(W, B2) - occ:
        return True   # white completes five on its next move
    if five_cells(B2, W) - occ:
        return False
    return white_double_threat_move(B2, W)

def sym_map(sym, q):
    x, y = q % N, q // N
    if sym == 'MIRROR_X':
        return y * N + (14 - x)
    if sym == 'MIRROR_D':
        return x * N + y
    if sym == 'NONE':
        return q
    raise ValueError(sym)

def d4_images(q):
    x, y = q % N, q // N
    out = set()
    for a, b in ((x, y), (y, x)):
        for fa in (a, 14 - a):
            for fb in (b, 14 - b):
                out.add(fb * N + fa)
    return out

class Checker:
    def __init__(self):
        self.facts = {}
        self.kinds = collections.Counter()
        self.errors = []
        self.max_ply = 0

    def err(self, msg):
        self.errors.append(msg)
        if len(self.errors) < 30:
            print('ERROR', msg, flush=True)

    def fact(self, bset, wset, turn, rem, states, ctx):
        k = (tuple(sorted(bset)), tuple(sorted(wset)), turn, rem)
        if k not in self.facts:
            self.facts[k] = {'states': states, 'ctx': ctx}

    def board_ok(self, B, W, ctx):
        if B & W:
            self.err(f'{ctx}: overlap')
            return False
        if has_five(B):
            self.err(f'{ctx}: black already has five at an internal node')
            return False
        return True

    def node(self, n, B, W, turn, rem, ctx, target=None):
        t = n['type']
        self.kinds[t] += 1
        if target is not None:
            self.max_ply = max(self.max_ply, target - rem)
        if not self.board_ok(B, W, ctx):
            return
        if t == 'LEAF_FALSE':
            bs = set(map(sq, lst(n['bset']))); ws = set(map(sq, lst(n['wset'])))
            if not (B <= bs) or ws != W or int(n['turn']) != turn or int(n['horizon']) != rem or (bs & ws):
                self.err(f'{ctx}: LEAF mismatch')
                return
            if len(bs) + len(ws) + rem > 225:
                self.err(f'{ctx}: leaf overfull')
            self.fact(bs, ws, turn, rem, n.get('states'), ctx)
        elif t == 'W_BRANCH':
            if turn != 2 or rem <= 0:
                self.err(f'{ctx}: W_BRANCH turn/rem'); return
            w = sq(n['w_move'])
            if w in B or w in W:
                self.err(f'{ctx}: W_BRANCH occupied'); return
            self.node(n['child'], B, W | {w}, 1, rem - 1, ctx + '>w' + n['w_move'], target)
        elif t in ('F1', 'F2'):
            if turn != 1 or rem <= 0 or int(n['horizon']) != rem:
                self.err(f'{ctx}: {t} turn/rem'); return
            ch = {sq(k): v for k, v in n['children'].items()}
            occ = B | W
            for m in range(225):
                if m in occ or m in ch:
                    continue
                if not black_move_loses_by_force(B, W, m):
                    self.err(f'{ctx}: {t} omits black move {name(m)} that is not refuted by force')
            for m, v in ch.items():
                if m in occ:
                    self.err(f'{ctx}: {t} child occupied'); continue
                self.node(v, B | {m}, W, 2, rem - 1, ctx + '>b' + name(m), target)
        elif t == 'WD4':
            occ = B | W
            if turn != 1 or (five_cells(B, W) - occ) or len(five_cells(W, B) - occ) < 2:
                self.err(f'{ctx}: WD4 invalid')
        elif t == 'W5_WIN':
            if not has_five(W):
                self.err(f'{ctx}: W5_WIN without white five')
        elif t == 'HORIZON_ZERO':
            if rem != 0:
                self.err(f'{ctx}: HORIZON_ZERO rem {rem}')
        elif t == 'FULL_B_M9':
            if turn != 1 or rem <= 0 or int(n['horizon']) != rem:
                self.err(f'{ctx}: FULL_B_M9 turn/rem'); return
            occ = B | W
            cov = set()
            for s in n.get('supersets', []) or []:
                st = s['type']
                ex = set(map(sq, lst(s['extra_b'])))
                bs = set(map(sq, lst(s['bset']))); ws = set(map(sq, lst(s['wset'])))
                if ex & occ or not ex or not (B | ex) <= bs or bs & ws:
                    self.err(f'{ctx}: superset bset/extra mismatch'); continue
                if st == 'M9_SUPERSET_FALSE':
                    if ws != W or int(s['turn']) != 2 or int(s['horizon']) != rem - 1:
                        self.err(f'{ctx}: M9_SUPERSET_FALSE turn/w/h'); continue
                    self.fact(bs, ws, 2, rem - 1, s.get('states'), ctx + '>sup')
                elif st == 'M9_SUPERSET_W_FALSE':
                    wm = sq(s['w_move'])
                    if wm in occ or wm in ex or ws != W | {wm} or int(s['turn']) != 1 or int(s['horizon']) != rem - 2:
                        self.err(f'{ctx}: M9_SUPERSET_W_FALSE mismatch'); continue
                    self.fact(bs, ws, 1, rem - 2, s.get('states'), ctx + '>supw')
                else:
                    self.err(f'{ctx}: unknown superset {st}'); continue
                cov |= ex
            for k, v in (n.get('singles') or {}).items():
                m = sq(k)
                if m in occ:
                    self.err(f'{ctx}: single occupied'); continue
                cov.add(m)
                self.node(v, B | {m}, W, 2, rem - 1, ctx + '>b' + k, target)
            missing = [name(q) for q in range(225) if q not in occ and q not in cov]
            if missing:
                self.err(f'{ctx}: FULL_B_M9 uncovered {missing[:10]} ({len(missing)})')
        else:
            self.err(f'{ctx}: unknown node type {t}')

    def far(self, fs, B, W, rem_black, cov_key, ctx):
        """far superset at a black-to-move root (B,W,rem_black): black plays m in covered,
        white plays the single extra white stone, black to move with rem_black-2."""
        bs = set(map(sq, lst(fs['bset']))); ws = set(map(sq, lst(fs['wset'])))
        ok = True
        if fs['type'] != 'M9_FAR_SUPERSET_FALSE' or int(fs['turn']) != 1 or int(fs['horizon']) != rem_black - 2:
            self.err(f'{ctx}: far type/turn/h'); ok = False
        if not (B <= bs) or not (W <= ws) or len(ws) != len(W) + 1 or bs & ws:
            self.err(f'{ctx}: far sets (|w|={len(ws)} vs {len(W)}+1)'); ok = False
        if not ok:
            return set()
        self.fact(bs, ws, 1, rem_black - 2, fs.get('states'), ctx + '>far')
        return bs

def check_h8_slant(root, ck):
    m = json.load(open(os.path.join(root, [f for f in os.listdir(root) if f.endswith('master.json')][0])))
    T = int(m['target_ply'])
    assert m['b1'] == 'H8' and m['w2'] == 'G7' and m['sym'] == 'MIRROR_D'
    H8, G7 = sq('H8'), sq('G7')
    assert sym_map('MIRROR_D', H8) == H8 and sym_map('MIRROR_D', G7) == G7
    covered_b3 = set()
    for p in m['packs']:
        t = json.load(open(os.path.join(root, p['tree_file'])))
        ex = set(map(sq, lst(t['extra_b3'])))
        B = set(map(sq, lst(t['b_root']))); W = set(map(sq, lst(t['w_root'])))
        w4 = sq(t['w4'])
        if B != ex | {H8} or W != {G7, w4} or ex & {H8, G7} or w4 in B or int(t['target_ply']) != T:
            ck.err(f"{p['pack_name']}: root mismatch"); continue
        rem_b5 = T - 4
        occ = B | W
        cov = set()
        for fs in t['far_supersets']:
            bs = ck.far(fs, B, W, rem_b5, 'covered_b5', p['pack_name'])
            for s in lst(fs['covered_b5']):
                q = sq(s)
                if q in occ or q not in bs:
                    ck.err(f"{p['pack_name']}: far covers bad {s}")
                else:
                    cov.add(q)
        for k, v in t['orbit_proofs'].items():
            q = sq(k)
            if q in occ:
                ck.err(f"{p['pack_name']}: B5 occupied {k}"); continue
            cov.add(q)
            ck.node(v, B | {q}, W, 2, T - 5, f"{p['pack_name']}:{k}", T)
        miss = [name(q) for q in range(225) if q not in occ and q not in cov]
        if miss:
            ck.err(f"{p['pack_name']}: uncovered B5 {miss}")
        covered_b3 |= ex
    # every legal B3 must be covered up to MIRROR_D (which fixes H8 and G7)
    unc = [name(q) for q in range(225) if q not in (H8, G7) and q not in covered_b3 and sym_map('MIRROR_D', q) not in covered_b3]
    print('h8_slant target', T, 'packs', len(m['packs']), 'B3 cells covered (incl. mirror):', 223 - len(unc), 'uncovered', unc)
    if unc:
        ck.err('uncovered B3 ' + str(unc))

def check_v297_h8(path, ck, T=23):
    import gzip
    j = json.load(gzip.open(path)) if path.endswith('.gz') else json.load(open(path))
    assert int(j['target_ply']) == T
    H8, H7 = sq('H8'), sq('H7')
    B = {H8}; W = {H7}
    cov = set()
    for fs in j.get('far_supersets', []):
        bs = set(map(sq, lst(fs['bset']))); ws = set(map(sq, lst(fs['wset'])))
        # real: B3 = q (or mirror), W4 = extra white, black to move rem T-4
        if not (B <= bs and W <= ws and len(ws) == 2 and not bs & ws and int(fs['horizon']) == T - 4 and int(fs.get('turn', 1)) == 1):
            ck.err(f'v297 H8 far bad sets |w|={len(ws)} turn={fs.get("turn")} h={fs["horizon"]}'); continue
        ck.fact(bs, ws, 1, T - 4, fs.get('states'), 'v297h8>far')
        for s in lst(fs['covered_orbits']):
            q = sq(s)
            if q in bs or sym_map('MIRROR_X', q) in bs:
                cov.add(q); cov.add(sym_map('MIRROR_X', q))
            else:
                ck.err(f'v297 H8 far does not contain {s}')
    for k, v in j['orbit_proofs'].items():
        q = sq(k)
        cov.add(q); cov.add(sym_map('MIRROR_X', q))
        ck.node(v, B | {q}, W, 2, T - 3, 'v297h8:' + k, T)
    unc = [name(q) for q in range(225) if q not in (H8, H7) and q not in cov]
    print('v297 H8 W23 (W2=H7): uncovered B3', unc)
    if unc:
        ck.err('v297 H8 uncovered')

def check_global(root, h8path, ck):
    m = json.load(open(os.path.join(root, 'proof_global_w23_master.json')))
    T = int(m['target_ply']); assert T == 23
    covered_b1 = set()
    check_v297_h8(h8path, ck, 23)
    covered_b1 |= d4_images(sq('H8'))
    for p in m['packs']:
        t = json.load(open(os.path.join(root, p['tree_file'])))
        b0 = set(map(sq, lst(t['b0']))); w2 = sq(t['w2']); sym = t['sym']
        if b0 != set(map(sq, lst(p['b0']))) or w2 != sq(p['w2']) or w2 in b0 or int(t['target_ply']) != T:
            ck.err(f"{p['pack_name']}: header mismatch"); continue
        if sym_map(sym, w2) != w2 or {sym_map(sym, q) for q in b0} != b0:
            ck.err(f"{p['pack_name']}: position not symmetric under {sym}"); continue
        B, W = set(b0), {w2}
        occ = B | W
        cov = set()
        for fs in t['far_supersets']:
            bs = ck.far(fs, B, W, T - 2, 'covered_b3_orbits', p['pack_name'])
            for s in lst(fs['covered_b3_orbits']):
                q = sq(s)
                if q in occ:
                    ck.err(f"{p['pack_name']}: far covers occupied {s}"); continue
                if q in bs or sym_map(sym, q) in bs:
                    cov.add(q); cov.add(sym_map(sym, q))
                else:
                    ck.err(f"{p['pack_name']}: far misses {s}")
        for k, v in t['orbit_proofs'].items():
            q = sq(k)
            if q in occ:
                ck.err(f"{p['pack_name']}: B3 occupied {k}"); continue
            cov.add(q); cov.add(sym_map(sym, q))
            ck.node(v, B | {q}, W, 2, T - 3, f"{p['pack_name']}:{k}", T)
        miss = [name(q) for q in range(225) if q not in occ and q not in cov]
        if miss:
            ck.err(f"{p['pack_name']}: uncovered B3 {miss}")
        # any B1 in b0 is covered: real game B1=b, W2=w2, B3=x is a subset of a pack node
        # (if x is another b0 stone, the real position after B3 is a subset of any pack child)
        if not t['orbit_proofs'] and not t['far_supersets']:
            ck.err('empty pack')
        for b in b0:
            covered_b1 |= d4_images(b)
    unc = [name(q) for q in range(225) if q not in covered_b1]
    print('global W23: B1 cells covered', 225 - len(unc), 'uncovered', unc)
    if unc:
        ck.err('global uncovered B1')

def check_v297_tree_format(path, ck, T, expect_B, expect_W_base):
    import gzip
    j = json.load(gzip.open(path)) if path.endswith('.gz') else json.load(open(path))
    assert int(j['target_ply']) == T
    B = set(map(sq, lst(j['root_b']))); W = set(map(sq, lst(j['root_w'])))
    if B != expect_B or not expect_W_base <= W or len(W) != len(expect_W_base) + 1:
        ck.err('v297 tree root mismatch')
    rem = T - len(B) - len(W)
    ck.node(j['tree'], B, W, 1, rem, 'v297tree', T)
    return B

def check_puyue(root, i7path, ck):
    m = json.load(open(os.path.join(root, 'proof_puyue_all_b5_w31_master.json')))
    T = int(m['target_ply']); assert T == 31
    baseB = {sq('H8'), sq('I8')}; baseW = {sq('G7'), sq('J8')}
    covered_b5 = set()
    check_v297_tree_format(i7path, ck, 31, baseB | {sq('I7')}, baseW)
    covered_b5.add(sq('I7'))
    for p in m['packs']:
        t = json.load(open(os.path.join(root, p['tree_file'])))
        ex = set(map(sq, lst(t['extra_b5'])))
        B = set(map(sq, lst(t['b_root']))); W = set(map(sq, lst(t['w_root'])))
        w6 = sq(t['w6'])
        if B != baseB | ex or W != baseW | {w6} or ex & (baseB | baseW) or w6 in B or int(t['target_ply']) != T:
            ck.err(f"{p['pack_name']}: root mismatch"); continue
        mode = t.get('mode', 'STANDARD')
        if mode == 'FORCED_ROOT':
            ck.node(t['root_tree'], B, W, 1, T - 6, p['pack_name'] + ':root', T)
        else:
            occ = B | W
            cov = set()
            for fs in lst(t['far_supersets']):
                bs = ck.far(fs, B, W, T - 6, 'covered_b7', p['pack_name'])
                for s in lst(fs['covered_b7']):
                    q = sq(s)
                    if q in occ or q not in bs:
                        ck.err(f"{p['pack_name']}: far covers bad {s}")
                    else:
                        cov.add(q)
            op = t['orbit_proofs']
            if isinstance(op, str):
                op = ast.literal_eval(op)
            for k, v in op.items():
                q = sq(k)
                if q in occ:
                    ck.err(f"{p['pack_name']}: B7 occupied"); continue
                cov.add(q)
                ck.node(v, B | {q}, W, 2, T - 7, f"{p['pack_name']}:{k}", T)
            miss = [name(q) for q in range(225) if q not in occ and q not in cov]
            if miss:
                ck.err(f"{p['pack_name']}: uncovered B7 {miss}")
        covered_b5 |= ex
    unc = [name(q) for q in range(225) if q not in baseB | baseW and q not in covered_b5]
    print('puyue: B5 covered', 221 - len(unc), 'uncovered', unc)
    if unc:
        ck.err('puyue uncovered B5')

def main():
    ds, root, out = sys.argv[1], sys.argv[2], sys.argv[3]
    ck = Checker()
    if ds == 'h8_slant':
        check_h8_slant(root, ck)
    elif ds == 'global_w23':
        check_global(root, sys.argv[4], ck)
    elif ds == 'puyue_w31':
        check_puyue(root, sys.argv[4], ck)
    elif ds == 'v297_h8':
        check_v297_h8(root, ck, 23)
    with open(out, 'w') as f:
        for (b, w, turn, rem), v in ck.facts.items():
            f.write(json.dumps({'b': [name(q) for q in b], 'w': [name(q) for q in w], 'turn': turn, 'rem': rem,
                                'states': v['states'], 'ctx': v['ctx']}) + '\n')
    print('kinds', dict(ck.kinds), 'max_ply', ck.max_ply)
    print('unique facts', len(ck.facts), 'errors', len(ck.errors))
    print('RESULT', 'PASS' if not ck.errors else 'FAIL')

if __name__ == '__main__':
    main()
