"""Independent check of the case analysis (does not import embed.py; adjacency as bit masks).
usage: check_cases.py d FILE...   graph6 files with all graphs of minimum degree >= d-1, at least d vertices and at most L edges, where L = h(3) for
                                  d = 3 and L = h(d)+1 for d >= 4
       check_cases.py d --over FILE...   files with graphs with one more edge: must find violations (reject control)
For every graph H of the files with at most h(d) = C(d+3,2)-7 edges (sections 3 and 5):
 (A) H contains K_{d+2}-K_3                         => H has d+2 vertices
 (B) H contains K_{d+1} but not K_{d+2}-K_3         => H = K_{d+1}
 (C) neither, |H| = d+1 or d+2                       => the complement has a matching of size |H|-d
 (D) neither, |H| >= d+3, no vertex adjacent to all others, maximum degree D >= d: for every vertex v of degree D and every
     non-neighbour w, H-v-w has at most h(d-1) edges, and if it contains K_d or K_d+1 - K_3 then H is one of E1,...,E5
     and v, w play the roles stated in the proof.
For every graph H with more edges (sections 4 and 5; d >= 4):
 (0) H contains K_{d+2}                             : excluded in Theorem 1, only counted
 (A) H contains K_{d+2}-K_3 but not K_{d+2}         => H has d+2 vertices, or H is K_{d+2}-K_3 and one vertex of degree d-1
 (B) H contains K_{d+1} but not K_{d+2}-K_3         => H is K_{d+1} and two adjacent vertices with d-2 neighbours in it
 (C) neither, |H| <= d+3                            => the complement has a matching of size |H|-d, or H is K_{d-2} v P_5 or K_{d-3} v K_{3,3}
 (D) neither, |H| >= d+4, no vertex adjacent to all others, D >= d: for every v of degree D and every non-neighbour w, H-v-w has at most h(d-1) edges, and if it
     contains K_d or K_{d+1}-K_3 then either |H| = 2d, d <= 5 and the complement has a perfect matching, or d = 4, |H| = 9, and for every K_4 in H-v-w (or, if
     there is none, for every K_2 joined to three vertices) every vertex u of it (of the K_2) that is not adjacent to v, and there is one, gives a graph
     H-v-u with at most h(3) edges and without K_4 and K_5-K_3."""
import sys, itertools, time
from collections import Counter
def g6(line):
    b = [c-63 for c in line]; n = b[0]; bits = [(x >> (5-i)) & 1 for x in b[1:] for i in range(6)]; A = [0]*n; k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: A[i] |= 1 << j; A[j] |= 1 << i
            k += 1
    return n, A
def kcl(A, cand, k):
    """cliques of size k inside the mask cand, as masks"""
    if k == 0: yield 0; return
    c = cand
    while c:
        v = c.bit_length()-1; c &= ~(1 << v)
        for r in kcl(A, c & A[v], k-1): yield r | (1 << v)
def hasK(A, S, k): return next(kcl(A, S, k), None) is not None
def hasB(A, S, m):
    """K_m - K_3 inside the mask S"""
    for c in kcl(A, S, m-3):
        com = S & ~c
        for v in range(len(A)):
            if c >> v & 1: com &= A[v]
        if bin(com).count('1') >= 3: return True
    return False
def books(A, S, m):
    """the cliques K_{m-3} inside S with at least three common neighbours in S, with these neighbours"""
    for c in kcl(A, S, m-3):
        com = S & ~c
        for v in range(len(A)):
            if c >> v & 1: com &= A[v]
        if bin(com).count('1') >= 3: yield c, com
def match(A, free, k):
    if k == 0: return True
    if bin(free).count('1') < 2*k: return False
    v = free.bit_length()-1; free &= ~(1 << v); c = free & ~A[v]
    if match(A, free, k): return True
    return any(c >> u & 1 and match(A, free & ~(1 << u), k-1) for u in range(v))
def graph(n, E):
    A = [0]*n
    for a, b in E: A[a] |= 1 << b; A[b] |= 1 << a
    return A
K = lambda S: list(itertools.combinations(S, 2))
EXC = {'E1': (3, 6, K([0, 1, 2])+[(3, 5), (4, 5), (3, 0), (3, 1), (4, 2)], 3, 4),
       'E2': (4, 8, K([0, 1, 2, 3])+[(4, 6), (4, 7), (5, 6), (5, 7), (6, 7), (4, 0), (4, 1), (5, 2)], 4, 5),
       'E3': (3, 7, K([0, 1, 2])+[(3, 5), (3, 6), (4, 5), (4, 6), (3, 0)], 3, 4),
       'E4': (3, 6, [(0, 1), (0, 2), (0, 3), (4, 1), (4, 2), (4, 3), (5, 1), (5, 2)], 4, 5),
       'E5': (3, 7, [(0, 1), (0, 2), (0, 3), (4, 1), (4, 2), (4, 6), (5, 3), (5, 6)], 4, 5)}
def iso(n, A, v, w, B, bv, bw):
    """isomorphism from A to B with v -> bv, w -> bw (backtracking)"""
    da = [bin(x).count('1') for x in A]; db = [bin(x).count('1') for x in B]
    if sorted(da) != sorted(db): return False
    order = [v, w]+[u for u in range(n) if u not in (v, w)]
    def rec(i, f):
        if i == n: return True
        a = order[i]
        for b in ([bv], [bw])[i] if i < 2 else range(n):
            if b not in f.values() and da[a] == db[b] and all((A[a] >> x & 1) == (B[b] >> f[x] & 1) for x in f):
                f[a] = b
                if rec(i+1, f): return True
                del f[a]
        return False
    return rec(0, {})
def bits(m): return [i for i in range(m.bit_length()) if m >> i & 1]
def joined(n, A, a, J):
    """is the graph K_a v J?  J = (number of vertices, edges)"""
    top = [v for v in range(n) if A[v].bit_count() == n-1]
    if len(top) != a or n != a+J[0]: return False
    r = [v for v in range(n) if v not in top]; B = [sum(1 << i for i, u in enumerate(r) if A[v] >> u & 1) for v in r]; C = graph(*J)
    return any(all((B[i] >> j & 1) == (C[p[i]] >> p[j] & 1) for i in range(J[0]) for j in range(i)) for p in itertools.permutations(range(J[0])))
P5 = (5, [(0, 1), (1, 2), (2, 3), (3, 4)]); K33 = (6, [(i, j) for i in range(3) for j in range(3, 6)])
def equality(n, A, e, d):
    """returns (name of the case, is the claim true)"""
    deg = [x.bit_count() for x in A]; full = (1 << n)-1; D = max(deg)
    if hasK(A, full, d+2): return 'eq 0', True
    if hasB(A, full, d+2):
        if n == d+2: return 'eq A, d+2 vertices', True
        ok = n == d+3 and any(deg[u] == d-1 and all((A[a] >> b & 1) == 0 for c, com in books(A, full & ~(1 << u), d+2) for a in bits(com) for b in bits(com)) and
                              e-deg[u] == (d+2)*(d+1)//2-3 and hasB(A, full & ~(1 << u), d+2) for u in range(n))
        return 'eq A, one more vertex', ok
    if hasK(A, full, d+1):
        return 'eq B', n == d+3 and all(len(bits(full & ~K)) == 2 and A[a] >> b & 1 and (A[a] & K).bit_count() == d-2 == (A[b] & K).bit_count()
                                        for K in kcl(A, full, d+1) for a, b in [bits(full & ~K)])
    if n <= d+3:
        if n <= d or match(A, full, n-d): return 'eq C, matching', True
        if joined(n, A, d-2, P5): return 'eq C, K v P5', True
        return 'eq C, K v K33', joined(n, A, d-3, K33)
    if D == n-1: return 'eq cone', e-D <= h(d-1)
    if D < d: return 'eq low degree', True
    name = 'eq D'; ok = True
    for v in range(n):
        for w in range(n):
            if deg[v] != D or w == v or A[v] >> w & 1: continue
            cnt['eq D pairs'] += 1; S = full & ~(1 << v) & ~(1 << w); ok &= e-deg[v]-deg[w] <= h(d-1); k = list(kcl(A, S, d)); b = [c for c, com in books(A, S, d+1)]
            if not k and not b: continue
            if n == 2*d and d <= 5: name = f'eq D, 2d vertices'; ok &= match(A, full, d); continue
            if (d, n) != (4, 9): return 'eq D, not covered', False
            name = 'eq D, 9 vertices, K_4' if k else 'eq D, 9 vertices, K_5-K_3'
            for c in k or b:
                us = [u for u in bits(c) if not A[v] >> u & 1]; ok &= bool(us)
                for u in us:
                    T = full & ~(1 << v) & ~(1 << u); ok &= e-deg[v]-deg[u] <= h(3) and not hasK(A, T, 4) and not hasB(A, T, 5)
    return name, ok
d = int(sys.argv[1]); over = '--over' in sys.argv; files = [f for f in sys.argv[2:] if f != '--over']; h = lambda d: (d+3)*(d+2)//2-7
L = h(d)+(d > 3); cnt = Counter(); bad = Counter(); t0 = time.time()
for f in files:
    for line in open(f, 'rb'):
        line = line.strip()
        if not line: continue
        n, A = g6(line); deg = [bin(x).count('1') for x in A]; e = sum(deg)//2; full = (1 << n)-1
        if min(deg) < d-1 or e > L+over or n < d: bad['input'] += 1; continue
        cnt['graphs'] += 1
        if e > h(d) and d > 3:
            name, ok = equality(n, A, e, d); cnt[name] += 1
            if not ok: bad[name] += 1
            continue
        if hasB(A, full, d+2):
            if n == d+2: cnt['A'] += 1
            else: bad['A'] += 1
        elif hasK(A, full, d+1):
            if n == d+1: cnt['B'] += 1
            else: bad['B'] += 1
        elif n <= d+2:
            if n <= d or match(A, full, n-d): cnt['C'] += 1
            else: bad['C'] += 1
        elif max(deg) == n-1: cnt['cone'] += 1
        elif max(deg) < d: cnt['low degree'] += 1
        else:
            D = max(deg); cnt['D graphs'] += 1
            for v in range(n):
                if deg[v] != D: continue
                for w in range(n):
                    if w == v or A[v] >> w & 1: continue
                    cnt['D pairs'] += 1; S = full & ~(1 << v) & ~(1 << w)
                    if e-deg[v]-deg[w] > h(d-1): bad['D edges'] += 1
                    if hasK(A, S, d) or hasB(A, S, d+1):
                        name = next((k for k, (dd, nn, E, a, b) in EXC.items() if (dd, nn) == (d, n) and iso(n, A, v, w, graph(nn, E), a, b)), None)
                        if name is None: bad['D not in the list'] += 1
                        else:
                            cnt['pair in '+name] += 1
                            if name in ('E1', 'E2', 'E4') and not match(A, full, n-d): bad['matching '+name] += 1
print(f'd={d}', 'edges <=', L+over, dict(cnt), 'violations:', dict(bad), '%.0f s' % (time.time()-t0))
if over: sys.exit(0 if bad and not bad['input'] else 1)
need = {3: ('E1', 'E3', 'E4', 'E5'), 4: ('E2',)}.get(d, ())
sys.exit(1 if bad or not cnt['graphs'] or any(not cnt['pair in '+x] for x in need) or (d > 3 and (cnt['eq C, K v P5'], cnt['eq C, K v K33']) != (1, 1)) else 0)
