"""The proof of Theorems 1 and 2, carried out as an algorithm.

embed_space(G, d):  d >= 4; coordinates in R^d with all edges of length 1, for a graph with at most h(d)+1 = C(d+3,2) - 6 edges that does not contain K_{d+2}
                    and does not consist of K_{d-3} v K_{3,3} and isolated vertices.
embed_sphere(G, d): unit vectors in R^d, adjacent vertices orthogonal, for the graphs of Theorem 2 (at most h(d) edges, or h(d)+1 if d >= 4).
A graph is a dict vertex -> set of neighbours. Every step follows PROOF.md. Stuck is raised if the proof does not cover the graph, Degenerate if a random
choice was unlucky. check(G, pos, d, sphere) verifies a result directly from the edge list."""
import math
import numpy as np
class Stuck(Exception): pass
class Degenerate(Exception): pass
rng = np.random.default_rng(1007)
ALLPAIRS = False                                            # True: carry out the step for every admissible pair (v, w), not only the first
STAT = {}
def tick(s): STAT[s] = STAT.get(s, 0)+1
def h(d): return (d+3)*(d+2)//2 - 7
def ne(G): return sum(len(s) for s in G.values())//2
def sub(G, S): S = set(S); return {v: G[v] & S for v in S}
def unit(x): return x/np.linalg.norm(x)
def null(vecs, d):
    """orthonormal basis (rows) of the orthogonal complement of the given vectors"""
    if not len(vecs): return np.eye(d)
    u, s, vt = np.linalg.svd(np.array(vecs), full_matrices=True)
    return vt[int((s > 1e-9).sum()):]
def rand_orth(vecs, d):
    B = null(vecs, d)
    if len(B) < 2: raise Stuck('no circle left')
    return unit(rng.normal(size=len(B)) @ B)
def common(pts):
    """the points at distance 1 from all given points: centre, radius, orthonormal basis of the directions (rows)"""
    X = np.array(pts); d = X.shape[1]; M = X[1:]-X[0]
    o = X[0] + (np.linalg.lstsq(2*M, (M*M).sum(1), rcond=None)[0] if len(X) > 1 else 0)
    r2 = 1-float(((o-X[0])**2).sum()); Z = null(M, d) if len(X) > 1 else np.eye(d)
    if r2 <= 1e-9 or len(Z) < 2: raise Stuck('no infinite set of common neighbours')
    return o, math.sqrt(r2), Z
def rand_common(pts): o, r, Z = common(pts); return o + r*unit(rng.normal(size=len(Z))) @ Z
def cliques(G, k):
    V = sorted(G); out = []
    def rec(c, cand):
        if len(c) == k: out.append(tuple(c)); return
        for i, v in enumerate(cand):
            if len(c)+len(cand)-i < k: return
            rec(c+[v], [u for u in cand[i+1:] if u in G[v]])
    rec([], V); return out
def book(G, m):
    """a copy of K_m - K_3, that is K_{m-3} joined to three further vertices (which may be adjacent); returns (clique, three) or None"""
    for c in cliques(G, m-3):
        com = set(G)-set(c)
        for v in c: com &= G[v]
        if len(com) >= 3: return c, sorted(com)[:3]
    return None
def comp_matching(G, k):
    """k disjoint non-adjacent pairs, or None"""
    def rec(pairs, free, need):
        if need == 0: return pairs
        for i, v in enumerate(free):
            for u in free[i+1:]:
                if u not in G[v]:
                    r = rec(pairs+[(v, u)], [w for w in free[i+1:] if w != u], need-1)
                    if r is not None: return r
        return None
    return rec([], sorted(G), k)
def cross(G, d):
    """Lemma B"""
    P = comp_matching(G, max(0, len(G)-d))
    if P is None: return None
    pos = {}; E = np.eye(d); i = 0
    for a, b in P: pos[a] = E[i]; pos[b] = -E[i]; i += 1
    for v in sorted(G):
        if v not in pos: pos[v] = E[i]; i += 1
    return pos
def lowdeg(G, d):
    """Lemma C (Frankl, Kupavskii, Swanepoel): maximum degree <= d-1, d >= 2"""
    if d == 2:
        pos = {}
        for v in G:
            if v in pos: continue
            t = rng.uniform(0, 2*math.pi); pos[v] = np.array([math.cos(t), math.sin(t)])
            for u in G[v]: pos[u] = np.array([-math.sin(t), math.cos(t)])
        return pos
    if d == 3:
        pos = {}
        for s in sorted(G, key=lambda v: len(G[v])):
            if s in pos: continue
            path = [s]; pos[s] = unit(rng.normal(size=3)); v = s; seen = {s}
            while True:
                nx = [u for u in G[v] if u not in seen]
                if not nx: break
                v = nx[0]; seen.add(v); path.append(v)
            cyc = len(path) > 2 and path[0] in G[path[-1]]
            for i in range(1, len(path)):
                if cyc and i == len(path)-1 and i != 3: pos[path[i]] = unit(np.cross(pos[path[i-1]], pos[path[0]]))
                elif cyc and len(path) == 4 and i == 2: pos[path[2]] = -pos[path[0]]
                else: pos[path[i]] = rand_orth([pos[path[i-1]]], 3)
        return pos
    k1, k2 = (d-2)//2, (d-1)//2
    A = set(G); B = set()                                   # Lovasz: each move lowers e(A)+e(B)-k1|A|-k2|B|
    while True:
        m = next((v for v in A if len(G[v] & A) > k1), None)
        if m is not None: A.discard(m); B.add(m); continue
        m = next((v for v in B if len(G[v] & B) > k2), None)
        if m is None: break
        B.discard(m); A.add(m)
    P = lowdeg(sub(G, A), k1+1); Q = lowdeg(sub(G, B), k2+1); pos = {}
    for v in P: pos[v] = np.concatenate([P[v], np.zeros(k2+1)])
    for v in Q: pos[v] = np.concatenate([np.zeros(k1+1), Q[v]])
    return pos
def circle(G):
    """components are paths with at most three edges, or 4-cycles -> unit circle"""
    pos = {}
    for v in sorted(G, key=lambda v: len(G[v])):
        if v in pos: continue
        t = rng.uniform(0, 2*math.pi); x = np.array([math.cos(t), math.sin(t)]); y = np.array([-x[1], x[0]]); seq = [x, y, -x, -y]; i = 0; u = v
        while u is not None:
            if i > 3: raise Stuck('path too long')
            pos[u] = seq[i]; i += 1; nx = sorted(w for w in G[u] if w not in pos); u = nx[0] if nx else None
    return pos
def core_of(G, d):
    """the core and the deletion order"""
    H = {v: set(s) for v, s in G.items()}; order = []
    while True:
        v = next((v for v in H if len(H[v]) <= d-2), None)
        if v is None: return H, order
        for u in H[v]: H[u].discard(v)
        del H[v]; order.append(v)
def excluded_equality(G, d):
    """'P' or 'Q' if G consists of K_{d-2} v P_5 or K_{d-3} v K_{3,3} and isolated vertices"""
    H = {v: s for v, s in G.items() if s}; n = len(H)
    if n != d+3 or ne(H) != h(d)+1: return None
    J = sub(H, [v for v in H if len(H[v]) < n-1]); deg = sorted(len(s) for s in J.values())
    if len(J) == 5 and deg == [1, 1, 2, 2, 2] and not cliques(J, 3): return 'P'
    if len(J) == 6 and deg == [3]*6 and not cliques(J, 3): return 'Q'
    return None
def poles(H, d, v, w):
    R = sub(H, set(H)-{v, w})
    if w in H[v] or ne(R) > h(d-1): raise Stuck('poles')
    q = {u: np.append(x, 0.0) for u, x in embed_sphere(R, d-1).items()}; q[v] = np.eye(d)[d-1]; q[w] = -q[v]; return q
def embed_sphere(G, d):
    eq = ne(G) == h(d)+1
    if ne(G) > h(d)+1 or (eq and d < 4): raise Stuck('too many edges')
    if cliques(G, d+1) or (book(G, d+2) if d > 2 else any(len(s) > 2 for s in G.values())): raise Stuck('excluded subgraph')
    if eq and excluded_equality(G, d): raise Stuck('excluded graph '+excluded_equality(G, d))
    if d == 2: tick('S d=2'); return circle(G)
    H, order = core_of(G, d); pos = sphere_core(H, d) if H else {}
    for v in reversed(order): pos[v] = rand_orth([pos[u] for u in G[v] if u in pos], d)
    return pos
def sphere_core(H, d):
    n = len(H); eq = ne(H) == h(d)+1
    if n <= d+2:
        p = cross(H, d)
        if p is None: raise Stuck('small case')
        tick('S small'); return p
    if eq and n == d+3:
        p = cross(H, d)
        if p is not None: tick('S equality, d+3 vertices, matching'); return p
        raise Stuck('equality, d+3 vertices')
    D = max(len(s) for s in H.values()); full = [v for v in H if len(H[v]) == n-1]
    if full:
        v = full[0]; R = sub(H, set(H)-{v})
        if ne(R) > h(d-1): raise Stuck('cone')
        q = {u: np.append(x, 0.0) for u, x in embed_sphere(R, d-1).items()}; q[v] = np.eye(d)[d-1]; tick('S cone'); return q
    if D <= d-1: tick('S low degree'); return lowdeg(H, d)
    pairs = [(v, w) for v in H if len(H[v]) == D for w in H if w != v and w not in H[v]]
    for v, w in pairs if ALLPAIRS else pairs[:1]:
        q = (equality_step if eq else pair_step)(H, d, v, w); why = check(H, q, d, True)
        if why: raise Degenerate(why)
    return q
def pair_step(H, d, v, w):
    """section 3 (iii)"""
    n = len(H); R = sub(H, set(H)-{v, w}); E = np.eye(d); K = cliques(R, d); b = book(R, d+1)
    if not K and b is None: tick('S poles'); return poles(H, d, v, w)
    if (d, n) in ((3, 6), (4, 8)):                          # E1, E4 and E2
        q = cross(H, d)
        if q is None: raise Stuck('exception without matching')
        tick('S exception %d,%d' % (d, n)); return q
    if (d, n) != (3, 7): raise Stuck('no case applies')
    t = rng.uniform(0.2, 1.3); circ = lambda a: np.array([math.cos(a), math.sin(a), 0.0])
    if K:                                                   # E3
        k1 = next(k for k in K[0] if k in H[v]); k2, k3 = [k for k in K[0] if k != k1]; x, y = [u for u in H if u not in K[0] and u not in (v, w)]
        tick('S exception E3'); return {v: E[2], k2: -E[2], k1: E[0], k3: E[1], x: circ(t), y: -circ(t), w: circ(t+math.pi/2)}
    c = b[0][0]; T = b[1]; x = next(u for u in H if u not in (v, w, c) and u not in T); t3 = next(u for u in T if u in H[w]); t1, t2 = [u for u in T if u != t3]
    tick('S exception E5'); return {c: E[2], v: -E[2], t3: E[0], x: -E[0], w: unit(E[1]+E[2]), t1: circ(t), t2: circ(t+1.5)}
def equality_step(H, d, v, w):
    """section 4, n >= d+4"""
    n = len(H); R = sub(H, set(H)-{v, w}); K = cliques(R, d); b = book(R, d+1)
    if not K and b is None: tick('S equality, poles'); return poles(H, d, v, w)
    if (d, n) in ((5, 10), (4, 8)):
        q = cross(H, d)
        if q is None: raise Stuck('equality exception without matching')
        tick('S equality exception %d,%d' % (d, n)); return q
    if (d, n) != (4, 9): raise Stuck('no case applies (equality)')
    S = K[0] if K else b[0]; u = next(u for u in S if u not in H[v])
    tick('S equality exception 4,9, case %d' % (1 if K else 2)); return poles(H, d, v, u)
def lam(d): return (math.sqrt(2)+math.sqrt(2+2*d))/(2*d)     # d*x^2 - sqrt2*x - 1/2 = 0
def embed_space(G, d):
    if d < 4 or ne(G) > h(d)+1 or cliques(G, d+2) or excluded_equality(G, d) == 'Q': raise Stuck('hypothesis')
    s2 = math.sqrt(2); H, order = core_of(G, d); I = np.eye(d); bk = book(H, d+2) if H else None
    if bk is None and not cliques(H, d+1):                  # 5.1
        if excluded_equality(G, d) == 'P':
            H = {v: s for v, s in G.items() if s}; C = [v for v in H if len(H[v]) == d+2]; pos = {v: I[i]/s2 for i, v in enumerate(C)}; base = [pos[v] for v in C]
            u = next(v for v in H if v not in C and len(H[v]-set(C)) == 1)
            while u is not None:
                pos[u] = rand_common(base+[pos[x] for x in H[u] if x in pos and x not in C]); u = next((x for x in H[u] if x not in pos), None)
            for v in G:
                if v not in pos: pos[v] = 10+rng.normal(size=d)
            tick('R K_{d-2} v P_5'); return pos
        return {v: x/s2 for v, x in embed_sphere(G, d).items()}
    return space_book(G, H, bk, d) if bk is not None else space_clique(G, H, order, d)
def space_book(G, H, bk, d):
    """5.2"""
    s2 = math.sqrt(2); I = np.eye(d); S = set(bk[0]) | set(bk[1]); far = lambda i: 10*(i+1)*I[0]
    if set(H) != S:
        X = set(H)-S; u = next(iter(X)); C, T = bk
        if len(X) != 1 or len(H[u]) != d-1 or any(a in H[b] for a in T for b in T) or ne(G) != ne(H): raise Stuck('H larger than S')
        pos = {v: I[i]/s2 for i, v in enumerate(C)}; base = [pos[v] for v in C]
        for t in T: pos[t] = rand_common(base)
        pos[u] = rand_common([pos[x] for x in H[u]])
        for i, v in enumerate(v for v in G if v not in pos): pos[v] = far(i)
        tick('R book and one vertex, %d of T' % len(H[u] & set(T))); return pos
    x, y = next((a, b) for a in S for b in S if a != b and b not in H[a])
    pos = {v: I[i]/s2 for i, v in enumerate(v for v in S if v not in (x, y))}; pos[x] = lam(d)*np.ones(d); pos[y] = (s2-math.sqrt(2+2*d))/(2*d)*np.ones(d)
    left = set(G)-S; comps = []
    while left:
        c = {left.pop()}; st = list(c)
        while st:
            for a in G[st.pop()] & left: left.discard(a); c.add(a); st.append(a)
        comps.append(sorted(c))
    for i, c in enumerate(comps):
        Y = sorted(v for v in S if G[v] & set(c)); k = len(Y); t = ne(sub(G, c)); z = len(c)
        if k+t > d-1 or k > d-2: raise Stuck('component')
        if k == 0:
            for j, v in enumerate(c): pos[v] = I[j]/s2 + far(i)
            continue
        o, r, Z = common([pos[v] for v in Y]); both = x in Y and y in Y; N = d-k+1
        if abs(1-r*r-((d-k+3)/(2*(d-k+2)) if both else (k-1)/(2*k))) > 1e-9 or len(Z) != N or z > N-1: raise Stuck('circumradius or dimension')
        al = 1-1/(2*r*r); L = np.linalg.cholesky((1-al)*np.eye(z)+al*np.ones((z, z))); O = np.linalg.qr(rng.normal(size=(N, N)))[0]
        for j, v in enumerate(c): pos[v] = o + r*(np.concatenate([L[j], np.zeros(N-z)]) @ O @ Z)
        tick('R component, two apexes' if both else 'R component, simplex')
        if k+t == d-1: tick('R component with d-1 edges')
    tick('R book'); return pos
def space_clique(G, H, order, d):
    """5.3"""
    s2 = math.sqrt(2); I = np.eye(d); K = set(cliques(H, d+1)[0])
    if set(H) != K:
        X = sorted(set(H)-K)
        if len(X) != 2 or X[1] not in H[X[0]] or any(len(H[u] & K) != d-2 for u in X) or ne(G) != ne(H): raise Stuck('H larger than K')
        u1, u2 = X; A1, A2 = K-H[u1], K-H[u2]; V = sorted(K); pos = {v: I[i]/s2 for i, v in enumerate(V[:d])}; pos[V[d]] = lam(d)*np.ones(d)
        if A1 & A2:
            p = pos[min(A1 & A2)]; o, r, Z = common([pos[v] for v in K-A1]); q = o + r*unit((p-o)/r + 0.05*unit(rng.normal(size=len(Z))) @ Z); pos[u1] = q
            pos[u2] = rand_common([pos[v] for v in K-A2]+[q]); tick('R clique and two vertices, common missing vertex')
        else:
            for u, A in ((u1, A1), (u2, A2)):
                P = np.array([pos[v] for v in A]); o = P.mean(0); e = unit(P[0]-o); f = P[1]-o; f = unit(f-(f @ e)*e); t = rng.uniform(0.3, 1.8); pos[u] = o+np.linalg.norm(P[0]-o)*(math.cos(t)*e+math.sin(t)*f)
            tick('R clique and two vertices, disjoint missing sets')
        for i, v in enumerate(v for v in G if v not in pos): pos[v] = 10*(i+1)*I[0]
        return pos
    W = set(G)-K; free = [v for v in K if not G[v] & W]; u0 = None
    if free: v = free[0]; seq = order[::-1]; tick('R clique, free vertex')
    else:
        K1 = [v for v in K if len(G[v] & W) == 1]; B = sorted((w for w in W if len(G[w]) >= d-1), key=lambda w: -len(G[w] & K))
        if len(K1) < 5 or len(B) > 2: raise Stuck('count')
        if len(B) == 2 and (B[1] not in G[B[0]] or len(G[B[1]] & K) > d-3 or not any(B[0] in G[v] for v in K1)): raise Stuck('two vertices of large degree')
        v = next((v for v in K1 if B and B[0] in G[v]), K1[0]); u0 = next(iter(G[v] & W))
        seq = [u0]+[w for w in B if w != u0]+[w for w in W if w != u0 and w not in B]; tick('R clique, no free vertex, %d of large degree' % len(B))
    base = [u for u in K if u != v]; pos = {u: I[i] for i, u in enumerate(base)}
    for w in seq:
        nb = [u for u in G[w] if u in pos]
        if w == u0:
            idx = [i for i, u in enumerate(base) if u not in G[w]]; m = len(idx)
            if m < 3: raise Stuck('u0')
            z = rng.normal(size=m); z -= z.mean(); z = unit(z)*math.sqrt(1-1/m)+1/m; p = np.zeros(d); p[idx] = z; pos[w] = p
        else:
            if len(nb) > d-2: raise Stuck('order')
            pos[w] = rand_orth([pos[u] for u in nb], d)
    pos = {u: x/s2 for u, x in pos.items()}; pos[v] = lam(d)*np.ones(d); return pos
def check(G, pos, d, sphere):
    """'' if correct, otherwise the reason"""
    if set(pos) != set(G): return 'vertices missing'
    V = list(G); X = np.array([pos[v] for v in V])
    if X.shape != (len(V), d): return 'dimension'
    D = np.sqrt(np.maximum(((X[:, None]-X[None])**2).sum(2), 0)); ix = {v: i for i, v in enumerate(V)}
    if len(V) > 1 and (D+10*np.eye(len(V))).min() < 1e-5: return 'two points closer than 1e-5'
    want = math.sqrt(2) if sphere else 1.0
    if sphere and abs((X*X).sum(1)-1).max() > 1e-9: return 'not on the sphere'
    return '' if all(abs(D[ix[a], ix[b]]-want) < 1e-9 for a in G for b in G[a]) else 'edge length'
