"""Runs the algorithm of embed.py and verifies each result from the edge list (all distances 1 up to 1e-9, all points distinct).
usage: check_embed.py small            all graphs without isolated vertices on at most 7 vertices, d = 2,...,6 (networkx atlas)
       check_embed.py g6 FILE d        all graphs of a graph6 file (from geng) within the hypotheses of Theorem 1 (d >= 4) and Theorem 2
       check_embed.py random SEED N    structured random graphs, d = 4,...,9 (the attachment steps of the proof)
       check_embed.py lists D FILE     completeness of a list of graphs with minimum degree >= D-1 for at most 7 vertices, against the networkx atlas
       check_embed.py controls         the two extremal families, and the verifier on spoiled placements"""
import sys, math, time, itertools
import numpy as np, networkx as nx
import embed as M
def todict(g): return {v: set(g[v]) for v in g}
bad = 0; again = {}; done = {'space': 0, 'sphere': 0, 'excluded': 0}
def run(G, d):
    global bad
    e = M.ne(G); eq = e == M.h(d)+1
    if e > M.h(d)+(d > 3): return
    for kind in ('space', 'sphere'):
        if kind == 'space':
            if d < 4: continue                               # Theorem 1 for d = 3 is House's theorem
            skip = bool(M.cliques(G, d+2)) or (eq and is_join(G, d-3, nx.complete_bipartite_graph(3, 3)))
        else: skip = bool(M.cliques(G, d+1)) or M.book(G, d+2) is not None or (eq and (is_join(G, d-3, nx.complete_bipartite_graph(3, 3)) or is_join(G, d-2, nx.path_graph(5))))
        if skip: done['excluded'] += 1; continue
        why = ''
        for attempt in range(6):                             # the free choices are random; a numerically degenerate choice is repeated and counted
            try: why = M.check(G, M.embed_space(G, d) if kind == 'space' else M.embed_sphere(G, d), d, kind == 'sphere')
            except M.Degenerate as e: why = str(e)
            except M.Stuck as e: why = 'proof does not cover the graph: '+str(e); break
            if not why: break
            again[why] = again.get(why, 0)+1
        done[kind] += 1
        if why:
            bad += 1
            if bad < 6: print('FAIL', why, kind, d, sorted((a, b) for a in G for b in G[a] if a < b))
def edges(E):
    G = {}
    for a, b in E: G.setdefault(a, set()).add(b); G.setdefault(b, set()).add(a)
    return G
def graph_join(a, H):
    n = H.number_of_nodes(); g = nx.disjoint_union(nx.complete_graph(a), nx.convert_node_labels_to_integers(H))
    g.add_edges_from((i, a+j) for i in range(a) for j in range(n)); return g
def is_join(G, a, H):
    """is G = K_a v H, up to isolated vertices? (tested by isomorphism, independently of embed.py)"""
    g = nx.Graph((u, v) for u in G for v in G[u]); f = graph_join(a, H)
    return g.number_of_nodes() == f.number_of_nodes() and g.number_of_edges() == f.number_of_edges() and nx.is_isomorphic(f, g)
def residual(g, d, sphere, starts=25):
    """best value found of the sum of squared errors, points kept apart by a penalty; numerical evidence only"""
    from scipy.optimize import least_squares
    V = list(g); ix = {v: i for i, v in enumerate(V)}; E = np.array([(ix[a], ix[b]) for a, b in g.edges()]); N = np.array([(a, b) for a, b in itertools.combinations(range(len(V)), 2) if not g.has_edge(V[a], V[b])])
    def f(x):
        X = x.reshape(-1, d); r = [((X[E[:, 0]]-X[E[:, 1]])**2).sum(1)-(2 if sphere else 1)]
        if sphere: r.append((X*X).sum(1)-1)
        if len(N): r.append(np.maximum(0, 0.5-np.sqrt(((X[N[:, 0]]-X[N[:, 1]])**2).sum(1)+1e-12)))
        return np.concatenate(r)
    r = np.random.default_rng(5); return min(2*least_squares(f, r.normal(size=len(V)*d)*0.6).cost for _ in range(starts))
M.ALLPAIRS = '--allpairs' in sys.argv; mode = sys.argv[1]; t0 = time.time()
if mode == 'small':
    for g in nx.graph_atlas_g():
        if g.number_of_nodes() and min(dict(g.degree()).values()) > 0:
            for d in range(2, 7): run(todict(g), d)
elif mode == 'g6':
    d = int(sys.argv[3])
    for line in open(sys.argv[2], 'rb'):
        if line.strip(): run(todict(nx.from_graph6_bytes(line.strip())), d)
elif mode == 'random':
    r = np.random.default_rng(int(sys.argv[2]))
    for it in range(int(sys.argv[3])):
        d = int(r.integers(4, 10)); kind = it % 9; hd = M.h(d)+1
        if kind == 0:                                        # K_{d+2} minus a non-empty part of a triangle, up to d-1 further edges
            base = [e for e in itertools.combinations(range(d+2), 2) if e not in [(0, 1), (0, 2), (1, 2)][:int(r.integers(1, 4))]]; n0 = d+2
        elif kind == 1: base = list(itertools.combinations(range(d+1), 2)); n0 = d+1
        elif kind == 2:                                      # K_{d+1}, every vertex with an outside neighbour, mostly on few outside vertices
            base = list(itertools.combinations(range(d+1), 2)); n0 = d+1; m = int(r.integers(2, 5)); q = r.permutation(d+1)
            big = int(r.integers(0, d-1)); base += [(int(v), n0) if i < big else (int(v), n0+1+int(r.integers(0, m))) for i, v in enumerate(q)]
        elif kind == 3:                                      # d+3 or d+4 vertices, six or more missing edges
            n0 = d+3+int(r.integers(0, 2)); al = list(itertools.combinations(range(n0), 2)); base = [al[i] for i in r.permutation(len(al))[:hd]]
        elif kind == 5:                                      # K_{d+2} - K_3 and a vertex of degree d-1
            n0 = d+3; base = [e for e in itertools.combinations(range(d+2), 2) if e not in [(0, 1), (0, 2), (1, 2)]]; i = int(r.integers(0, 4))
            miss = {int(x) for x in r.choice(3, i, replace=False)} | {int(x) for x in 3+r.choice(d-1, 3-i, replace=False)}; base += [(x, d+2) for x in range(d+2) if x not in miss]
        elif kind == 6:                                      # K_{d+1} and two adjacent vertices with d-2 neighbours each
            n0 = d+3; base = list(itertools.combinations(range(d+1), 2))+[(d+1, d+2)]; a = int(r.integers(0, 4 if d > 4 else 3)); a = max(a, 0)
            miss = [{0, 1, 2}, {x+3-a for x in range(3)}]; base += [(x, d+1+j) for j in (0, 1) for x in range(d+1) if x not in miss[j]]
        elif kind == 7:                                      # K_{d+1} and two adjacent vertices of degree d-1 whose neighbours cover it (d >= 6)
            if d < 6: continue
            n0 = d+3; base = list(itertools.combinations(range(d+1), 2))+[(d+1, d+2)]; k = int(r.integers(3, d-2)); q = [int(x) for x in r.permutation(d+1)]
            base += [(x, d+1) for x in q[:d-2]]+[(x, d+2) for x in q[::-1][:k]]+[(d+2, d+3+j) for j in range(d-2-k)]; n0 += d-2-k
        elif kind == 8:                                      # K_{d-2} v P_5, or K_{d-2} v (C_4 and a vertex)
            n0 = d+3; base = list(itertools.combinations(range(d-2), 2))+[(i, j) for i in range(d-2) for j in range(d-2, d+3)]+[(d-2+i, d-1+i) for i in range(3)]+[(d+1, d+2) if r.random() < .5 else (d-2, d+1)]
        else:                                                # K_{d+1} - K_3 and two vertices (Case 2)
            n0 = d+3; tri = [(0, 1), (0, 2), (1, 2)]; a = int(r.integers(0, d+1)); b = {int(x) for x in r.choice(d+1 if r.random() < .5 else 3, 2, replace=False)}
            base = [e for e in itertools.combinations(range(d+1), 2) if e not in tri]+[(i, d+1) for i in range(d+1) if i != a]+[(i, d+2) for i in range(d+1) if i not in b]
        E = set(base)
        if len(E) > hd: continue
        extra = int(r.integers(0, hd-len(E)+1)) if r.random() < .5 else hd-len(E); n1 = n0+int(r.integers(1, 6)); tries = 0
        while extra and kind != 3 and tries < 500:
            tries += 1; a, b = sorted(int(x) for x in r.integers(0, n1, 2))
            if a != b and b >= n0 and (a, b) not in E: E.add((a, b)); extra -= 1
        run(edges(E), d)
elif mode == 'lists':
    d = int(sys.argv[2]); hd = M.h(d)+(d > 3); n0 = d
    A = [g for g in nx.graph_atlas_g() if g.number_of_nodes() >= n0 and min(dict(g.degree()).values()) >= d-1 and g.number_of_edges() <= hd]
    B = [g for g in (nx.from_graph6_bytes(l.strip()) for l in open(sys.argv[3], 'rb') if l.strip()) if g.number_of_nodes() <= 7]
    used = set()
    for g in A:
        i = next((i for i, f in enumerate(B) if i not in used and f.number_of_edges() == g.number_of_edges() and nx.is_isomorphic(f, g)), None)
        if i is None: bad += 1
        else: used.add(i)
    bad += len(B)-len(used); print(f'list for d={d}: {len(B)} graphs with at most 7 vertices, {len(A)} in the atlas, unmatched {bad}'); sys.exit(1 if bad or not A else 0)
elif mode == 'controls':
    def need(c, s):
        global bad
        print(('ok   ' if c else 'FAIL ')+s); bad += not c
    for d in range(4, 8):
        g = graph_join(d-3, nx.complete_bipartite_graph(3, 3)); need(g.number_of_edges() == M.h(d)+1 and not M.cliques(todict(g), d+2), f'K_{d-3} v K_3,3 has C({d}+3,2)-6 = {g.number_of_edges()} edges and no K_{d+2}')
        r1 = residual(g, d, False); worst = 0
        cls = {}
        for e in g.edges(): cls.setdefault(tuple(sorted(x < d-3 for x in e)), e)
        for e in cls.values():
            f = g.copy(); f.remove_edge(*e); G = todict(f); need(not M.check(G, M.embed_space(G, d), d, False), f'   without edge {e} it is realised in R^{d}'); worst = max(worst, residual(f, d, False))
        need(r1 > 1e-5 and worst < 1e-15, f'   numerical minimisation in R^{d}, non-adjacent points at distance >= 1/2: residual {r1:.1e} for the graph, {worst:.1e} without one edge')
    for d in range(2, 6):
        g = graph_join(d-2, nx.path_graph(5)); G = todict(g)
        need(g.number_of_edges() == M.h(d)+1 and not M.cliques(G, d+1) and M.book(G, d+2) is None, f'K_{d-2} v P_5 has {g.number_of_edges()} edges and none of the excluded subgraphs of Theorem 2')
        r1 = residual(g, d, True); need(r1 > 1e-3, f'   numerical minimisation on the sphere in R^{d}: residual {r1:.4f}')
    for _ in (0,):
        G = todict(graph_join(2, nx.path_graph(4))); p = M.embed_sphere(G, 4); need(M.check(G, p, 4, True) == '', 'verifier accepts a correct placement of K_2 v P_4 on the sphere in R^4')
        q = dict(p); q[0] = M.unit(q[0]+1e-6); need(M.check(G, q, 4, True) == 'edge length', '   rejects it after moving one point by about 1e-6')
        q = dict(p); a, b = next((a, b) for a in G for b in G if a != b and b not in G[a]); q[a] = q[b]; need('closer' in M.check(G, q, 4, True), '   rejects it when two non-adjacent vertices coincide')
        q = dict(p); del q[0]; need(M.check(G, q, 4, True) != '', '   rejects it when a vertex is missing')
        for name, g, d in (('K_6 in R^4', nx.complete_graph(6), 4), ('K_1 v K_{3,3} in R^4', graph_join(1, nx.complete_bipartite_graph(3, 3)), 4)):
            try: M.embed_space(todict(g), d); r = False
            except M.Stuck: r = True
            need(r, f'the algorithm refuses {name}')
        for d in (4, 5):
            for name, g in ((f'K_{d-2} v P_5', graph_join(d-2, nx.path_graph(5))), (f'K_{d-3} v K_3,3', graph_join(d-3, nx.complete_bipartite_graph(3, 3)))):
                try: M.embed_sphere(todict(g), d); r = False
                except M.Stuck: r = True
                need(r, f'the algorithm refuses {name} on the sphere in R^{d}')
print(mode, 'embedded and verified:', done, 'failures:', bad, 'random choices repeated:', again, 'time %.0f s' % (time.time()-t0)); print('steps used:', dict(sorted(M.STAT.items())))
sys.exit(1 if bad or (mode != 'controls' and done['sphere'] == 0) else 0)
