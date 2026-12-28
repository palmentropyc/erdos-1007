# Graphs of dimension greater than d with few edges (on Erdős Problem 1007)

## 1. Statements

All graphs are finite and simple. A graph is **realizable in R^d** if its vertices can be placed at distinct points of R^d so that adjacent vertices are at distance 1
(non-adjacent ones may be at distance 1 too). The dimension of G is the least such d. S^{d−1} is the sphere of radius 1/√2 with centre 0 in R^d; two of its points are
at distance 1 exactly when they are orthogonal. K_m − K_3 is K_m without the edges of a triangle, that is, K_{m−3} joined to three independent vertices. G ∨ H is the join, P_m the path with m vertices.

**Theorem 1.** Let d ≥ 3 and let G be a graph with at most C(d+3,2) − 6 edges. Then G has dimension greater than d if and only if

 - G contains K_{d+2}, or
 - G consists of K_{d−3} ∨ K_{3,3} and isolated vertices.

The graph K_{d−3} ∨ K_{3,3} is K_{d+3} without two disjoint triangles; it has exactly C(d+3,2) − 6 = C(d+2,2) + d − 4 edges and does not contain K_{d+2}. So

 - every graph with at most C(d+3,2) − 7 edges and without K_{d+2} is realizable in R^d, this bound is best possible for every d ≥ 3, and the extremal graph is unique up to isolated vertices.

**Theorem 2.** Put h(d) = C(d+3,2) − 7 (h(2) = 3, h(3) = 8, h(4) = 14, h(5) = 21).
(a) Let d ≥ 2. A graph with at most h(d) edges is realizable on S^{d−1} if and only if it contains neither K_{d+1} nor K_{d+2} − K_3.
(b) Let d ≥ 4. A graph with h(d) + 1 edges is realizable on S^{d−1} if and only if it contains neither K_{d+1} nor K_{d+2} − K_3 and does not consist of K_{d−2} ∨ P_5 or K_{d−3} ∨ K_{3,3} and isolated vertices.

(For d = 3, (b) is false: the cube without a vertex has 9 edges and is not realizable on S^2, as noted in [FKS, section 5].)

**Known.** Let f(d) be the least number of edges of a graph that is not realizable in R^d.

 - Problem 1007 asks for f(3). House (Discrete Math. 313 (2013) 1783–1789): f(3) = 9, attained only by K_{3,3}. This is Theorem 1 for d = 3, since K_5 has 10 edges and a graph with at most 9 edges has dimension at most 4, because f(4) = 15; we do not prove it again.
 - Chaffee and Noble (Australas. J. Combin. 64 (2016) 327–333): f(4) = 15, attained only by K_6 and K_1 ∨ K_{3,3}. This is Theorem 1 for d = 4.
 - Chaffee and Noble (Graphs Combin. 2017, doi 10.1007/s00373-017-1854-8): f(5) = 21, attained only by K_7. Theorem 1 for d = 5 goes one edge further.
 - Frankl, Kupavskii and Swanepoel [FKS] (Embedding graphs in Euclidean space, J. Combin. Theory Ser. A 171 (2020) 105146, arXiv 1802.03092), answering a question of Erdős and Simonovits: f(d) = C(d+2,2) for d ≥ 4, and for d ≥ 4 a graph with
   fewer than C(d+2,2) edges and without K_{d+1} and K_{d+2} − K_3 is realizable on S^{d−1}.
 - D. Shah (Lean 4 proof, github.com/Dishah3241/EdgeThresholdUniqueness, September 2026): for d ≥ 6, K_{d+2} is the only graph without isolated vertices that has C(d+2,2) edges and is not realizable in R^d. Theorem 1 goes d − 4 edges further.
   At C(d+3,2) − 5 edges, K_{d−3} ∨ K_{3,3} with one further edge must be added to the list.
   For d = 3 and graphs with at most 7 vertices, the next number of edges is settled in Shah's repository github.com/Dishah3241/GraphDimension (file Extremal/TenEdges.lean): at most 10 edges and neither K_5 nor K_{3,3} imply that the graph is realizable in R^3.
 - The dimension of K_{d−3} ∨ K_{3,3} is d+1: H. Maehara (Discrete Math. 72 (1988)) determined the faithful version for all complete multipartite graphs; M. Noble, arXiv 2106.05333, Theorem 2.1, deduces the dimension used here, and Theorem 2.3(v) there says that without any one edge the graph has dimension at most d.
 - Alon and Kupavskii (Two notions of unit distance graphs, J. Combin. Theory Ser. A 125 (2014) 1–17, arXiv 1306.3916) studied *faithful* realizations, in which non-adjacent vertices must not be at distance 1. They found, for d ≥ 4, a bipartite graph with
   C(d+3,2) − 6 edges and no faithful realization in R^d, and asked (section 3): "Is there any non-trivial example whose number of edges is between that of K_{d+2} and this upper bound?" For ordinary realizations Theorem 1 answers the analogous
   question: there is none, apart from the graphs that contain K_{d+2}. For faithful realizations the question is not answered here, because our realizations need not be faithful.

**What is new and what is not.** The plan (induction on d, deleting vertices of small degree, putting two non-adjacent vertices at the poles, matchings of the complement) is that of [FKS]; Lemmas A, B, C below are their Lemma 11, Lemma 13 and
Proposition 2. Shah already ran this plan with C(d+2,2) edges, where for d ≥ 6 no exceptional configuration appears on the sphere and at most three edges have to be placed around K_{d+2} minus some edges. The blueprint of that repository states the counting steps of the induction
for a variable number b of edges, under the hypothesis b < C(d+2,2) + d − 4 (in Case 2: d − 5 instead of d − 4), but it contains no theorem above C(d+2,2) edges. New are the range up to C(d+3,2) − 6 edges, for all d and also on the
sphere, with the analysis of the configurations that then appear, the placement of up to 2d−3 further edges around K_{d+1} and of up to d−1 around K_{d+2} − K_3, and the uniqueness of the extremal graph for d ≥ 5.

## 2. Tools

We use h(d) − h(d−1) = d+2 and h(d) = C(d+2,2) + d − 5 = C(d+1,2) + 2d − 4 = C(d,2) + 3d − 4. On S^{d−1} we speak of orthogonal unit vectors and scale by 1/√2 at the end.

**Lemma A.** If x has degree at most d−2 in G and G − x is realizable on S^{d−1}, d ≥ 2, then so is G. Moreover the points available for x contain a circle, so finitely many points can be avoided.
*Proof.* The neighbours of x span a space of dimension at most d−2; its orthogonal complement has dimension at least 2. ∎

**Lemma B.** If a graph has at most d vertices, or has d+k vertices, k ≥ 1, and its complement has a matching of size k, then it is realizable on S^{d−1}.
*Proof.* Put the k non-adjacent pairs at ±e_1, …, ±e_k and the other d−k vertices at e_{k+1}, …, e_d. ∎

**Lemma C** ([FKS, Proposition 2]). A graph of maximum degree at most d−1 is realizable on S^{d−1}, d ≥ 2.

**The core.** Delete vertices of degree at most d−2 one after another as long as there are any. What remains is called the core of G. It is empty or has minimum degree at least d−1, and it contains every subgraph of G of minimum degree at least
d−1, because no vertex of such a subgraph is ever deleted. In particular it contains every K_{d+1} and every K_{d+2} − K_3 of G. By Lemma A, G is realizable on S^{d−1} if its core is.

**Counting.** Let X be a set of m vertices of a graph H and t(X) the number of edges with at least one end in X. With e(X) edges inside X and e(X,S) edges to S = V(H) \ X,

  t(X) = e(X) + e(X,S) = Σ_{x∈X} deg x − e(X) = ½( Σ_{x∈X} deg x + e(X,S) ).  (1)

Suppose H has minimum degree at least d−1, and X contains a vertex v of degree D ≥ d and a vertex w not adjacent to v. Then e(X) ≤ C(m,2) − 1, and v has at least D − m + 2 neighbours in S. By (1)

  t(X) ≥ D + (m−1)(d−1) − C(m,2) + 1,  (2)
  t(X) ≥ ½( 2D + (m−1)(d−1) − m + 2 ) ≥ ½( (m+1)d − 2m + 3 ).  (3)

If the right side of (2) with D = d is attained, then D = d, all other vertices of X have degree d−1, and vw is the only pair of X that is not adjacent. If the last expression of (3) is attained, then D = d,
all other vertices of X have degree d−1, and e(X,S) = d − m + 2, all these edges being at v.

**The excluded graphs.** K_{d+1} is not realizable on S^{d−1}, since there are no d+1 pairwise orthogonal vectors. K_{d+2} − K_3 is not, since the line orthogonal to d−1 pairwise orthogonal vectors contains two unit vectors only. K_{d−2} ∨ P_5 is
not: the K_{d−2} leaves a plane for P_5 = x_1x_2x_3x_4x_5, and in a plane x_1, x_3 ⊥ x_2 and x_3 ≠ x_1 give x_3 = −x_1, and in the same way x_5 = −x_3 = x_1. K_{d−3} ∨ K_{3,3} is not realizable in R^d at all; this is proved in section 6.
So the "only if" parts of Theorem 2 hold.

## 3. Proof of Theorem 2(a)

Induction on d. **d = 2.** The graph has at most 3 edges and contains neither K_3 nor K_4 − K_3 = K_{1,3}. So its components are paths with at most 3 edges. Place such a path at x, y, −x, −y (or an initial part) with
x ⊥ y on the unit circle, and rotate the components so that no two vertices coincide.

**d ≥ 3.** Let H be the core of G. If it is empty we are done. Otherwise H has minimum degree at least d−1, at most h(d) edges, and contains neither K_{d+1} nor K_{d+2} − K_3. Let n = |V(H)|.

*(i) n ≤ d+2.* If n ≤ d, use Lemma B. If n = d+1, some pair is not adjacent; use Lemma B with k = 1. If n = d+2 and the complement has two disjoint edges, use Lemma B with k = 2. Otherwise the edges of the complement
form a star or lie in a triangle, and H contains K_{d+1} or K_{d+2} − K_3, a contradiction.

*(ii) n ≥ d+3, some vertex v adjacent to all others.* H − v has at most h(d) − (d+2) = h(d−1) edges, and contains neither K_d nor K_{d+1} − K_3, since v could be added. By induction it is realizable in the
hyperplane orthogonal to e_d; put v at e_d.

*(iii) n ≥ d+3, no such vertex.* Let D be the maximum degree. If D ≤ d−1 use Lemma C. Let D ≥ d, let v be any vertex of degree D, w any vertex not adjacent to v, and R = H − v − w. Then R has at most
h(d) − d − (d−1) ≤ h(d) − (d+2) = h(d−1) edges, because d ≥ 3. If R contains neither K_d nor K_{d+1} − K_3, realize R in the hyperplane orthogonal to e_d by induction and put v, w at e_d, −e_d (**poles**). It remains to treat two cases.

**Case 1: R contains K_d.** Let S be the vertex set of a K_d in R, X = V(H) \ S and m = |X| = n − d ≥ 3; v, w ∈ X. At most h(d) − C(d,2) = 3d − 4 edges do not lie in S: t(X) ≤ 3d−4.
A vertex of S has d−1 neighbours in S and degree at most D.

 - m ≥ 5. The last expression in (3) increases with m, so t(X) ≥ (6d−7)/2 > 3d−4, a contradiction.
 - m = 4. By (2), t(X) ≥ d + 3(d−1) − 5 = 4d − 8, so d ≤ 4.
   If d = 4, equality holds in (2): D = 4, X = {v, w, x, y} with all pairs adjacent except vw, and deg v = 4, deg w = deg x = deg y = 3. So v has two neighbours in S, w has one, and x, y have none.
   Each vertex of S has at most D − 3 = 1 neighbour in X. So with S = {k_1,…,k_4} we have v ~ k_1, k_2 and w ~ k_3 (**E2**). The complement has the perfect matching vk_3, wk_1, xk_2, yk_4; use Lemma B with k = 4.
   If d = 3, then t(X) ≤ 5 = (5d−5)/2, so equality holds in (3): D = 3, the other vertices of X have degree 2, and the only edge between X and S is at v. So w, x, y have both neighbours in X. As w is not adjacent to v, w ~ x, y,
   and then v ~ x, y (**E3**: a triangle k_1k_2k_3 and a 4-cycle vxwy joined by the edge vk_1). Realization: v = e_3, k_2 = −e_3, k_1 = e_1, k_3 = e_2, x = (cos α, sin α, 0), y = −x, w = (−sin α, cos α, 0), with
   0 < α < π/2.
 - m = 3. By (2), t(X) ≥ d + 2(d−1) − 2 = 3d−4. So equality holds: D = d, X = {v, w, x} with x ~ v, w, and deg w = deg x = d−1. The number of edges between X and S is (d + 2(d−1)) − 2·2 = 3d − 6, and each vertex of S has at
   most one neighbour in X, so 3d − 6 ≤ d and d = 3. Then v has two neighbours k_1, k_2 in S, w has one, k_3, and x has none (**E1**). The complement has the perfect matching vk_3, wk_1, xk_2; use Lemma B with d = k = 3.

**Case 2: R contains no K_d but contains K_{d+1} − K_3.** Its vertex set is S = C ∪ T with C a clique of d−2 ≥ 1 vertices and T = {t_1,t_2,t_3}, all joined to C. T is independent, since C and two adjacent vertices of T would form a K_d.
So there are C(d+1,2) − 3 edges inside S, and with X = V(H) \ S we have t(X) ≤ h(d) − C(d+1,2) + 3 = 2d − 1. Here m = |X| = n − d − 1 ≥ 2 and v, w ∈ X.

 - m ≥ 5. By (3), t(X) ≥ (6d−7)/2 > 2d−1, a contradiction.
 - m = 4. By (3), (5d−5)/2 ≤ 2d−1, so d = 3 and equality holds; hence there is only one edge between X and S. But each t_i has degree at least 2 and only one neighbour in S, so there are at least three such edges, a contradiction.
 - m = 3. By (2), 3d − 4 ≤ 2d − 1, so d = 3 and equality holds: D = 3, X = {v, w, x} with x ~ v, w, and w, x have degree 2. So v has two neighbours in S and w has one. The vertex c of C has degree 3 = D inside S, so it has none in
   X; and each t_i needs one. So, numbering suitably, v ~ t_1, t_2 and w ~ t_3 (**E5**: edges ct_1, ct_2, ct_3, vt_1, vt_2, vx, wx, wt_3). Realization: c = e_3, v = −e_3, t_3 = e_1, x = −e_1, w = (e_2+e_3)/√2, and t_1, t_2 two
   further points of the circle orthogonal to e_3, different from ±e_1.
 - m = 2. Then t(X) = deg v + deg w ≥ D + d − 1 ≥ 2d−1. So equality holds: D = d and deg w = d−1. Each vertex of C has degree (d−3) + 3 = d = D inside S, so it is not adjacent to v or w. Hence v has only neighbours in T, d ≤ 3, so d = 3, v is
   adjacent to all of T, and w to two vertices of T, say not to t_1 (**E4** = K_{3,3} minus an edge). The complement has the perfect matching wt_1, cv, t_2t_3; use Lemma B with d = k = 3. ∎

## 4. Proof of Theorem 2(b)

Let d ≥ 4, and let G have h(d) + 1 = C(d+3,2) − 6 edges and be none of the excluded graphs. Let H be its core. If H has fewer edges than G, use Theorem 2(a) for H and Lemma A. So assume that H has all h(d) + 1 edges; G is H and isolated vertices.
Let n = |V(H)|. For n ≤ d+2 argue as in (i) above.

**n = d+3.** The complement F of H has exactly 6 edges. If it has a matching of size 3, use Lemma B with k = 3. Otherwise, by the Tutte–Berge formula, there is a set U of vertices with |U| + Σ ⌊|Z|/2⌋ ≤ 2, the sum over the components Z of F − U.

 - |U| = 2. All edges of F have an end in U, so H − U is a K_{d+1}, a contradiction.
 - |U| = 1. The edges of F − U lie in one component with at most 3 vertices, so H − U contains K_{d+2} − K_3, a contradiction.
 - U = ∅ and two components of F have edges. Each has at most 3 vertices, so F consists of two disjoint triangles, and H = K_{d−3} ∨ K_{3,3}, a contradiction.
 - U = ∅ and one component has edges. It has at most 5 vertices. So H = K_{d−2} ∨ J, where J has 5 vertices and 10 − 6 = 4 edges. J contains neither K_3 nor K_{1,3}, since otherwise H would contain K_{d+1} or K_{d−2} ∨ K_{1,3} ⊇ K_{d+2} − K_3. J has no isolated vertex, since the degrees in H are
   at least d−1. So all degrees in J are 1 or 2, there is no triangle, and J = P_5, a contradiction.

**n ≥ d+4, some vertex v adjacent to all others.** H − v has at most h(d) + 1 − (d+3) = h(d−1) edges and contains neither K_d nor K_{d+1} − K_3. Use Theorem 2(a) for d−1 and put v at e_d.

**n ≥ d+4, no such vertex.** Let D be the maximum degree; by Lemma C we may assume D ≥ d. Let v have degree D and w be not adjacent to v. R = H − v − w has at most h(d) + 1 − (2d−1) ≤ h(d−1) edges, because d ≥ 4. If R contains neither K_d nor K_{d+1} − K_3, use
Theorem 2(a) for d−1 and poles.

**Case 1: R contains K_d.** With S, X, m as in section 3, m = n − d ≥ 4 and t(X) ≤ 3d−3. Each vertex of S has at most D − d + 1 neighbours in X.

 - m ≥ 6. By (3), t(X) ≥ (7d−9)/2 > 3d−3, because d > 3; a contradiction.
 - m = 5. By (2), D + 4(d−1) − 9 ≤ 3d−3, so D ≤ 10 − d, and d ≤ D gives d ≤ 5.
   If d = 5, then D = 5 and equality holds in (2): in X only the pair vw is not adjacent, v has degree 5 and so two neighbours in S, w has degree 4 and one neighbour in S, and the other vertices of X have none. Here n = 10 = 2d, and the complement has a perfect
   matching: match v to a vertex of S not adjacent to it, w to another one not adjacent to it, and the rest of X with the rest of S. Use Lemma B with k = 5.
   If d = 4, then t(X) ≤ 9, and the first bound in (3) gives D + 9/2 ≤ 9, so D = 4. Each vertex of S has at most one neighbour in X. By (1), 2e(X) + e(X,S) = Σ deg ≥ 16, and e(X) + e(X,S) ≤ 9; so e(X) ≥ 7 and e(X,S) ≤ 2. As v has at most 3 neighbours in X,
   it has one or two in S; so there is at most one edge between X \ {v} and S. Let b ∈ S be not adjacent to v. R' = H − v − b has at most 15 − 4 − 3 = 8 = h(3) edges. It does not contain K_4 or K_5 − K_3: these graphs have no bridge, so such a subgraph would lie in
   X \ {v} or in S \ {b}, and it could only be a K_4 on X \ {v}; but if e(X,S) = 2 then e(X) ≤ 7 and v has at least 2 neighbours in X, and if e(X,S) = 1 then e(X) ≤ 8 and v has 3 neighbours in X, so at most 5 edges lie in X \ {v}. By Theorem 2(a) for
   d = 3, R' is realizable on S^2; put v and b at the poles.
 - m = 4. By (2), D + 3(d−1) − 5 ≤ 3d−3, so D ≤ 5 and d ≤ 5.
   If d = 5, then D = 5 and equality holds in (2): e(X) = 5, and the degrees in X are 5, 4, 4, 4, so e(X,S) = 17 − 10 = 7. But each of the five vertices of S has at most one neighbour in X, a contradiction.
   If d = 4, then t(X) = e(X) + e(X,S) ≤ 9 and 2e(X) + e(X,S) ≥ D + 9, so e(X) ≥ D. If e(X) = 4, then D = 4 and e(X,S) ≥ 5, but each of the four vertices of S has at most one neighbour in X, a contradiction. So e(X) = 5: only the pair vw of X is not adjacent, and
   e(X,S) ≤ 4. The vertex v has two neighbours in X, so D − 2 in S, and w has at least one in S. Here n = 8 = 2d, and we show that the complement has a perfect matching between X and S.
   If D = 5, then v has 3 neighbours in S, w has one, and the other two vertices of X have none. Match v to the vertex of S not adjacent to it, w to one of the other three not adjacent to it, and the rest arbitrarily.
   If D = 4, each vertex of S is non-adjacent to at least 3 vertices of X, and no vertex of X is adjacent to all of S, because v has exactly two of the at most four edges. So Hall's condition holds. Use Lemma B with k = 4.

**Case 2: R contains no K_d but contains K_{d+1} − K_3.** With S = C ∪ T and X as in section 3, m = n − d − 1 ≥ 3 and t(X) ≤ 2d. Each vertex of C has degree d inside S.

 - m ≥ 5. By (3), t(X) ≥ (6d−7)/2 > 2d, because d ≥ 4; a contradiction.
 - m = 4. By (2), D + 3(d−1) − 5 ≤ 2d, so D ≤ 8 − d, hence d = D = 4 and t(X) ≤ 8. The two vertices c, c' of C have degree 4 inside S, so they have no neighbours in X. Each t_i has degree at least 3 and two neighbours in S, so e(X,S) ≥ 3. With 2e(X) + e(X,S) ≥ 13 we get
   e(X) ≥ 5, so e(X) = 5 and e(X,S) = 3. So in X = {v, w, x, y} only the pair vw is not adjacent, and v has two neighbours in T. Let R' = H − v − c. Its edges are c't_1, c't_2, c't_3, the triangle wxy, and one edge between {w,x,y} and T. So R' has 7 ≤ h(3) edges. Its only cycle is wxy, so it contains neither K_4
   nor K_5 − K_3. Realize R' on S^2 by Theorem 2(a) and put v, c, which are not adjacent, at the poles.
 - m = 3. By (2), D + 2(d−1) − 2 ≤ 2d, so D ≤ 4, hence d = D = 4 and equality holds: X = {v, w, x} with x ~ v, w, and w, x have degree 3. The two vertices c, c' of C have no neighbours in X. So v is adjacent to all of T, w to two vertices of T, and x to one. Here n = 8 = 2d. The
   complement has the perfect matching cv, c'w, xt_i with t_i not adjacent to x, and the other two vertices of T. Use Lemma B with k = 4. ∎

## 5. Proof of Theorem 1: realizations

For d = 3 Theorem 1 is House's theorem. Let d ≥ 4, and let G have at most h(d) + 1 = C(d+3,2) − 6 edges, contain no K_{d+2}, and not consist of K_{d−3} ∨ K_{3,3} and isolated vertices. We realize G in R^d. Let H be its core.

### 5.1 H contains neither K_{d+1} nor K_{d+2} − K_3

Then G does not contain them either. By Theorem 2, G is realizable on S^{d−1}, unless it consists of K_{d−2} ∨ P_5 and isolated vertices. In this case place K_{d−2} as a regular simplex with edges 1. Its circumradius² is (d−3)/(2(d−2)) < 1/2, so the points at distance 1 from all its vertices form a
2-dimensional sphere of radius > 1/√2. On it the points at distance 1 from a given point form a circle. So P_5 can be placed there one vertex after another, with distinct points.

### 5.2 H contains K_{d+2} − K_3

Let S be its vertex set, |S| = d+2, and s the number of pairs in S that are not adjacent; 1 ≤ s ≤ 3, because G has no K_{d+2}. Outside S there are at most h(d) + 1 − C(d+2,2) + s = d − 4 + s ≤ d − 1 edges of G.

**V(H) ≠ S.** Let X = V(H) \ S, m = |X|. By (1), t(X) ≥ 2(d−1) − 1 > d−1 if m = 2 and t(X) ≥ m(d−1)/2 > d−1 if m ≥ 3. So m = 1, X = {u}, u has degree d−1, s = 3, and G has no other edges outside S. So S = C ∪ T with a clique C of d−1 vertices joined to the independent set T of 3 vertices,
and u is adjacent to all but three vertices of S. Place C as a regular simplex with edges 1; the points at distance 1 from C form a circle, and we put T on it. Let N be the set of the d−1 neighbours of u. The points at distance 1 from all of N, if there are any, form a sphere (possibly one point) in an affine space of dimension at least
d − (d−2) = 2. It is enough to see that this sphere is not empty and not a single point; then it is infinite, and u can be placed on it at a new point. If u is not adjacent to two vertices of C, these two are such points. (They are adjacent to all of C and T except themselves.) If u is not adjacent to any vertex of T, the three points of T are such points. In the remaining
case u is not adjacent to exactly two vertices of T and one of C. Then N is a clique, a regular simplex with d−1 vertices and circumradius² (d−2)/(2(d−1)) < 1, and the points in question form a circle.

**V(H) = S.** Let x, y ∈ S be not adjacent. Place the set P of the other d vertices of S at the vertices of a regular simplex with edges 1, and x, y at the two points at distance 1 from all of P. All pairs in S except xy are now at distance 1.
Let W = V(G) \ S. We place the components of G[W] one after another. Let Z be the vertex set of one of them, z = |Z|, t the number of its edges, Y the set of vertices of S that have a neighbour in Z, and k = |Y|. Then k + t ≤ d−1 and z ≤ t+1. We place Z so that all its vertices have distance 1 from each other and from
all of Y; then all edges at Z have length 1.

*k ≤ d−2.* This is clear if t ≥ 1. If t = 0, Z is a single vertex; if it had d−1 neighbours in S, it would belong to the core.

If k = 0, place Z as a regular simplex with edges 1, with z ≤ d vertices, far from everything else. Let k ≥ 1.

*The points at distance 1 from Y.* Y is affinely independent. (This is clear if Y does not contain both x and y, for then it is part of a regular simplex. Otherwise take P = {p_1, …, p_d} with p_i = e_i/√2; then x = λ_1(1,…,1) and y = λ_2(1,…,1) with λ_1 ≠ λ_2.
Let Σα_i p_i + βx + γy = 0 with Σα_i + β + γ = 0, where at most d−4 of the α_i are not 0. A coordinate with α_i = 0 gives βλ_1 + γλ_2 = 0; so βx + γy = 0, hence all α_i = 0, β + γ = 0, and β = γ = 0.) Let o and ρ be the centre and the radius of the sphere through Y in the affine hull of Y.

 - If Y does not contain both x and y, Y is a regular simplex with edges 1 and ρ² = (k−1)/(2k) < 1/2.
 - If x, y ∈ Y, then ρ² = 1/2 + 1/(2(d−k+2)). *Proof.* Let j = k−2 ≤ d−4. The centre c of P is the midpoint of xy, and |x−c|² = 1 − (d−1)/(2d) = (d+1)/(2d). If j = 0, ρ² = (d+1)/(2d), as claimed. Let j ≥ 1 and let g be the centre
   of the j points of Y ∩ P. Then δ² = |c−g|² = (d−1)/(2d) − (j−1)/(2j) = (d−j)/(2dj). By symmetry o lies on the line cg; let σ be its coordinate, measured from c towards g. The line cg is orthogonal to xy and to the affine hull of
   Y ∩ P, so ρ² = σ² + (d+1)/(2d) = (δ−σ)² + (j−1)/(2j), which gives 2δσ = δ² + (j−1)/(2j) − (d+1)/(2d) = (d−1)/(2d) − (d+1)/(2d) = −1/d. Hence σ² = 1/(4d²δ²) = j/(2d(d−j)) and
   ρ² = (j + (d+1)(d−j))/(2d(d−j)) = (d+1−j)/(2(d−j)) = 1/2 + 1/(2(d−j)). ∎

The points at distance 1 from all of Y form the sphere Σ with centre o and radius r = √(1−ρ²) in the space of dimension N = d − k + 1 ≥ 3 through o orthogonal to the affine hull of Y. In the first case r² > 1/2. In the second
r² = 1/2 − 1/(2(N+1)). We have z ≤ N−1: if t ≥ 1 then z ≤ t+1 ≤ d−k, and if t = 0 then z = 1. A regular simplex with z vertices and edges 1 has circumradius² 1/2 − 1/(2z), which is less than r² in both cases. Since z ≤ N, the simplex can be placed with its
vertices on Σ (in an affine subspace of dimension z−1 at the right distance from o). Under the rotations of Σ each vertex can be moved to every point of Σ, so a suitable rotation avoids the finitely many points already used.

### 5.3 H contains K_{d+1} but not K_{d+2} − K_3

Let K be the vertex set of a K_{d+1} in H. At most h(d) + 1 − C(d+1,2) = 2d − 3 edges of G do not lie in K.

**V(H) ≠ K.** Let X = V(H) \ K, m = |X|. If m = 1, the vertex in X has at least d−1 neighbours in K, and with K it contains K_{d+2} − K_3, a contradiction. If m = 3, t(X) ≥ 3(d−1) − 3 > 2d−3, and if m ≥ 4, t(X) ≥ m(d−1)/2 ≥ 2d−2, a contradiction. If m = 2, t(X) ≥ 2(d−1) − 1 = 2d−3. So equality
holds, X = {u_1, u_2} with u_1 ~ u_2, each u_i is adjacent to all of K except a set A_i of three vertices, and G has no other edges. Place K as a regular simplex with edges 1.

 - *A_1 ∩ A_2 = ∅.* Let Γ_i be the circle through the three points of A_i, in the plane of A_i. A point at distance 1 from the three points of A_i projects orthogonally to the centre of Γ_i, so it is at distance 1 from all of Γ_i. This holds for the points of K \ A_i. So a point q ∈ Γ_1 is at distance 1 from all of K \ A_1, in particular from A_2, and hence
   from all of Γ_2. Put u_1 on Γ_1 and u_2 on Γ_2, at points not in K.
 - *There is p ∈ A_1 ∩ A_2.* The points at distance 1 from K \ A_i, a regular simplex with d−2 vertices, form a 2-dimensional sphere Σ_i of radius r > 1/√2, and p ∈ Σ_1 ∩ Σ_2. The distance from p takes on Σ_2 all values from 0 to 2r > 1. So for every point q of Σ_1 near enough to p, the distance from q takes values smaller
   and larger than 1 on Σ_2. The set of points of Σ_2 at distance exactly 1 from q separates these, and a finite set does not separate a 2-dimensional sphere; so it is infinite. Put u_1 at such a point q ∉ K and u_2 at a point of this set that is not in K.

**V(H) = K.** Let W = V(G) \ K. No w ∈ W has more than d−2 neighbours in K, since otherwise it would belong to the core. For a vertex v of K, place K \ {v} at e_1/√2, …, e_d/√2 ∈ S^{d−1} and v at the point λ(1,…,1), where λ > 0 and
dλ² − √2 λ − 1/2 = 0. This says that v is at distance 1 from all of K \ {v}. Since |v|² = dλ² > 1/2, v is not on S^{d−1}.

*(a) Some v ∈ K has no neighbour in W.* Take this v. Place the vertices of W on S^{d−1} in the reverse order of their deletion. Each has at most d−2 neighbours among the vertices placed before, none of them v. By Lemma A this is possible with distinct points.

*(b) Every vertex of K has a neighbour in W.* Let K_1 be the set of vertices of K with exactly one neighbour in W. Counting edges between K and W, 2(d+1) − |K_1| ≤ 2d−3, so |K_1| ≥ 5. Let B be the set of vertices of W that have degree at least d−1 in G.

Suppose first that B has two vertices b, b'. They account for at least 2(d−1) − 1 = 2d−3 edges outside K, so these are all the edges outside K: b and b' are adjacent, have degree d−1, and every edge between K and W ends in b or b'. In particular B = {b, b'}. They do not both have d−2 neighbours in K, since otherwise
they would belong to the core together with K. Let b' have at most d−3. Then b has a neighbour in K_1: otherwise the vertices of K_1 would all be adjacent to b', and the other vertices of K, having two neighbours in W, are adjacent to both b and b'; so b' would be adjacent to all of K.
Let v ∈ K_1 be adjacent to b.
If B has one vertex b, choose v ∈ K_1 adjacent to b if possible, and otherwise v ∈ K_1 arbitrary. If B is empty, let v ∈ K_1 be arbitrary.

Let u be the only neighbour of v in W. Place K as above. Now place W in the following order.

 1. The vertex u. Write its point as p/√2 with a unit vector p. It has distance 1 from v if 1/2 − √2 λ Σp_i + dλ² = 1, which by the choice of λ means Σ p_i = 1. The coordinates p_i that belong to the neighbours of u in K \ {v} have to be 0.
    There are at most d−3 of them, because u has at most d−2 neighbours in K and v is one of them. So M ≥ 3 coordinates are free, and the unit vectors with M free coordinates and coordinate sum 1 form a sphere of dimension M−2 ≥ 1
    and radius √(1 − 1/M) > 0. This is an infinite set, so p can be chosen different from the points already used.
 2. The vertex of B different from u, if there is one. If B = {b, b'}, then u = b, and b' has at most d−3 neighbours in K, so at most d−2 among the vertices placed before. If B = {b} and u ≠ b, then b has no neighbour in K_1 by the choice of v, so it has
    at most (d+1) − 5 = d−4 neighbours in K, and at most d−3 among the vertices placed before.
 3. All other vertices of W in any order. Each has degree at most d−2 in G.

The vertices in 2 and 3 are not adjacent to v, so Lemma A applies to each of them. All edges have length 1 and all points are distinct. ∎

## 6. Proof of Theorem 1: the exceptions

K_{d+2} is not realizable in R^d, since R^d does not contain d+2 points at mutual distances 1. Let d ≥ 3 and suppose that K_{d−3} ∨ K_{3,3} is realized in R^d, with a_1, a_2, a_3 and b_1, b_2, b_3 the two classes of
K_{3,3}. Each class lies on a sphere of radius 1 around a vertex of the other class, and a line meets a sphere in at most two points; so the a_i are not collinear, and neither are the b_i. Let L_A and L_B be the two-dimensional spaces
spanned by the differences a_i − a_j and b_i − b_j. From |a_i − b_k| = 1 for all i, k we get ⟨a_i − a_j, b_k − b_l⟩ = 0, so L_A ⊥ L_B. For d = 3 this is impossible. Let d ≥ 4. The common neighbours of K_{d−3}, a regular simplex with edges 1, circumcentre o
and circumradius² (d−4)/(2(d−3)), lie on a sphere with centre o in a space V of dimension d − (d−4) = 4, with radius² q = 1 − (d−4)/(2(d−3)) = 1/2 + 1/(2(d−3)). Take o as origin of V. Then V = L_A ⊕ L_B. All a_i have the same length and the
same distance from b_k, so b_k ⊥ L_A, that is b_k ∈ L_B; in the same way a_i ∈ L_A. So ⟨a_i, b_k⟩ = 0, but 1 = |a_i − b_k|² = 2q − 2⟨a_i, b_k⟩ gives ⟨a_i, b_k⟩ = q − 1/2 > 0, a contradiction. ∎

## 7. What is computational, and limits

The proof does not use a computer. The programs are controls; see README.md. They check the case analysis of sections 3 and 4, and of section 5 only which cores occur, over all graphs of minimum degree at least d−1 within the edge bounds for d = 3, 4, 5, and carry out the proof as an algorithm that computes coordinates, which are then verified from the edge list with
floating point numbers.

Not settled here: which graphs without K_{d+2} and with C(d+3,2) − 5 edges have dimension greater than d (for d = 3 and at most 7 vertices see Shah's result on ten edges in section 1); and the question of Alon and Kupavskii for faithful realizations.
