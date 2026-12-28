# Notes, Problem 1007 (28 December)

Result: Theorem 1 and Theorem 2 of PROOF.md. History: the first version had the budget C(d+3,2) − 7 (no exception besides K_{d+2}); the final version includes the equality case C(d+3,2) − 6 with the unique new exception.

Sources read: Frankl–Kupavskii–Swanepoel, arXiv 1802.03092 (whole paper); of Noble, arXiv 2106.05333, and Alon–Kupavskii, arXiv 1306.3916, the parts used here; the README and the statements of D. Shah's repositories; plasma-ai page of the problem; abstracts of
House 2013, Chaffee–Noble 2016 and 2017, Maehara 1988.

Prior work that decides what is new:
- The values f(d): House (d = 3), Chaffee–Noble (d = 4, 5), Frankl–Kupavskii–Swanepoel (all d ≥ 4).
- The lists at C(d+2,2) edges: House, Chaffee–Noble (d = 4, 5), and D. Shah, github.com/Dishah3241/EdgeThresholdUniqueness (Lean 4, September 2026), for d ≥ 6, with the same induction and budget C(d+2,2). An earlier draft here claimed this uniqueness as new; that was wrong and was removed. All
  repositories of this author on the subject (EdgeThresholdUniqueness, FKSEdgeThreshold, FKSProblem1, FKSProblem2, GraphDimension, Erdos1007, Erdos1007Dim5), all branches, were searched for a budget above C(d+2,2): no theorem above C(d+2,2); the branch lemmas of the blueprint of EdgeThresholdUniqueness are stated for b < C(d+2,2) + d − 4 (Case 2: d − 5). GraphDimension, Extremal/TenEdges.lean, settles d = 3 for at most 7 vertices and at most 10 edges.
- Alon–Kupavskii 2014, section 3: a graph with C(d+3,2) − 6 edges without a faithful realization, and the question whether there is a non-trivial example with fewer edges. Theorem 1 settles the same question for ordinary realizations only.
- The dimension of K_{d−3} ∨ K_{3,3}: Maehara 1988 (complete multipartite graphs), quoted in Noble's paper.

Searches (what they returned):
- ops/ghprior.sh 1007 (also with a phrase; repeated at the end): Shah's repositories, plby/lean-proofs, Jayyhk/erdos-lean, formal-conjectures (statement), copies of these. ops/status.py: solved. ops/mm.py: open for partials, 0 counted. ops/ztitle.py: nothing relevant. ops/ghtree.py: files of
  rjwalters/lean-genius that take the known values as axioms, and plby/lean-proofs.
- ops/prior.py and DataCite, about 25 queries on "graph dimension", "Euclidean dimension", "unit distance graph" with "number of edges", "distance graphs" with Kupavskii, "unit-distance representation", "faithful distance graph" (two of these timed out), "distance Ramsey", "embedding graphs in Euclidean space",
  "minimum number of edges" with "dimension": nothing beyond the papers above. Control queries found Frankl–Kupavskii–Swanepoel and Noble. OpenAlex answered 429 each time (daily budget used up).
- Citing papers (Crossref/OpenCitations): of Frankl–Kupavskii–Swanepoel 8, of Chaffee–Noble 2017 1, of House 3, of Alon–Kupavskii 17. By title none has an edge bound of this kind; the nearest is Madaras–Široczki, "Minimal graphs with respect to geometric distance realizability"
  (Discuss. Math. Graph Theory, 2021), which concerns graphs in the plane only (abstract, seen through a web search).
- Web, about 8 searches (last two: extremal graphs of dimension greater than d with K_{3,3} joined to a complete graph; stability and uniqueness for Frankl–Kupavskii–Swanepoel): nothing newer.
- arXiv itself was searched only through DataCite and the web.

Not checked: the journal version of Frankl–Kupavskii–Swanepoel and the thesis of N. Frankl (its host does not allow automated access; the abstract gives the threshold C(d+2,2)), the full texts of Chaffee–Noble, House and Maehara, MathSciNet, Google Scholar.

Programs: what went wrong on the way
- In the numerical control a placement of K_{3,3} with nearly coinciding points gave a small residual; the control now keeps non-adjacent points at distance at least 1/2.
- In a run with 1.2 million placements 12 random choices had two points closer than 10^{−5}; the program now repeats such a choice and counts it.
- The first text of section 4 treated a 4-cycle with an isolated vertex; the case never occurred in the runs, and it cannot, because of the minimum degree. Removed.

Weakest points: the method is that of Frankl, Kupavskii and Swanepoel, and Shah had already gone one edge beyond them; the new part is the longer case analysis and the placements of section 5. d = 3 of Theorem 1 is quoted, not proved.

Ideas not followed: C(d+3,2) − 5 edges and more (which further minimal graphs appear); the faithful version of Alon and Kupavskii.

Review before publication (28 December):
- An independent review rederived every step and found no error. With a program of its own (damped Gauss–Newton from many starts, lists made with its own geng) it confirmed the statements numerically: R^3 up to 9 edges, R^4 up to 15 edges, the sphere for d = 3 to 6 over all cores,
  and R^d for the graphs containing K_{d+1} or K_{d+2} − K_3 for d = 5, 6, 7. Its lists for d = 4, 5 agree with those in data/.
- Changes: wording and attribution only. The list is new for d ≥ 5 and known for d = 3, 4; what Shah's blueprint contains; Shah's result on ten edges; Noble's Theorem 2.3(v); the question of Alon and Kupavskii is about faithful realizations and is not answered; what the control with one more edge shows and does not show.
- Beyond the range, numerical evidence by the reviewer, not a claim: the list "contains K_{d+2} or K_{d−3} ∨ K_{3,3}" seems to stay complete for d = 3 up to 13 edges (the first further graph that the solver could not realize is the square of the 7-cycle, with 14 edges), for d = 4 at 16 edges, and for d = 5 at 23 and 24 edges among
  graphs containing K_6 or K_7 − K_3.
- Not checked by the review: the full texts of House, Chaffee–Noble and Maehara, the journal version of Frankl–Kupavskii–Swanepoel, MathSciNet, Google Scholar, OpenAlex.
- The longer run (logs/long_run.log) was repeated with the final version of the proof and of the programs; it ended with exit 0. Counts: lists 45, 962, 16346, 453692 for d = 3, 4, 5, 6 (the first three identical to data/); no violation of the case analysis; with one more edge violations for d = 3, 4, 5.
  d = 6: 453690 graphs placed in R^6 and 453677 on the sphere, 17 cases excluded by the theorem. Connected graphs with 1 to 15 edges, d = 4: 2471796 placed in R^4 (all but K_6 and K_{1,3,3}) and 2471497 on the sphere, 301 excluded there. No failure; a random choice had to be repeated 35 times because two points were too close.
