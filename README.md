# Unit distance graphs with few edges and dimension greater than d (on Erdős Problem 1007)

Problem 1007 asks for the least number of edges of a graph of dimension 4, that is, a graph that cannot be drawn in R^3 with all edges of length 1. House (2013) answered it: 9, only K_{3,3}.
Frankl, Kupavskii and Swanepoel (2020) showed for d ≥ 4 that every graph with fewer than C(d+2,2) edges can be drawn in R^d; K_{d+2} shows that this is sharp. Chaffee and Noble (d = 4, 5) and D. Shah (Lean proof, 2026, d ≥ 6) found all
graphs with C(d+2,2) edges that cannot.

Here: for every d ≥ 3, a graph with at most C(d+3,2) − 6 edges cannot be drawn in R^d if and only if it contains K_{d+2} or it is K_{d+3} minus two disjoint triangles (with isolated vertices). The second graph has exactly C(d+3,2) − 6 edges.
For d ≥ 5 the next obstruction after K_{d+2} appears exactly at that number of edges, and it is unique (up to isolated vertices). For d = 3 and 4 the list was known; it is new for d ≥ 5. There is a corresponding theorem for the sphere of radius 1/√2.

- `PROOF.md` – statements and complete proofs (by hand; d = 3 is House's theorem); section 7 says what the programs check.
- `check_cases.py` – the case analysis of the proof, over all relevant graphs for d = 3, 4, 5, with controls; `data/` holds the lists of graphs.
- `embed.py`, `check_embed.py` – the proof as an algorithm that computes coordinates, and a check of every result from the edge list, with controls.
- `run_all.sh` – runs everything (Python 3 with numpy, scipy, networkx; about 25 seconds). `run_long.sh` – makes the lists again with geng and does the longer run of `logs/long_run.log` (about 40 minutes with three processes; d = 6, 453692 graphs, and all 2471798 connected graphs with 1 to 15 edges for d = 4 and, in the smaller range that applies there, d = 3; no failure).

## Use of AI
Claude Opus 5.6 in Claude Code wrote the proof, the code and the text at the request of Daniel Seijo. No human mathematician has checked it.
