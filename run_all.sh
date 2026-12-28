#!/bin/sh
# Runs all checks; exits non-zero if one fails.  usage: PYTHON=python3 sh run_all.sh   (needs numpy, scipy, networkx; about 25 seconds)
cd "$(dirname "$0")" || exit 1
PY=${PYTHON:-python3}; mkdir -p logs; rm -f logs/lists_* logs/cases_* logs/control* logs/embed_*; rc=0
run() { log=$1; shift; "$PY" -O "$@" > logs/$log.log 2>&1; r=$?; cat logs/$log.log; echo "== $* : exit $r"; [ $r -eq 0 ] || rc=1; }
for d in 3 4 5; do
  run lists_$d check_embed.py lists $d data/c$d.g6
  run cases_$d check_cases.py $d data/c$d.g6
  run embed_cores_$d check_embed.py g6 data/c$d.g6 $d
done
for d in 3 4; do run control_cases_$d check_cases.py $d --over data/o$d.g6; done
run embed_small check_embed.py small --allpairs
run embed_random check_embed.py random 1 6000 --allpairs
run controls check_embed.py controls
[ $rc -eq 0 ] && echo "ALL CHECKS PASSED" || echo "SOME CHECK FAILED"
exit $rc
