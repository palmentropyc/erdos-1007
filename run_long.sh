#!/bin/sh
# Regenerates the lists in data/ with geng (nauty) and does the longer run whose output is logs/long_run.log (about 40 minutes with three processes).
# usage: PYTHON=python3 GENG=geng sh run_long.sh OUTPUTDIR
cd "$(dirname "$0")" || exit 1
PY=${PYTHON:-python3}; G=${GENG:-geng}; O=${1:?output directory}; mkdir -p "$O"; rc=0
# lists D MINEDGES MAXEDGES LARGEST-N NAME: all graphs with minimum degree >= D-1 and at least D vertices
lists() { d=$1; n=$d; : > "$O/$5.g6"; while [ $n -le $4 ]; do m=$((n*(n-1)/2)); [ $m -gt $3 ] && m=$3; [ $m -ge $2 ] && "$G" -q -d$((d-1)) $n $2:$m >> "$O/$5.g6"; n=$((n+1)); done; }
lists 3 0 8 8 c3; lists 4 0 15 10 c4; lists 5 0 22 11 c5; lists 6 0 30 12 c6; lists 3 9 9 9 o3; lists 4 16 16 10 o4; lists 5 23 23 11 o5
: > "$O/conn15.g6"; e=1; while [ $e -le 15 ]; do n=2; while [ $n -le $((e+1)) ]; do [ $((n*(n-1)/2)) -ge $e ] && "$G" -q -c $n $e:$e >> "$O/conn15.g6"; n=$((n+1)); done; e=$((e+1)); done
wc -l "$O"/*.g6
for d in 3 4 5 6; do "$PY" -O check_cases.py $d "$O/c$d.g6" || rc=1; done
for d in 3 4 5; do "$PY" -O check_cases.py $d --over "$O/o$d.g6" || rc=1; "$PY" -O check_embed.py g6 "$O/c$d.g6" $d --allpairs || rc=1; done
part() { awk -v k=$2 'NR%3==k' "$O/$1.g6" > "$O/$1_$2.g6"; "$PY" -O check_embed.py g6 "$O/$1_$2.g6" $3 > "$O/$1_$3_$2.log" 2>&1; echo $? > "$O/$1_$3_$2.exit"; }
three() { for k in 0 1 2; do part $1 $k $2 & done; wait; for k in 0 1 2; do cat "$O/$1_$2_$k.log"; [ "$(cat "$O/$1_$2_$k.exit")" = 0 ] || rc=1; done; }
three c6 6; three conn15 4; three conn15 3
echo "exit $rc"; exit $rc
