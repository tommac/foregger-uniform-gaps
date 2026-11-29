#!/bin/bash
# Reproduces theta_checks-output.txt: the exact checks and the certified lower bounds of
# Lemma 10. Needs python3 and a C compiler; a few seconds.
set -euo pipefail
cd "$(dirname "$0")"
W=$(mktemp -d)
cc -O2 -o "$W/certify_faces" certify_faces.c
echo '$ python3 theta_checks.py thetas.jsonl'
python3 theta_checks.py "$W/thetas.jsonl" | sed "s#$W/##g"
echo
echo '$ python3 prepare_faces.py thetas.jsonl thetas_faces.txt'
python3 prepare_faces.py "$W/thetas.jsonl" "$W/thetas_faces.txt"
# one face per file: theta_0..3 = Theta(3,3,5), Theta(3,3,7), Theta(3,5,5), Theta(3,3,9)
python3 - "$W" <<'PY'
import sys
W = sys.argv[1]
L = open(W + "/thetas_faces.txt").read().split("\n")
i, k = 1, 0
while i < len(L) and L[i].strip():
    h = L[i].split()
    m, nm = int(h[2]), int(h[5])
    open(f"{W}/theta_{k}.txt", "w").write("1\n" + "\n".join(L[i:i + 1 + m + nm]) + "\n")
    i += 1 + m + nm
    k += 1
PY
run() { echo; echo "\$ ./certify_faces $1 $2 $3   # $4"; "$W/certify_faces" "$W/$1" "$2" "$3" | sed 's/ cpu=.*//'; }
run theta_0.txt 122724 100000 "rho(Theta(3,3,5)) >= 1.22724"
run theta_1.txt 124654 100000 "rho(Theta(3,3,7)) >= 1.24654"
run theta_2.txt 8192 6561     "rho(Theta(3,5,5)) >= 8192/6561"
run theta_3.txt 8192 6561     "rho(Theta(3,3,9)) >= 8192/6561"
rm -rf "$W"
