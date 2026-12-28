#!/bin/bash
# one line per search output: starts, evaluations, largest value
cd "$(dirname "$0")"
for f in out/any_* out/special_* out/local_* out/dense_* out/ctrl_*; do
awk -v f=$f '{for(i=1;i<=NF;i++){if($i=="value"||$i=="best"){v=$(i+1)+0;if(v>1)w++;if(v>m)m=v} if($i=="evals")e=$(i+1)}} END{if(NR)printf "%-24s starts %2d  evals %5d  largest value %.4f  starts with value>1: %d\n",f,NR,e,m,w}' $f; done
echo "first batch (out/first_any.txt), per setting:"
awk '{b=$2;for(i=1;i<=NF;i++){if($i=="mu0")u=$(i+1);if($i=="M0"){M=$(i+1);sub(":","",M)}if($i=="seed")s=$(i+1);if($i=="value")v=$(i+1)+0;if($i=="evals")e=$(i+1)} k="beta "b" seed "s" mu0 "u" M0 "M;if(v>m[k])m[k]=v;E[k]=e;n[k]++} END{for(k in m)printf "  %s: starts %d evals %d largest %.4f\n",k,n[k],E[k],m[k]}' out/first_any.txt | sort
