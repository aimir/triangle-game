# rule 1n in the real game (no cleaning at all: eps=0, mclean=9) and the two-star schedule that beats 1c in P (1c: mclean=.95 eps=.01)
G="br=G blk=5 lam=600"
for mk in "mk=twostar"; do for be in 2.03 2.1; do for s in 11 12; do for b in "br=L eps=0" "$G eps=.01 mclean=.95" "$G eps=0 mclean=9"; do echo "$mk $b | $(timeout 200 ./realsim n=4000 beta=$be $mk seed=$s $b | tail -1)"; done; done; done; done
for mk in "mk=star" "mk=H h=.1 s=.2" "mk=steer" "mk=attack3 k1=1"; do for s in 11 12; do echo "$mk 1n | $(timeout 200 ./realsim n=4000 beta=2.1 $mk seed=$s $G eps=0 mclean=9 | tail -1)"; done; done
