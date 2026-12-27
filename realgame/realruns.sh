# frozen G setting: blk=5 lam=600 eps=.01 (chosen on star, seed 1); fresh seeds 11,12
for be in 2.1 2.2; do for mk in "mk=star" "mk=H h=.1 s=.2" "mk=H h=.3 s=.25" "mk=KL" "mk=KL k1=1 s=.5" "mk=steer" "mk=attack3 k1=1"; do for b in L U G; do for s in 11 12; do echo "$mk | $(timeout 300 ./realsim n=4000 beta=$be br=$b $mk seed=$s blk=5 lam=600 eps=.01 | tail -1)"; done; done; done; done
