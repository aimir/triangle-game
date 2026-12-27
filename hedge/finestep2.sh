export BS=1 CAP=1e9 STEP=.002
for p in 4 1; do PLAN=$p ./search_d 2.0005 1 .4 4 8 1e-4 10$p 300 1 0 0 2 | cut -c1-300; done
