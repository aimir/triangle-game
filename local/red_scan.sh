# fixed Y, growing n
run(){ timeout 75 python3 red.py $1 $2 $5 $3 $4 11 1 ${6:-.05} 2>/dev/null | grep -v WARN | head -2 | cut -c1-260; }
for Y in ".0999 .1" ".999 1" "2.99 3" "9.99 10" "99 100"; do for n in 1 2 3 4 5 6; do run $n 1 $Y 14; done; done
