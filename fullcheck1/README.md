Referee report on `paper/sqrt2.pdf` and a third program for its computer step (written from the text of the paper only).

    python3 fullcheck1/tree.py pairrule/s1cert_all.txt boxes.txt
    g++ -O2 -o check3 fullcheck1/check3.cpp && ./check3 0 99 < boxes.txt

`tree.py` walks the quadtree and checks the cover, `check3.cpp` checks the 99 squares in long double (about 90 seconds). "bad 0" means that all are confirmed.
