# A one-vertex relaxation that turned out too weak (numerical, model only)

Nothing here is a statement about the real game, and nothing here is proved.

**Idea.** Forget Maker's graph. Keep only the state of a single vertex: its level (Maker degree / q), the fraction nu of its pairs that random claims
would have left open, and the weighted number Y of its open pairs. Let Maker play it against *any* partner state that is already reachable, as often as he likes.
This gives Maker more than he has. So if Breaker survived this relaxation, he would survive the model behind it.

**Result (q^2/n = 2.01).** He does not survive it, in any version tried. S is the largest number of threats at an open pair, in units of q (S > 1: Maker wins).
"Short" means that Breaker had fewer free claims than his rule asks for.

| command | what Breaker may use | outcome |
|---|---|---|
| `./reach2 2.01 1 1 25 1 1 1 0 .05` | no credit for pairs that were closed earlier by threats | never short, S up to 1.126 |
| `./reach4 2.01 .3 .7 12 1 1 1 0 .05 1.6` | the same with a stricter cost | never short, S up to 1.236 |
| `./reach2 2.01 .3 1 10 1 1 1` | credit spent as soon as it is earned | short, S far above 1 |
| `./reach3 2.01 .3 1 8 1 1 1 0 .05 1.6` | the same, other accounting | short, S passes the stopping value 1.6 |
| `./reach4 2.01 .3 .7 12 1 .85 1 0 .05 1.6` | few random claims, credit only when needed | short, S passes 1.6 |

**Why.** The relaxation lets Maker reuse the same convenient partner without limit. In a real position each open pair is played at most once, and convenient
partners need many vertices of their own. A version that could work must limit how many partners of each kind exist. I have not found a tractable one.

`reach.cpp` to `reach3.cpp` are successive versions; `mk4.py` generates `reach4.cpp` from `reach3.cpp`. Compile with `g++ -O2`.
