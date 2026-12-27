import re,sys
def rd(f):
    R=[];cur=None
    for l in open(f):
        m=re.match(r"== beta (\S+) a0 (\S+) p (\S+) \(leftover of a plain star (\S+)\)",l)
        if m: cur=dict(b=m[1],a=m[2],p=m[3],star=float(m[4]),lo=[],two=[],host=[]);R.append(cur);continue
        m=re.search(r"CT (\S+): best S (\S+) .*at \.0005: (\S+)\)",l)
        if m: (cur['two'] if float(m[1])>0 else cur['lo']).append(max(float(m[2]),float(m[3])));continue
        m=re.search(r"mass (\S+) rule 1 .*best S (\S+)",l)
        if m: cur['host'].append(float(m[2]))
    return R
print("| q^2/n | reserve | leftover, best of 5 searches (plain star) | two-sided S | host plan S | simple rule, host plan S |\n|---|---|---|---|---|---|")
for f in sys.argv[1:]:
    for r in rd(f):
        if not (len(r['lo'])==5 and r['two'] and r['host']): print("incomplete",r['b'],r['a'],len(r['lo']),file=sys.stderr);continue
        name=f"{r['a']}(1-X)" if r['p']=='1' else f"tabulated, {r['a']}"
        print(f"| {r['b']} | {name} | {max(r['lo']):+.4f} ({r['star']:+.4f}) | {max(r['two']):.2f} | {max(r['host']):.2f} | {'1.30 to 1.40' if r['b']=='2.0005' else ''} |")
