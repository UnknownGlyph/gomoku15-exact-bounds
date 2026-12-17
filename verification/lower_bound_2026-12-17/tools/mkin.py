import json,sys,random
src,n,budget,wb=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
rows=[json.loads(l) for l in open(src)]
random.seed(int(sys.argv[5]) if len(sys.argv)>5 else 1)
sel=rows if n<=0 or n>=len(rows) else random.sample(rows,n)
for i,r in enumerate(sel):
    print(f"{rows.index(r) if n>0 else i} {r['turn']} {r['rem']} {budget} {wb} {','.join(r['b'])} {','.join(r['w']) or '-'}")
