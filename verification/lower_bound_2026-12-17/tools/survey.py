import json,sys,glob,collections,os
root=sys.argv[1]
types=collections.Counter(); fields=collections.defaultdict(set); ex={}
topkeys=collections.Counter()
def walk(n,depth=0):
    if isinstance(n,dict):
        t=n.get('type')
        if t:
            types[t]+=1; fields[t]|=set(n.keys())
            if t not in ex: ex[t]=json.dumps(n)[:700]
        for k,v in n.items(): walk(v,depth+1)
    elif isinstance(n,list):
        for v in n: walk(v,depth+1)
for f in sorted(glob.glob(os.path.join(root,'trees','*.json'))):
    t=json.load(open(f)); topkeys.update(t.keys()); walk(t)
print(topkeys)
for t,c in types.items(): print(t,c,sorted(fields[t])); print('   ',ex[t])
