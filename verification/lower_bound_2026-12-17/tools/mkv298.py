# usage: python3 -I mkv298.py facts.jsonl N seed cap out_prefix
# writes out_prefix.in (v298 --batch-superset input) and out_prefix.meta (claimed states, ctx)
import json, random, sys
src, n, seed, cap, pre = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
facts = [json.loads(l) for l in open(src)]
random.seed(seed)
pick = random.sample(range(len(facts)), min(n, len(facts)))
with open(pre + '.in', 'w') as fi, open(pre + '.meta', 'w') as fm:
    for i in pick:
        f = facts[i]
        fi.write('%d %d %d B:%s W:%s\n' % (f['rem'], cap, f['turn'], ','.join(f['b']), ','.join(f['w']) or ''))
        fm.write('%d %s %s\n' % (i, f.get('states'), f.get('ctx')))
print(len(pick), 'of', len(facts))
