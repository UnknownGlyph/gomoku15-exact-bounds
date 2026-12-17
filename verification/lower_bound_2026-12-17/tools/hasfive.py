# usage: python3 -I hasfive.py gen.txt v298.txt -> recount excluding boards that already contain a five
import sys
def five(S):
    for (x,y) in S:
        for dx,dy in ((1,0),(0,1),(1,1),(1,-1)):
            if all(((x+k*dx),(y+k*dy)) in S for k in range(5)): return True
    return False
n=bad=badT=skip=tw=0
for g,r in zip(open(sys.argv[1]),open(sys.argv[2])):
    t,h,turn,B,W=g.split()
    pt=lambda s:(ord(s[0])-65,int(s[1:])-1)
    Bs={pt(s) for s in B[2:].split(',') if s}; Ws={pt(s) for s in W[2:].split(',') if s}
    if five(Bs) or five(Ws): skip+=1; continue
    a=r.split('answer=')[1].split()[0]; n+=1; tw+= t=='1'
    if a=='FALSE' and t=='1': bad+=1; print('UNSOUND', g[:20])
    if a=='TRUE' and t=='0': badT+=1; print('WRONG_TRUE', g[:20])
print(sys.argv[1],'valid',n,'skipped_with_five',skip,'black_wins',tw,'unsound_FALSE',bad,'wrong_TRUE',badT)
