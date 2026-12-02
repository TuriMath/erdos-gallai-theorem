import itertools, sys
def EG(d):
    n=len(d)
    if sum(d)%2: return False
    for k in range(1,n+1):
        if sum(d[:k])>k*(k-1)+sum(min(x,k) for x in d[k:]): return False
    return True
def sorted_seqs(n,mx):
    def rec(pre,m,left):
        if left==0: yield tuple(pre); return
        for x in range(m,-1,-1):
            yield from rec(pre+[x],x,left-1)
    return rec([],mx,n)
def realizations(d):
    n=len(d); pairs=list(itertools.combinations(range(n),2))
    res=[]
    def rec(i,deg,edges):
        if i==len(pairs):
            if tuple(deg)==tuple(d): res.append(set(edges))
            return
        a,b=pairs[i]
        # prune
        rec(i+1,deg,edges)
        if deg[a]<d[a] and deg[b]<d[b]:
            deg[a]+=1;deg[b]+=1;edges.append((a,b))
            rec(i+1,deg,edges)
            edges.pop();deg[a]-=1;deg[b]-=1
    rec(0,[0]*n,[])
    return res
bad=0;cnt=0
for n in range(2,7):
  for d in sorted_seqs(n,n-1):
    if not EG(d) or d[-1]==0: continue
    if d[0]==d[-1]: t=n-2
    else:
        t=next(i for i in range(n-1) if d[i]>d[i+1])
    dp=list(d); dp[t]-=1; dp[-1]-=1
    cnt+=1
    if not EG(tuple(dp)) : print("EGfail",d,t); bad+=1; continue
    # drop zero? keep zeros (isolated vertices fine)
    R=realizations(dp)
    if not any((t,n-1) not in r for r in R): print("adjfail",d,t,dp); bad+=1
print(cnt,bad)
