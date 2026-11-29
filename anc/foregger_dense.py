#!/usr/bin/env python3
from __future__ import annotations

import argparse
import dataclasses
from functools import lru_cache
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import struct
import time
from collections import Counter

import numpy as np


# ---------- support predicates ----------

def edge_list(support: np.ndarray) -> list[tuple[int,int]]:
    return [(int(i),int(j)) for i,j in zip(*np.nonzero(support))]

def perfect_matching_columns(support: np.ndarray) -> list[int] | None:
    support=np.asarray(support,dtype=np.uint8); n=support.shape[0]
    match=[-1]*n
    def augment(r:int, seen:set[int])->bool:
        for c0 in np.flatnonzero(support[r]):
            c=int(c0)
            if c in seen: continue
            seen.add(c)
            if match[c]==-1 or augment(match[c],seen):
                match[c]=r; return True
        return False
    for r in range(n):
        if not augment(r,set()): return None
    out=[-1]*n
    for c,r in enumerate(match):
        if r<0: return None
        out[r]=c
    return out

def strongly_connected_components(adj:list[list[int]])->list[int]:
    idx=0; stack=[]; on=set(); indices=[-1]*len(adj); low=[0]*len(adj); comp=[-1]*len(adj); cc=0
    def visit(v:int):
        nonlocal idx,cc
        indices[v]=low[v]=idx; idx+=1; stack.append(v); on.add(v)
        for w in adj[v]:
            if indices[w]<0:
                visit(w); low[v]=min(low[v],low[w])
            elif w in on: low[v]=min(low[v],indices[w])
        if low[v]==indices[v]:
            while True:
                x=stack.pop(); on.remove(x); comp[x]=cc
                if x==v: break
            cc+=1
    for v in range(len(adj)):
        if indices[v]<0: visit(v)
    return comp

def support_connected(support:np.ndarray)->bool:
    n=support.shape[0]
    seen={0}; st=[0]
    while st:
        v=st.pop()
        if v<n:
            ns=(n+int(c) for c in np.flatnonzero(support[v]))
        else:
            c=v-n; ns=(int(r) for r in np.flatnonzero(support[:,c]))
        for w in ns:
            if w not in seen: seen.add(w); st.append(w)
    return len(seen)==2*n

def is_fully_indecomposable_support(support:np.ndarray)->bool:
    support=np.asarray(support,dtype=np.uint8); n=support.shape[0]
    if support.shape!=(n,n): return False
    if n==1: return bool(support[0,0])
    if np.any(support.sum(0)<2) or np.any(support.sum(1)<2): return False
    if not support_connected(support): return False
    matching=perfect_matching_columns(support)
    if matching is None: return False
    adj=[[] for _ in range(2*n)]
    for i,j in edge_list(support):
        if matching[i]==j: adj[n+j].append(i)
        else: adj[i].append(n+j)
    comp=strongly_connected_components(adj)
    for i,j in edge_list(support):
        if matching[i]!=j and comp[i]!=comp[n+j]: return False
    return True

def is_nearly_decomposable_support(support:np.ndarray)->bool:
    if not is_fully_indecomposable_support(support): return False
    for i,j in zip(*np.nonzero(support)):
        b=support.copy(); b[i,j]=0
        if is_fully_indecomposable_support(b): return False
    return True

# ---------- core enumeration ----------
@dataclasses.dataclass(frozen=True)
class CoreShape:
    colors: tuple[str,...]
    multiplicities: tuple[tuple[int,...],...]
    def degrees(self): return tuple(sum(r) for r in self.multiplicities)

@lru_cache(maxsize=None)
def permutations_of_size(n:int): return tuple(itertools.permutations(range(n)))

def bounded_compositions(total:int, capacities:tuple[int,...]):
    if not capacities:
        if total==0: yield ()
        return
    cap=capacities[0]; rest=sum(capacities[1:])
    for x in range(max(0,total-rest), min(cap,total)+1):
        for tail in bounded_compositions(total-x,capacities[1:]): yield (x,)+tail

def bipartite_matrices_with_margins(row_margins:tuple[int,...], col_margins:tuple[int,...]):
    if sum(row_margins)!=sum(col_margins): return
    rows=[]; rem=list(col_margins)
    def search(r:int):
        if r==len(row_margins):
            if all(x==0 for x in rem): yield tuple(rows)
            return
        for composition in bounded_compositions(row_margins[r],tuple(rem)):
            for c,x in enumerate(composition): rem[c]-=x
            rows.append(composition); yield from search(r+1); rows.pop()
            for c,x in enumerate(composition): rem[c]+=x
    yield from search(0)

def side_degree_sequences(count:int, excess:int):
    def comps(total,parts,minv=1):
        if parts==1:
            if total>=minv: yield (total,)
            return
        for x in range(minv,total-minv*(parts-1)+1):
            for t in comps(total-x,parts-1,minv): yield (x,)+t
    seen=set()
    for xs in comps(excess,count):
        d=tuple(sorted((x+2 for x in xs),reverse=True))
        if d not in seen: seen.add(d); yield d

@lru_cache(maxsize=None)
def side_multigraphs_with_degree_caps(caps:tuple[int,...]):
    n=len(caps); pairs=tuple((i,j) for i in range(n) for j in range(i+1,n))
    mat=[[0]*n for _ in range(n)]; rem=list(caps); out=[]
    def search(k:int):
        if k==len(pairs):
            deg=tuple(c-r for c,r in zip(caps,rem)); out.append((deg,tuple(tuple(row) for row in mat))); return
        u,v=pairs[k]
        for m in range(min(rem[u],rem[v])+1):
            mat[u][v]=mat[v][u]=m; rem[u]-=m; rem[v]-=m
            search(k+1)
            rem[u]+=m; rem[v]+=m; mat[u][v]=mat[v][u]=0
    search(0); return tuple(out)

@lru_cache(maxsize=None)
def canonical_side_multigraphs_with_degree_caps(caps:tuple[int,...]):
    records={}
    for deg,mat in side_multigraphs_with_degree_caps(caps):
        if len(set(caps))==1:
            groups=[tuple(v for v,d in enumerate(deg) if d==val) for val in sorted(set(deg),reverse=True)]
            best=None
            for gps in itertools.product(*(itertools.permutations(g) for g in groups)):
                p=tuple(v for g in gps for v in g)
                cand=tuple(mat[p[i]][p[j]] for i in range(len(p)) for j in range(i))
                if best is None or cand<best: best=cand
            key=(tuple(sorted(deg,reverse=True)),best)
        else:
            key=side_canonical_data(mat)[0]
        records.setdefault(key,(deg,mat))
    return tuple(records[k] for k in sorted(records))

@lru_cache(maxsize=None)
def cap_preserving_side_multigraphs_with_degree_caps(caps:tuple[int,...]):
    groups=[]; seen=set()
    for cap in caps:
        if cap not in seen:
            seen.add(cap); groups.append(tuple(i for i,x in enumerate(caps) if x==cap))
    records={}
    for deg,mat in side_multigraphs_with_degree_caps(caps):
        best=None
        for gps in itertools.product(*(itertools.permutations(g) for g in groups)):
            pl=list(range(len(caps)))
            for g,gp in zip(groups,gps):
                for pos,v in zip(g,gp): pl[pos]=v
            p=tuple(pl)
            cand=(tuple(deg[v] for v in p),tuple(mat[p[i]][p[j]] for i in range(len(p)) for j in range(i)))
            if best is None or cand<best: best=cand
        records.setdefault(best,(deg,mat))
    return tuple(records[k] for k in sorted(records))

@lru_cache(maxsize=None)
def side_canonical_data(mat:tuple[tuple[int,...],...]):
    n=len(mat); best=None; perms=[]
    for p in permutations_of_size(n):
        items=[]; pos=0
        for i in range(n):
            for j in range(i):
                m=mat[p[i]][p[j]]
                if m: items.append((pos,m))
                pos+=1
        part=tuple(items)
        if best is None or part<best: best=part; perms=[p]
        elif part==best: perms.append(p)
    return best,tuple(perms)

def cross_matrix_numeric_key(mat,row_perms,col_perms):
    nr=len(mat); all_rows=len(row_perms)==math.factorial(nr); best=None
    for cp in col_perms:
        rows=tuple(tuple(mat[r][c] for c in cp) for r in range(nr))
        if all_rows:
            cand=tuple(sorted(rows))
            if best is None or cand<best: best=cand
        else:
            for rp in row_perms:
                cand=tuple(rows[r] for r in rp)
                if best is None or cand<best: best=cand
    return best

def side_decomposed_numeric_key(rr,rc,cc):
    rp,rperms=side_canonical_data(rr); cp,cperms=side_canonical_data(cc)
    return (len(rr),len(cc),rp,cp,cross_matrix_numeric_key(rc,rperms,cperms))

def connected_multigraph(m):
    n=len(m); seen={0}; st=[0]
    while st:
        v=st.pop()
        for w,x in enumerate(m[v]):
            if x and w not in seen: seen.add(w); st.append(w)
    return len(seen)==n

def core_shape_from_side_parts(nr,nc,rr,rc,cc):
    n=nr+nc; m=[[0]*n for _ in range(n)]
    for i in range(nr):
        for j in range(nr): m[i][j]=rr[i][j]
    for i in range(nc):
        for j in range(nc): m[nr+i][nr+j]=cc[i][j]
    for i in range(nr):
        for j in range(nc): m[i][nr+j]=m[nr+j][i]=rc[i][j]
    return CoreShape(tuple(['R']*nr+['C']*nc),tuple(tuple(r) for r in m))

def enumerate_core_shapes(excess,nr,nc):
    seen=set(); count=0
    for rd in side_degree_sequences(nr,excess):
        rgraphs=(canonical_side_multigraphs_with_degree_caps(rd) if len(set(rd))==1 else cap_preserving_side_multigraphs_with_degree_caps(rd))
        for cd in side_degree_sequences(nc,excess):
            cgraphs=(canonical_side_multigraphs_with_degree_caps(cd) if len(set(cd))==1 else cap_preserving_side_multigraphs_with_degree_caps(cd))
            byedges={}
            for cdeg,cc in cgraphs: byedges.setdefault(sum(cdeg)//2,[]).append((cdeg,cc))
            for rdeg,rr in rgraphs:
                rr_edges=sum(rdeg)//2; row_cross=tuple(t-s for t,s in zip(rd,rdeg)); req=rr_edges+nc-nr
                for cdeg,cc in byedges.get(req,()):
                    col_cross=tuple(t-s for t,s in zip(cd,cdeg))
                    if sum(row_cross)!=sum(col_cross): continue
                    for rc in bipartite_matrices_with_margins(row_cross,col_cross):
                        shape=core_shape_from_side_parts(nr,nc,rr,rc,cc)
                        if not connected_multigraph(shape.multiplicities): continue
                        key=side_decomposed_numeric_key(rr,rc,cc)
                        if key in seen: continue
                        seen.add(key); count+=1; yield shape

# ---------- expansion and floor vectors ----------
def core_shape_edge_instances(shape):
    out=[]
    for i in range(len(shape.colors)):
        for j in range(i):
            out.extend([(j,i)]*shape.multiplicities[i][j])
    return out

def support_from_core_shape(shape,path_lengths):
    core=core_shape_edge_instances(shape)
    row_index={}; col_index={}; rows=cols=0
    for v,color in enumerate(shape.colors):
        if color=='R': row_index[v]=rows; rows+=1
        else: col_index[v]=cols; cols+=1
    pending=[]
    for (u,v),length in zip(core,path_lengths):
        cu,cv=shape.colors[u],shape.colors[v]
        if cu!=cv:
            rv=u if cu=='R' else v; cvx=v if cu=='R' else u
            sr=row_index[rv]; ec=col_index[cvx]; param=(length-1)//2
            if param==0: pending.append((sr,ec)); continue
            prev=sr
            for _ in range(param):
                nc=cols; cols+=1; nr=rows; rows+=1
                pending.append((prev,nc)); pending.append((nr,nc)); prev=nr
            pending.append((prev,ec))
        elif cu=='R':
            sr=row_index[u]; er=row_index[v]; param=length//2; prev=sr
            for step in range(param):
                nc=cols; cols+=1; pending.append((prev,nc))
                if step==param-1: pending.append((er,nc))
                else:
                    nr=rows; rows+=1; pending.append((nr,nc)); prev=nr
        else:
            sc=col_index[u]; ec=col_index[v]; param=length//2; prev=sc
            for step in range(param):
                nr=rows; rows+=1; pending.append((nr,prev))
                if step==param-1: pending.append((nr,ec))
                else:
                    nc=cols; cols+=1; pending.append((nr,nc)); prev=nc
    if rows!=cols: raise RuntimeError((rows,cols))
    s=np.zeros((rows,cols),dtype=np.uint8)
    for r,c in pending:
        if s[r,c]: raise ValueError('duplicate edge')
        s[r,c]=1
    return s

def subdivision_minimal_lengths(shape):
    edges=core_shape_edge_instances(shape); groups={}; base=[2]*len(edges)
    for idx,(u,v) in enumerate(edges):
        if shape.colors[u]==shape.colors[v]: continue
        groups.setdefault((u,v),[]).append(idx); base[idx]=3
    ordered=tuple(groups[k] for k in sorted(groups))
    if not ordered: return []
    canon=list(base)
    for g in ordered: canon[g[0]]=1
    support=support_from_core_shape(shape,tuple(canon))
    if not is_fully_indecomposable_support(support): return []
    rmap={v:i for i,v in enumerate(v for v,c in enumerate(shape.colors) if c=='R')}
    cmap={v:i for i,v in enumerate(v for v,c in enumerate(shape.colors) if c=='C')}
    removable=set()
    for key,g in groups.items():
        u,v=edges[g[0]]; rv=u if shape.colors[u]=='R' else v; cv=v if shape.colors[u]=='R' else u
        b=support.copy(); b[rmap[rv],cmap[cv]]=0
        if is_fully_indecomposable_support(b): removable.add(key)
    choices=tuple((None,) if k in removable else tuple(groups[k]) for k in sorted(groups))
    out=[]
    for directs in itertools.product(*choices):
        lens=list(base)
        for idx in directs:
            if idx is not None: lens[idx]=1
        out.append(tuple(lens))
    if out and not is_nearly_decomposable_support(support_from_core_shape(shape,out[0])):
        raise AssertionError('floor reduction failed')
    return out

# ---------- affine forms and matchings ----------
def support_edge_forms(support):
    edges=edge_list(support); n=support.shape[0]
    rows=[]; rhs=[]
    for r in range(n): rows.append([Fraction(1) if e[0]==r else Fraction(0) for e in edges]); rhs.append(Fraction(1))
    for c in range(n-1): rows.append([Fraction(1) if e[1]==c else Fraction(0) for e in edges]); rhs.append(Fraction(1))
    R=len(rows); E=len(edges); aug=[rows[i]+[rhs[i]] for i in range(R)]; piv=[]; ar=0
    for c in range(E):
        pr=next((r for r in range(ar,R) if aug[r][c]),None)
        if pr is None: continue
        aug[ar],aug[pr]=aug[pr],aug[ar]; p=aug[ar][c]; aug[ar]=[x/p for x in aug[ar]]
        for r in range(R):
            if r==ar or not aug[r][c]: continue
            f=aug[r][c]; aug[r]=[aug[r][k]-f*aug[ar][k] for k in range(E+1)]
        piv.append(c); ar+=1
        if ar==R: break
    free=tuple(c for c in range(E) if c not in piv); forms=[None]*E
    for vi,ei in enumerate(free):
        coeff=[Fraction(0)]*len(free); coeff[vi]=1; forms[ei]=(Fraction(0),*coeff)
    for r,ei in enumerate(piv): forms[ei]=(aug[r][E],*[-aug[r][fi] for fi in free])
    return edges,tuple(forms),free

def support_perfect_matchings(support,edges):
    byrow=[[i for i,e in enumerate(edges) if e[0]==r] for r in range(support.shape[0])]; out=[]
    def search(r,used,cur):
        if r==support.shape[0]: out.append(tuple(cur)); return
        for ei in byrow[r]:
            c=edges[ei][1]
            if c in used: continue
            used.add(c); cur.append(ei); search(r+1,used,cur); cur.pop(); used.remove(c)
    search(0,set(),[]); return tuple(out)

# ---------- main enumeration/export ----------
def enumerate_and_export(nr:int,nc:int,outdir:Path):
    outdir.mkdir(parents=True,exist_ok=True)
    meta_path=outdir/f'excess6_{nr}_{nc}_floors.jsonl'; bin_path=outdir/f'excess6_{nr}_{nc}.bin'; summary_path=outdir/f'excess6_{nr}_{nc}_summary.json'
    started=time.monotonic(); core_count=face_count=0; orders=Counter(); matchhist=Counter(); dimhist=Counter(); maxmatch=0
    with meta_path.open('w') as meta, bin_path.open('wb+') as bout:
        bout.write(b'FGC1'); bout.write(struct.pack('<I',0))
        for shape in enumerate_core_shapes(6,nr,nc):
            core_count+=1
            for lengths in subdivision_minimal_lengths(shape):
                support=support_from_core_shape(shape,lengths)
                edges,forms,free=support_edge_forms(support); matchings=support_perfect_matchings(support,edges)
                n=support.shape[0]; d=len(free); m=len(matchings)
                if d!=7: raise AssertionError(('dimension',d))
                ints=[]
                for form in forms:
                    for v in form:
                        if v.denominator!=1 or not -128<=v.numerator<=127: raise AssertionError(('form',v))
                        ints.append(int(v))
                entries=[ei for pm in matchings for ei in pm]
                bout.write(struct.pack('<BBBBH',n,len(edges),d,0,m)); bout.write(struct.pack(f'<{len(ints)}b',*ints)); bout.write(bytes(entries))
                payload={'index':face_count,'lengths':lengths,'support_rows':[''.join(map(str,map(int,row))) for row in support], 'order':n,'edges':len(edges),'dimension':d,'matchings':m}
                meta.write(json.dumps(payload,separators=(',',':'))+'\n')
                face_count+=1; orders[n]+=1; matchhist[m]+=1; dimhist[d]+=1; maxmatch=max(maxmatch,m)
            if core_count%10000==0:
                print(f'progress cores={core_count} faces={face_count} sec={time.monotonic()-started:.1f}',flush=True)
        bout.seek(4); bout.write(struct.pack('<I',face_count))
    summary={'profile':[nr,nc],'cores':core_count,'faces':face_count,'orders':dict(sorted(orders.items())),'matchings':dict(sorted(matchhist.items())),'dimensions':dict(sorted(dimhist.items())),'max_matching_count':maxmatch,'seconds':time.monotonic()-started,'metadata':str(meta_path),'binary':str(bin_path)}
    summary_path.write_text(json.dumps(summary,indent=2,sort_keys=True))
    print(json.dumps(summary,indent=2,sort_keys=True)); return summary

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--rows',type=int,required=True); ap.add_argument('--cols',type=int,required=True); ap.add_argument('--outdir',type=Path,required=True)
    a=ap.parse_args(); enumerate_and_export(a.rows,a.cols,a.outdir)
if __name__=='__main__': main()
