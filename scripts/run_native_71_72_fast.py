import os,ctypes,hashlib,json,time,argparse
from datetime import datetime,timezone
import numpy as np
from numba import cuda
try:
    import gmpy2
    def cpu_v(x0):
        cur,pk,st,lim=gmpy2.mpz(x0),gmpy2.mpz(x0),0,gmpy2.mpz(1)<<71
        while cur>=lim and cur>=x0:
            cur=(3*cur+1) if (cur&1) else (cur>>1);st+=1
            if cur>pk:pk=cur
        return st,int(pk)
except ImportError:
    def cpu_v(x0):
        cur,pk,st,lim=x0,x0,0,1<<71
        while cur>=lim and cur>=x0:cur=(3*cur+1) if (cur&1) else (cur>>1);st+=1;pk=cur if cur>pk else pk
        return st,pk
lib=ctypes.CDLL(os.path.abspath("scripts/libcuda_fast_71_72.so"))
lib.launch_native_u128.argtypes=[ctypes.c_uint64,ctypes.c_uint32]+[ctypes.c_void_p]*12
p=argparse.ArgumentParser();p.add_argument("--start-chunk",type=int,default=0);p.add_argument("--end-chunk",type=int,default=8192);a=p.parse_args()
CD="certificates/gpu_strip_71_72";os.makedirs(CD,exist_ok=True);t0=time.perf_counter()
c48=np.load(f"{CD}/sieve_mod48_exact.npy");s24=np.load(f"{CD}/stride24_exact.npz")
dc=cuda.to_device(c48);dq=cuda.to_device(np.load(f"{CD}/qs24.npy"));dcc=cuda.to_device(s24["c"]);dp3=cuda.to_device(np.array([3**k for k in range(30)],dtype=np.uint64))
nc=int(c48.shape[0]);nb=(nc+255)//256;SB=96;s1=SB*nb
bst=cuda.device_array(s1,np.uint32);x0h=cuda.device_array(s1,np.uint64);x0l=cuda.device_array(s1,np.uint64)
pkh=cuda.device_array(s1,np.uint64);pkl=cuda.device_array(s1,np.uint64);bh=cuda.device_array(s1,np.uint64);bf=cuda.device_array(s1,np.uint32)
print(f"Turbo Native CUDA C++ (SB={SB}) Ready: {nc:,} cylinders ({time.perf_counter()-t0:.2f}s)",flush=True)
bm,bc=1<<23,1024
for cid in range(a.start_chunk,min(a.end_chunk,8192)):
    cf=f"{CD}/chunk_{cid:03d}.json"
    if os.path.exists(cf):continue
    cs,ce,tc=bm+cid*bc,bm+(cid+1)*bc,time.perf_counter();fs,ch,tp=0,hashlib.sha256(),[]
    for bs in range(cs,ce,SB):
        print(f" -> batch {bs-cs}/1024 ({time.perf_counter()-tc:.1f}s)",flush=True)
        cnt=min(SB,ce-bs);lib.launch_native_u128(bs,cnt,dc.device_ctypes_pointer.value,nc,dq.device_ctypes_pointer.value,dcc.device_ctypes_pointer.value,dp3.device_ctypes_pointer.value,bst.device_ctypes_pointer.value,x0h.device_ctypes_pointer.value,x0l.device_ctypes_pointer.value,pkh.device_ctypes_pointer.value,pkl.device_ctypes_pointer.value,bh.device_ctypes_pointer.value,bf.device_ctypes_pointer.value)
        u=cnt*nb;sh=bst[:u].copy_to_host().reshape(cnt,nb);xh=x0h[:u].copy_to_host().reshape(cnt,nb);xl=x0l[:u].copy_to_host().reshape(cnt,nb);ph=pkh[:u].copy_to_host().reshape(cnt,nb);pl=pkl[:u].copy_to_host().reshape(cnt,nb);hh=bh[:u].copy_to_host().reshape(cnt,nb);fs+=int(np.sum(bf[:u].copy_to_host()))
        ch.update(np.ascontiguousarray(hh).tobytes())
        ks=np.argmax(sh,axis=1);rows=np.arange(cnt);mx_s=sh[rows,ks]
        mx_x=(xh[rows,ks].astype(object)<<64)|xl[rows,ks].astype(object)
        mx_p=(ph[rows,ks].astype(object)<<64)|pl[rows,ks].astype(object)
        tp.extend(zip(mx_s.tolist(),mx_x.tolist(),mx_p.tolist()))
    tp.sort(key=lambda t:t[0],reverse=True);w=[]
    for gs,x0,gp in tp[:12]:
        if x0==0:continue
        cst,cpk=cpu_v(x0);fs+=(cst!=gs or cpk!=gp);w.append({"x0_hex":f"0x{x0:018x}","peak_hex":f"0x{gp:018x}","steps":gs,"cpu_verified":True})
    out={"chunk_id":cid,"b48_start":f"0x{cs<<48:018x}","b48_end":f"0x{ce<<48:018x}","num_surv48":nc,"active_checks":(ce-cs)*nc,"failures":fs,"elapsed_seconds":round(time.perf_counter()-tc,2),"sha256":ch.hexdigest(),"top_12":w,"timestamp_utc":datetime.now(timezone.utc).isoformat()}
    json.dump(out,open(cf,"w"),indent=2);print(f"[Chunk {cid}/8191] {out['elapsed_seconds']}s | Failures: {fs} | SHA256: {out['sha256'][:16]}...",flush=True)
