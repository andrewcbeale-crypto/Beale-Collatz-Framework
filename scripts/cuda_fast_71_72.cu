#include <cuda_runtime.h>
#include <stdint.h>
extern "C" {
__global__ void __launch_bounds__(256, 4) verify_native_u128_kernel(uint64_t b48_start,uint32_t b48_count,const uint64_t* __restrict__ cyls48,uint64_t n_cyl,const uint16_t* __restrict__ qs_tab,const uint64_t* __restrict__ c_tab,const uint64_t* __restrict__ p3_tab,uint32_t* out_max_st,uint64_t* out_max_x0_hi,uint64_t* out_max_x0_lo,uint64_t* out_max_pk_hi,uint64_t* out_max_pk_lo,uint64_t* out_hash,uint32_t* out_fail){
  __shared__ uint32_t sm_st[256],sm_fail[256];__shared__ uint64_t sm_x0_hi[256],sm_x0_lo[256],sm_pk_hi[256],sm_pk_lo[256],sm_hash[256];
  uint32_t tx=threadIdx.x;uint64_t bx=blockIdx.x,tid=bx*256ULL+(uint64_t)tx,n_blk=gridDim.x;
  bool has_work=(tid<n_cyl);uint64_t r=has_work?__ldg(&cyls48[tid]):0ULL;
  for(uint32_t idx=0;idx<b48_count;++idx){
    uint64_t b48_val=b48_start+(uint64_t)idx;uint32_t my_st=0,my_fail=0;uint64_t my_x0_hi=0,my_x0_lo=0,my_pk_hi=0,my_pk_lo=0,my_hash=0;
    if(has_work){
      __uint128_t x0=((__uint128_t)b48_val<<48)|(__uint128_t)r,cur=x0,pk=x0;uint32_t steps=0;
      __uint128_t fast_thresh=x0+(((__uint128_t)1)<<64);const __uint128_t limit71=((__uint128_t)1)<<71;
      while(cur>fast_thresh){if(steps>=15000U){my_fail=1U;break;}uint32_t low24=(uint32_t)(cur&0xFFFFFFULL);uint16_t qs=__ldg(&qs_tab[low24]);cur=(uint64_t)(cur>>24)*(__uint128_t)__ldg(&p3_tab[qs>>8])+(__uint128_t)__ldg(&c_tab[low24]);steps+=(uint32_t)(qs&0xFFU);if(cur>pk)pk=cur;}
      while(cur>=limit71&&cur>=x0){if(steps>=15000U){my_fail=1U;break;}cur=((uint64_t)cur&1ULL)?(cur*3U+1U):(cur>>1);steps+=1U;if(cur>pk)pk=cur;}
      my_st=steps;my_x0_hi=(uint64_t)(x0>>64);my_x0_lo=(uint64_t)x0;my_pk_hi=(uint64_t)(pk>>64);my_pk_lo=(uint64_t)pk;my_hash=((uint64_t)steps*0x9E3779B97F4A7C15ULL)^my_pk_lo^(my_pk_hi<<13)^tid;
    }
    sm_st[tx]=my_st;sm_x0_hi[tx]=my_x0_hi;sm_x0_lo[tx]=my_x0_lo;sm_pk_hi[tx]=my_pk_hi;sm_pk_lo[tx]=my_pk_lo;sm_hash[tx]=my_hash;sm_fail[tx]=my_fail;__syncthreads();
    for(uint32_t stride=128;stride>0;stride>>=1){if(tx<stride){if(sm_st[tx+stride]>sm_st[tx]){sm_st[tx]=sm_st[tx+stride];sm_x0_hi[tx]=sm_x0_hi[tx+stride];sm_x0_lo[tx]=sm_x0_lo[tx+stride];sm_pk_hi[tx]=sm_pk_hi[tx+stride];sm_pk_lo[tx]=sm_pk_lo[tx+stride];}sm_hash[tx]^=sm_hash[tx+stride];sm_fail[tx]+=sm_fail[tx+stride];}__syncthreads();}
    if(tx==0){uint64_t out_idx=(uint64_t)idx*n_blk+bx;out_max_st[out_idx]=sm_st[0];out_max_x0_hi[out_idx]=sm_x0_hi[0];out_max_x0_lo[out_idx]=sm_x0_lo[0];out_max_pk_hi[out_idx]=sm_pk_hi[0];out_max_pk_lo[out_idx]=sm_pk_lo[0];out_hash[out_idx]=sm_hash[0];out_fail[out_idx]=sm_fail[0];}
  }
}
void launch_native_u128(uint64_t b48_start,uint32_t b48_count,const uint64_t* d_cyl,uint64_t n_cyl,const uint16_t* d_qs,const uint64_t* d_c,const uint64_t* d_p3,uint32_t* d_bst,uint64_t* d_bx0h,uint64_t* d_bx0l,uint64_t* d_bpkh,uint64_t* d_bpkl,uint64_t* d_bhash,uint32_t* d_bfail){uint32_t n_blk=(uint32_t)((n_cyl+255ULL)/256ULL);verify_native_u128_kernel<<<n_blk,256>>>(b48_start,b48_count,d_cyl,n_cyl,d_qs,d_c,d_p3,d_bst,d_bx0h,d_bx0l,d_bpkh,d_bpkl,d_bhash,d_bfail);}
}
