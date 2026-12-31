#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <assert.h>
#include <sys/mman.h>
static void *at(unsigned long a, unsigned long l, int p){void*q=mmap((void*)a,l,p,MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED_NOREPLACE,-1,0);assert(q==(void*)a);return q;}
static long call(long in,long n,long out,long work,long top,long entry){
  register long rdi __asm__("rdi")=in, rsi __asm__("rsi")=n, rdx __asm__("rdx")=work, r8 __asm__("r8")=out, r9 __asm__("r9")=3<<20;
  __asm__ volatile("sub $128,%%rsp\n push %%rbx\n push %%rbp\n push %%r12\n push %%r13\n push %%r14\n push %%r15\n mov %%rsp,%%rbx\n mov %%rax,%%rsp\n lea 1f(%%rip),%%r15\n jmp *%%rcx\n1: mov %%rbx,%%rsp\n pop %%r15\n pop %%r14\n pop %%r13\n pop %%r12\n pop %%rbp\n pop %%rbx\n add $128,%%rsp\n"
   :"+r"(rdi),"+r"(rsi),"+r"(rdx),"+r"(r8),"+r"(r9),"+a"(top),"+c"(entry)::"r10","r11","cc","memory"); return rdi;}
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
/* ktime CODE INPUT [PAD]: code loaded PAD bytes past a page start; ns per call, best of 7 batches of ~3 ms */
int main(int c,char**v){ assert(c==3||c==4); char*code=(char*)at(0x80000000UL,16<<20,7)+(c==4?atoi(v[3]):0),*in=at(0x81000000UL,2<<20,3),*out=at(0x82000000UL,3<<20,3); long W=0x38000000; char*w=at(0x88000000UL,W,3);
  FILE*f=fopen(v[1],"rb"); assert(f&&fread(code,1,15<<20,f)>0); f=fopen(v[2],"rb"); assert(f); long n=fread(in,1,1<<20,f);
  long st=call((long)in,n,(long)out,(long)w,(long)w+W,(long)code); assert(st==0||st==1);
  long k=1; double best=1e18; for(;;){double t=now(); for(long i=0;i<k;i++)call((long)in,n,(long)out,(long)w,(long)w+W,(long)code); t=now()-t; if(t>3e6||k>(1<<24))break; k*=2;}
  for(int j=0;j<9;j++){double t=now(); for(long i=0;i<k;i++)call((long)in,n,(long)out,(long)w,(long)w+W,(long)code); t=(now()-t)/k; if(t<best)best=t;}
  printf("%.1f\n",best); return 0; }
