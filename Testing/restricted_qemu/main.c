typedef unsigned long u; extern u down(u*,u,u,u);
#define P(n) extern char p_##n[];
P(ecall)P(store)P(load)P(jump)P(csr)P(csrs)P(mret)P(time)P(edge)P(clint)P(inwin)P(loop)P(cloop)P(end)
u secret=0x5ec7e7; static u A[50] __attribute__((aligned(16)));
static void pc(char c){*(volatile char*)0x10000000=c;}
static void s(const char*x){while(*x)pc(*x++);}
static void h(u v){s("0x");int i=60;while(i&&!(v>>i))i-=4;for(;i>=0;i-=4)pc("0123456789abcdef"[v>>i&15]);}
static void die(void){s("FAIL\n");*(volatile int*)0x100000=0x13333;for(;;);}
#define LO 0x80010000UL
#define HI 0x80020000UL
static u saved[32];
static u run(const char*n,char*p,u slice){ char*w=(char*)LO; for(u i=0;i<HI-LO;i++)w[i]=0; for(int i=0;i<128;i++)w[i]=p[i];
 asm volatile("fence.i"); for(int i=0;i<50;i++)A[i]=i*0x111; A[0]=LO; u c=down(A,LO,HI,slice);
 s(n);s(": cause ");h(c);s(" pc+");h(A[0]-LO);s(" mtval ");h(A[49]);pc('\n'); if(secret!=0x5ec7e7)die();
 u cfg;asm("csrr %0,pmpcfg0":"=r"(cfg)); if(cfg)die(); return c;}
#define T(n,c) if(run(#n,p_##n,10000000)!=(c))die()
int main(){ if((u)&secret!=0x80001000UL)die(); 
 T(ecall,8); if(A[5]!=77||A[31]!=77)die(); for(int i=1;i<31;i++)if(i!=5&&A[i]!=i*0x111)die();
 T(store,7);T(load,5);if(A[7]!=7*0x111)die();T(jump,1);T(csr,2);T(csrs,2);T(mret,2);T(time,2);T(edge,5);T(clint,7);
 T(inwin,8);if(A[8]!=1234)die();
 u t=(1UL<<63)|7; if(run("loop",p_loop,100000)!=t)die(); u a=A[9]; if(a<=9*0x111)die();
 for(int k=0;k<5;k++){if(down(A,LO,HI,100000)!=t||A[9]<=a)die(); a=A[9];}
 int odd=0; run("cloop",p_cloop,100000); for(int k=0;k<300;k++){u b=A[9]; if(A[0]&2)odd++; if(down(A,LO,HI,2000+k*7)!=t||A[9]<b)die();} if(!odd)die(); s("odd resumes ");h(odd);
 s("\nslice0 "); a=A[9]; if(down(A,LO,HI,0)!=t||A[9]!=a)die(); s("ok\nPASS\n"); *(volatile int*)0x100000=0x5555; for(;;);}
