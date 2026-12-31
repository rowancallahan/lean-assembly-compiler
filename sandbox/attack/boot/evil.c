typedef unsigned short W; typedef unsigned long long Q;
struct T { Q reset; Q (__attribute__((ms_abi)) *out)(struct T*, const W*); };
struct S { char h[24]; void*v; unsigned r; void*ih; void*in; void*oh; struct T*out; };
Q __attribute__((ms_abi)) efi_main(void*h, struct S*s){ s->out->out(s->out, (const W*)L"EVIL IN RING 0, started from partition 3\r\n"); for(;;); }
