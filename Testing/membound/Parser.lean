/- Testing/membound/Parser: the four hypotheses `hy` of End.lean, checked by RUNNING nano's parser (the evaluator, not
the kernel: not a proof).  `#guard` stops with an error if one is false. -/
import Space
import Nano.Tests.MainWitness

open NanoMain ParSpec MemBound

#guard C.y16 (C.s10 copyText) == serialize (pushProg copyVal)
#guard C.y16 (C.s10 upperText) == serialize (pushProg upperVal)
#guard C.y16 (C.s10 sumText) == serialize sumProg
#guard C.y16 (C.s10 Witness.x2) == Witness.a2
