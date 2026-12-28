# Lending a structure or a pair (approved, no compiler code yet)

Starts when structures are on green and the enum attack is done, on the tree with buffer fields (keep_round1_structbuf). Stop and ask: more than about 1,000 lines of proof, or B2 more than 3 KB larger.

**Now:** `rdo (b, 1) 0; rdo (b, 1) 3` is refused, although `rdo` only reads. Two reasons, so two changes in `OwnSpec`; one alone is not enough (measured).

**1. A `let` that only renames a read-only name.** In `chk`, case `letE`:

    old   (chk c v F).bind fun v0 => (tr v0.1 v0.2).bind fun v1 => …
    new   (chk c v F).bind fun v0 => (trR v0.1 v0.2).bind fun v1 => …

`trR` is `tr` with another last case: `else none` becomes `else (trR F r).map fun x => (x.1, 2 :: x.2)`. The line after it, `v1.2 = (c.K.drop s).take w`, then forces kind 2
(read-only) on the new slot. Only a LOCAL gives such an entry, so nothing changes for other values.

**2. A pair written as an argument.** In `lstA`:

    old   | n :: r, ds, F, es => (chk c n F).bind fun x => if okAll ds x.1 es.length x.2 then lstA c r ds x.1 (es ++ x.2) else none
    new   | n :: r, ds, F, es => match n with
            | .pair cs => (lstA c cs ds F es).bind fun x => lstA c r ds x.1 x.2
            | n => (as before)

The words of `(b, 1)` are checked one by one against the parameter's words, as if they were written without the parentheses. Before, the pair took `b` away first.

## Why no write can be seen under either name
* **A read-only name is never written, given away or returned.** `ok1` lets kind 2 go only to destinations 2 and 3 (read-only); `tr` still refuses it as the result of a branch, a `let` or a def.
  So every new name for the buffer is read-only as well, to any depth.
* **No owned name can be the same buffer at the same time.** Read-only names start as parameters. Where the caller passes a buffer read-only and gives it away in the same call, `finC` kills the slot and `finB` refuses.
  This is unchanged, and with change 2 it sees the words of a pair too (before, it saw none).
* **The buffer lives long enough.** It belongs to a caller further out, which cannot run before the def has returned.
* **The proof says the same already.** Its invariant (`EnvI.dist`) wants an OWNED slot to differ from every other live one; two read-only slots may be equal: that is today's `f b b`.

**What a mistake would do: a proof fails, no value is wrong.** The theorem is `NanoMain.prog_ok` (Nano/SelfHost/Bridge/MainBridgeProg.lean): for every program with `OwnSpec.progOk [] [] Ks ds = true`,
Gen's code, which writes in place, gives the value of `NanoMain.ev`, which never writes. If the rules accepted a program where the two differ, `prog_ok` would be false. The first proofs that would stop:
`node_let` (change 1) and `node_call` (change 2) in MainBridgeNode.lean. To check that no headline depends on OwnSpec's text: `grep OwnSpec Testing/scripts/headline_defs.txt` finds nothing
(that file lists every definition under the headline statements). A rule that is too strict fails no theorem: it only refuses more programs.

## Measured (rules only: `Testing/nano/attack/borrow/`, every choice of kinds tried; all programs run in Lean)

| | programs | today | change 1 | change 2 | both | both, check on writes removed |
|---|--:|--:|--:|--:|--:|--:|
| ordinary uses | 11 | 1 | 2 | 1 | 11 | 11 |
| written under one name, read under another | 23 | 0 | 0 | 0 | **0** | 23 |

The attacks: write in the def, in a def it calls, in a loop state, through a third name, after a branch, inside the same pair or argument list; the new name returned (alone, in a pair, from a branch) and
written by the caller; one buffer lent and given in one call, or as both halves of a pair; loop states swapped.

## Cost
* Spec: 8 lines. Generated machine code of a program: unchanged. The compiler itself grows (not measured).
* Compiler (`Own.lean`): change 1 is small. Change 2 is the larger one: a pair's frame must check against the destinations of the call around it. The choice of kinds must learn both (it is a guess that is checked, so it
  can only refuse too much).
* Proof: change 1: `node_let`, `tr_spec`, `tr_keep` with kind 2. Change 2: a new case in the argument-list lemmas of `MainBridgeNode`, `OwnPLoops`, `OwnPFrame`. My guess is that change 2 is most of the work.
