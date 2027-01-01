-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
import X86.Proofs.Paging
/-! # SMEP and SMAP in the x86 model of github.com/anthropics/rattle
With SMEP on, ring 0 runs no byte from a page that is open to ring 3. With SMAP on, it reads and writes none, unless AC is 1. Whatever lies in the page tables and in the cache of old entries. (Shadow stacks are left out: we switch them off.) For `way.S`, which has both switches off today. -/
set_option autoImplicit false
namespace X86
variable {p : Profile} {cpu : CpuModel} {isRam : PAddr → Bool} {r : Paging} {la : Bits 64} {acc : Access} {t t' : Tlb} {e : Option MemEvent} {a : PAddr}
/-- the address `a` came from a page that ring 3 may not use: the walk `w` ends at it, and one of the entries on the way is closed to ring 3 -/
def FromOwn (la : Bits 64) (a : PAddr) : Prop := ∃ (w : Walk) (page : Page), (w.result = .page page) ∧ (w.permissions.user = false) ∧ (a = w.target page la)
theorem refused (w : Walk) (page : Page) (k : acc.isUser = false) (s : acc.isShadow = false) (g : guardsUserPages r acc = true) (h : w.result = .page page) (m : w.permits r acc = true) : w.permissions.user = false := by
  rcases u : w.permissions.user with _ | _
  · rfl
  · simp only [Walk.permits, Walk.faultCause, h, s, Permissions.deny, k, u, g] at m
    simp at m; split at m <;> simp at m
theorem from_page (w : Walk) (page : Page) (u : w.permissions.user = false) (h : w.result = .page page) (q : w.address page isRam la = .ok a) : FromOwn la a := by
  simp only [Walk.address] at q
  split at q <;> cases q
  exact ⟨w, page, h, u, rfl⟩
theorem guarded (k : acc.isUser = false) (s : acc.isShadow = false) (g : guardsUserPages r acc = true) (on : r.cr0.pg = true) (h : Tlb.Translate p cpu isRam r la acc t e (.ok a) t') : FromOwn la a := by
  generalize q : Translation.ok a = x at h
  cases h with
  | unpaged off => rw [on] at off; cases off
  | hit w page _ reached _ permits _ => exact from_page w page (refused w page k s g reached permits) reached q.symm
  | setDirty w last table page e _ _ _ _ _ leaf permits => exact from_page last page (refused last page k s g leaf permits) leaf q.symm
  | _ => cases q
/-- **SMEP**: if ring 0 fetches code at `la`, with paging on, and gets a real address, then from a page that ring 3 may not use -/
theorem smep (on : r.cr0.pg = true) (h1 : r.cr4.smep = true) (k : acc.isUser = false) (f : acc.kind = .execute) (h : Tlb.Translate p cpu isRam r la acc t e (.ok a) t') : FromOwn la a :=
  guarded k (by simp [Access.isShadow, f]) (by simp [guardsUserPages, Access.isFetch, f, h1]) on h
/-- **SMAP**: the same if ring 0 reads or writes while AC is 0, or the processor by itself (the table of segments, the stack at a trap) -/
theorem smap (on : r.cr0.pg = true) (h1 : r.cr4.smap = true) (k : acc.privilege = .supervisor (ac := false) ∨ acc.privilege = .implicit) (f : acc.kind = .read ∨ acc.kind = .write) (h : Tlb.Translate p cpu isRam r la acc t e (.ok a) t') : FromOwn la a :=
  guarded (by rcases k with k | k <;> simp [Access.isUser, k]) (by rcases f with f | f <;> simp [Access.isShadow, f])
    (by rcases k with k | k <;> rcases f with f | f <;> simp [guardsUserPages, Access.isFetch, k, f, h1]) on h
end X86
#print axioms X86.smep
#print axioms X86.smap
