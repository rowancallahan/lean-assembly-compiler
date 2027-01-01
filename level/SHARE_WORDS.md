# `share:`: the lines that change, old and new. Shown to the owner; NOT RECORDED, not yet in this tree (the code is in share_trial.patch)
`old` is a76a4a90a. Comments left out.
**spec/Sandbox.lean**
```
new:    share : Bool                -- may it give its rights, all or a part of them, to the programs that it starts
old:      | .start q => if (q.within r) ∧ (q.keys = false) ∧ (q.screen = false) then ({ w with procs := w.procs ++ [q] }, .ok) else (w, .refused)
new:      | .start q => if ((r.share = true) ∧ (q.partOf r)) ∨ (q.nothing) then ({ w with procs := w.procs ++ [q] }, .ok) else (w, .refused)
new:    -- without `share`, whatever the program starts has no rights
new:    (r.share = false → ∀ q ∈ (play p n { w with procs := [r] } []).1.procs.drop 1, q.nothing) ∧
new:  def Rights.partOf (q r : Rights) : Prop := (q.within r) ∧ (q.keys = true → r.keys = true) ∧ (q.screen = true → r.screen = true)
new:  def Rights.nothing (q : Rights) : Prop := (q.read = []) ∧ (q.write = []) ∧ (q.keys = false) ∧ (q.screen = false) ∧ (q.share = false)
```
**spec/Typing.lean**
```
old:  def allRights (l : Layout) (ws : List Word) : Option (Rights × List Word) := if ws.head? = some keysWord then rights l ws.tail ⟨[], [], true, false⟩ else rights l ws ⟨[], [], false, false⟩
new:  def allRights (l : Layout) (ws : List Word) : Option (Rights × List Word) :=
new:    let (k, ws) := front keysWord ws; let (s, ws) := front shareWord ws; rights l ws ⟨[], [], k, false, s⟩
new:  def shareWord : Word := [115, 104, 97, 114, 101, 58]
new:  def front (w : Word) (ws : List Word) : Bool × List Word := if ws.head? = some w then (true, ws.tail) else (false, ws)
```
**level/One.lean**
```
old:  def KeysStay (found : Nat → Prop) (s v : Sys.State) : Prop := (n8 v.mem (CEL + 224) = n8 s.mem (CEL + 224)) ∧ (∀ (k : Nat), (k ≠ 0) → Deal.Lay v.mem k → (Deal.Lay s.mem k) ∨ (found k))
new:  def KeysStay (found : Nat → Prop) (s v : Sys.State) : Prop := ∀ (k : Nat), (k ≠ 0) → Deal.Lay v.mem k → (Deal.Lay s.mem k) ∨ (found k)
old:  def KeysBegin (k : Sandbox.Rights) (v : Sys.State) : Prop := (n8 v.mem (CEL + 224) = if k.keys = true then 1 else 0) ∧ (∀ (i : Nat), (i < 8) → n8 v.mem (CEL + 256 + 8 * i) = 0)
new:  def KeysBegin (v : Sys.State) : Prop := ∀ (i : Nat), (i < 8) → n8 v.mem (CEL + 256 + 8 * i) = 0
old:    | begins (v : Sys.State) : Enters 0 v r → (v.disk = t.disk) → Fresh 0 f (Sandbox.input ws) k v → (Sys.Unmarked v.mem) → (n8 v.mem (CEL + 48) = n8 t.mem (CEL + 48)) → (KeysBegin k v) → Started fails gone full long b f k ws t r
new:    | begins (v : Sys.State) : Enters 0 v r → (v.disk = t.disk) → Fresh 0 f (Sandbox.input ws) k v → (Sys.Unmarked v.mem) → (n8 v.mem (CEL + 48) = n8 t.mem (CEL + 48)) → (KeysBegin v) → Started fails gone full long b f k ws t r
```
**proofs/Rounds.lean**
```
old:  def table (m : Mem) (a : Nat) : Rights := ⟨sp (n8 m a) m (a + 16), sp (n8 m (a + 8)) m (a + 144), false, false⟩
new:  def table (m : Mem) (a : Nat) : Rights := ⟨sp (n8 m a) m (a + 16), sp (n8 m (a + 8)) m (a + 144), false, false, false⟩
old:  def flat (k : Rights) : Rights := ⟨k.read, k.write, false, false⟩
new:  def flat (k : Rights) : Rights := ⟨k.read, k.write, false, false, false⟩
old:  def shows (f i : Nat) : Nat × Nat := if f = 8 ∨ f = 12 then (PRC i + 832, 464) else if f = 10 then (PRC i + 832, 768) else if f = 17 then (NEW, 544) else if f = 18 then (BLK, 560) else if f = 14 then (BLK, 512) else (0, 0)
new:  def shows (f i : Nat) : Nat × Nat := if f = 8 ∨ f = 12 then (PRC i + 832, 472) else if f = 10 then (PRC i + 832, 784) else if f = 17 then (NEW, 544) else if f = 18 then (BLK, 560) else if f = 14 then (BLK, 512) else (0, 0)
new:  def wordOf (k : Rights) : Nat := (if k.keys = true then 1 else 0) + (if k.share = true then 2 else 0)
new:  def WORD (j : Nat) : Nat := PRC j + 1296
new:  def rightsIn (m : Mem) (a w : Nat) : Rights := ⟨(table m a).read, (table m a).write, decide (n8 m w % 2 = 1), false, decide (n8 m w / 2 % 2 = 1)⟩
new:  def rightsOf (m : Mem) (j : Nat) : Rights := rightsIn m (ROW j) (WORD j)
```
**proofs/Deal.lean**
```
old:  def MayWait (m : Sys.Mem) (j : Nat) : Prop := (n8 m (CEL + 224) ≠ 0) ∧ (j = 0) ∧ (Sys.kept m j 7 ≤ 10000)
new:  def MayWait (m : Sys.Mem) (j : Nat) : Prop := ((rightsOf m j).keys = true) ∧ (Sys.kept m j 7 ≤ 10000)
old:    wait : Sys.kept s.mem j 0 = 6 → (v.disk = s.disk) ∧ (MayWait s.mem j → (∃ (k : Nat), (k ≠ 0) ∧ (Lay s.mem k ∨ found k) ∧ Hands j s v k) ∨ (silent ∧ Says j s v 0 noByte)) ∧
new:    wait : Sys.kept s.mem j 0 = 6 → (v.disk = s.disk) ∧ (MayWait s.mem j → (∃ (k : Nat), (k ≠ 0) ∧ (Taken s.mem v.mem k ∨ found k) ∧ Hands j s v k) ∨ (silent ∧ Says j s v 0 noByte)) ∧
old:      (¬ MayWait s.mem j → Says j s v (if n8 s.mem (CEL + 224) ≠ 0 ∧ j = 0 then err 22 else err 13) noByte)
new:      (¬ MayWait s.mem j → Says j s v (if (rightsOf s.mem j).keys = true then err 22 else err 13) noByte)
old:    rights : table v.mem (ROW j) = Sys.flat q
new:    rights : rightsOf v.mem j = q
old:  def note (j i : Nat) : Prop := PRC j + 1296 ≤ i ∧ i < PRC j + 1600
new:  def note (j i : Nat) : Prop := PRC j + 1304 ≤ i ∧ i < PRC j + 1616
old:    its : Its false (Sys.kept m j 7) 304
new:    its : Its false (Sys.kept m j 7) 312
old:    rights : table m (lay j (Sys.kept m j 7) + 32) = q
new:    word : n8 m (lay j (Sys.kept m j 7) + 304) ≤ 3
new:    rights : rightsIn m (lay j (Sys.kept m j 7) + 32) (lay j (Sys.kept m j 7) + 304) = q
old:  def Fine (j : Nat) (m : Sys.Mem) (code c input n : Nat) (q : Sandbox.Rights) : Prop := (j < 3) ∧ (Its false code c) ∧ (Its false input n) ∧ (c ≤ 0x1FF000) ∧ (n ≤ 0x100000) ∧ (q.within (table m (ROW j)))
new:  def Fine (j : Nat) (m : Sys.Mem) (code c input n : Nat) (q : Sandbox.Rights) : Prop := (j < 3) ∧ (Its false code c) ∧ (Its false input n) ∧ (c ≤ 0x1FF000) ∧ (n ≤ 0x100000) ∧ ((((rightsOf m j).share = true) ∧ (q.partOf (rightsOf m j))) ∨ (q.nothing))
old:    (¬ MayWait s.mem j → GoesOn s j fun _ v => (v.disk = s.disk) ∧ Says j s v (if n8 s.mem (CEL + 224) ≠ 0 ∧ j = 0 then err 22 else err 13) noByte) ∧
new:    (¬ MayWait s.mem j → GoesOn s j fun _ v => (v.disk = s.disk) ∧ Says j s v (if (rightsOf s.mem j).keys = true then err 22 else err 13) noByte) ∧
old:    (MayWait s.mem j → (∃ (k : Nat), (k ≠ 0) ∧ (Lay s.mem k ∨ k = n8 s.mem (CEL + 16)) ∧ (GoesOn s j fun _ v => (v.disk = s.disk) ∧ Hands j s v k)) ∨
new:    (MayWait s.mem j → (∃ (k : Nat), (k ≠ 0) ∧ (GoesOn s j fun _ v => (v.disk = s.disk) ∧ (Taken s.mem v.mem k ∨ k = n8 s.mem (CEL + 16)) ∧ Hands j s v k)) ∨
new:  def Taken (m m' : Sys.Mem) (k : Nat) : Prop := ∃ (i : Nat), (i < 8) ∧ (n8 m (CEL + 256 + 8 * i) = k) ∧ (n8 m' (CEL + 256 + 8 * i) = 0)
```
