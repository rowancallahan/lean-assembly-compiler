-- uses: Chars
/-- 6 bits as a character: base64, or 32 more (96 for 0) -/
def sixChar (m : Bool) (n : Nat) : UInt8 :=
  if m then (text "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/").getD n 0 else if n = 0 then 96 else (n + 32).toUInt8
/-- three bytes are 24 bits, and those are four characters; what is missing at the end is 0, and in base64 `=` (61) -/
def four (m : Bool) (a b c : UInt8) : List UInt8 :=
  let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
  [sixChar m (n / 262144), sixChar m (n / 4096 % 64), sixChar m (n / 64 % 64), sixChar m (n % 64)]
def fours (m : Bool) : List UInt8 → List UInt8
  | [] => []
  | [a] => if m then (four m a 0 0).take 2 ++ [61, 61] else four m a 0 0
  | [a, b] => if m then (four m a b 0).take 3 ++ [61] else four m a b 0
  | a :: b :: c :: l => four m a b c ++ fours m l
/-- 45 bytes to a line; without -m the line starts with their number -/
def coded (m : Bool) : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | n + 1, l => if l = [] then [] else (if m then [] else [((l.take 45).length + 32).toUInt8]) ++ fours m (l.take 45) ++ [10] ++ coded m n (l.drop 45)
/-- the whole packed file: base64 or the old way -/
def uu (m : Bool) (name inp : List UInt8) : List UInt8 :=
  if m then text "begin-base64 644 " ++ name ++ [10] ++ coded true inp.length inp ++ text "====\n" else text "begin 644 " ++ name ++ [10] ++ coded false inp.length inp ++ text "`\nend\n"
