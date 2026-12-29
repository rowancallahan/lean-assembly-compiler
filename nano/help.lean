-- SPDX-License-Identifier: GPL-2.0-only
-- help: what can be typed. The text is made by words.py from the table of the specification (`helpText`), and proved to be it
-- stdin: yes
-- args: count
-- status: first
def lit : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, o => o
  | n + 1, x, s, o => if s == 0 then o else lit n x (s >>> 8) (put o (s &&& 255))
def words0 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x6620656874203a45 (lit 8 x 0x4c494620454c4946 (lit 8 x 0x20706d630a726568 (lit 8 x 0x746f206568742072 (lit 8 x 0x6574666120656e6f (lit 8 x 0x202c73656c696620 (lit 8 x 0x656874203a2e2e20 (lit 8 x 0x454c494620746163 o)))))))
def words1 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x2065726120736574 (lit 8 x 0x796220796e616d20 (lit 8 x 0x776f68203a2e2e20 (lit 8 x 0x5249442075640a72 (lit 8 x 0x6566666964207365 (lit 8 x 0x6c6966206f777420 (lit 8 x 0x6572656877206563 (lit 8 x 0x616c702074737269 o)))))))
def words2 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x74616874206c6c61 (lit 8 x 0x203a2e2e20524944 (lit 8 x 0x20646e69660a7364 (lit 8 x 0x726f772065687420 (lit 8 x 0x3a2e2e2044524f57 (lit 8 x 0x206f6863650a776f (lit 8 x 0x6c65622073656c69 (lit 8 x 0x6620656874206e69 o)))))))
def words3 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x692d202c74692074 (lit 8 x 0x756f687469772076 (lit 8 x 0x2d203b44524f5720 (lit 8 x 0x687469772073656e (lit 8 x 0x696c20656874203a (lit 8 x 0x454c49462044524f (lit 8 x 0x5720706572670a77 (lit 8 x 0x6f6c656220736920 o)))))))
def words4 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x2c73656e696c2035 (lit 8 x 0x206e2d203b73656e (lit 8 x 0x696c203031207473 (lit 8 x 0x7269662065687420 (lit 8 x 0x3a454c4946206461 (lit 8 x 0x65680a737265626d (lit 8 x 0x756e206e2d202c63 (lit 8 x 0x4261206f736c6120 o)))))))
def words5 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x20736c0a7265626d (lit 8 x 0x756e206120736120 (lit 8 x 0x6574796220797265 (lit 8 x 0x7665203a454c4946 (lit 8 x 0x207865680a747369 (lit 8 x 0x6c2073696874203a (lit 8 x 0x706c65680a736574 (lit 8 x 0x7962203520632d20 o)))))))
def words6 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x6873616820656874 (lit 8 x 0x203a454c4946206d (lit 8 x 0x7573363532616873 (lit 8 x 0xa65726568742073 (lit 8 x 0x6569726f74636572 (lit 8 x 0x696420646e612073 (lit 8 x 0x656c696620656874 (lit 8 x 0x203a2e2e20524944 o)))))))
def words7 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x6e6f206863616520 (lit 8 x 0x752d202c73647261 (lit 8 x 0x776b63616220722d (lit 8 x 0x203b726564726f20 (lit 8 x 0x6e692073656e696c (lit 8 x 0x20656874203a454c (lit 8 x 0x49462074726f730a (lit 8 x 0x3635322d41485320 o)))))))
def words8 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x6d20726f2039206e (lit 8 x 0x2d203b7372657474 (lit 8 x 0x656c2065726f6d20 (lit 8 x 0x726f203420666f20 (lit 8 x 0x7365636569702065 (lit 8 x 0x6874203a454c4946 (lit 8 x 0x2073676e69727473 (lit 8 x 0xa65636e6f20796c o)))))))
def words9 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x203520656e696c20 (lit 8 x 0x6d6f726620352b20 (lit 8 x 0x6e2d202c73656e69 (lit 8 x 0x6c2035206e2d203b (lit 8 x 0x73656e696c203031 (lit 8 x 0x207473616c206568 (lit 8 x 0x74203a454c494620 (lit 8 x 0x6c6961740a65726f o)))))))
def words10 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x6f20632d20772d20 (lit 8 x 0x6c2d203b73657479 (lit 8 x 0x62202c7364726f77 (lit 8 x 0x202c73656e696c20 (lit 8 x 0x796e616d20776f68 (lit 8 x 0x203a454c49462063 (lit 8 x 0x770a736574796220 (lit 8 x 0x3520632d202c6e6f o)))))))
def words11 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x7420736920736576 (lit 8 x 0x696720656e6f2074 (lit 8 x 0x7372696620656874 (lit 8 x 0x2074616877203a2e (lit 8 x 0x2e204c4f4f54207c (lit 8 x 0x202e2e204c4f4f54 (lit 8 x 0xa6d65687420666f (lit 8 x 0x20656e6f20796c6e o)))))))
def words12 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x7475706e69206568 (lit 8 x 0x7420736920656c69 (lit 8 x 0x6620656874203a45 (lit 8 x 0x4c4946203c202e2e (lit 8 x 0x204c4f4f540a656e (lit 8 x 0x6f20646e6f636573 (lit 8 x 0x2065687420666f20 (lit 8 x 0x7475706e69206568 o)))))))
def words13 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x2c74757074756f20 (lit 8 x 0x676e6f6c20612066 (lit 8 x 0x6f20656761702074 (lit 8 x 0x78656e2065687420 (lit 8 x 0x3a422d6c72744320 (lit 8 x 0x2c462d6c7274430a (lit 8 x 0x64726f7720656e6f (lit 8 x 0x203a27422041270a o)))))))
def words14 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa65726f66656220 (lit 8 x 0x656e6f2065687420 o)
def words (x : List UInt8) (o : List UInt8) : List UInt8 := words14 x (words13 x (words12 x (words11 x (words10 x (words9 x (words8 x (words7 x (words6 x (words5 x (words4 x (words3 x (words2 x (words1 x (words0 x o))))))))))))))
def m (x : List UInt8) : List UInt8 := if rd x 0 != 0 then put [] 1 else words x (put [] 0)
