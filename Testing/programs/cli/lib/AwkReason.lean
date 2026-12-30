-- awk: the text of a reason
def reason (x : List UInt8) (e : UInt64) (o : List UInt8) : List UInt8 :=
  if e == 1 then say 8 x 111559114760308 (say 8 x 8029390865643299872 (say 8 x 7743764876289992820 (say 8 x 2338601207764903790 (say 8 x 7595448750536880928 (say 8 x 8315179233902356768 (say 8 x 8245844817824608114 (say 8 x 8583987785120964978 (say 8 x 7453301734226880628 (o))))))))) else  -- the program is wrong, or it uses something that this awk does not have
  if e == 2 then say 8 x 7957614 (say 8 x 8007527072629157237 (say 8 x 7935454059826804512 (say 8 x 7526756837609399668 (say 8 x 7020114989044294432 (say 8 x 7743764876289992820 (say 8 x 2322575812608226670 (say 8 x 2334391207611277409 (say 8 x 2338616625293650208 (o))))))))) else  --  is not a whole number; this awk calculates with whole numbers only
  if e == 3 then say 8 x 3689959039085540384 (say 8 x 8103418784735650413 (say 8 x 8461736369858766967 (say 8 x 2335244403110605669 (say 8 x 8386103232575594851 (say 8 x 2336092090761701736 (say 8 x 8367753414367666540 (say 8 x 2337209276179900704 (o)))))))) else  --  is too large; this awk calculates with whole numbers up to 2^53
  if e == 4 then say 8 x 8030592660760257056 (say 8 x 7957695010998479204 (o)) else  -- division by zero
  if e == 5 then say 8 x 110416720651808 (say 8 x 7521984939964722720 (say 8 x 8316213806999365748 (o))) else  -- there is no such field
  if e == 7 then say 8 x 444234429047 (say 8 x 2338328219548280180 (say 8 x 8386107265818126452 (o))) else  -- this pattern is wrong
  if e == 8 then say 8 x 126926575661856 (say 8 x 8750038247350955892 (o)) else  -- too many steps
  if e == 9 then say 8 x 29801 (say 8 x 2334402142592332911 (say 8 x 7935469422924537963 (say 8 x 8602192443316139040 (say 8 x 8245844817824608114 (say 8 x 8583987785121423725 (say 8 x 8245921732299942004 (o))))))) else  -- this format is wrong, or this awk does not have it
  if e == 20 then say 8 x 116 (say 8 x 7311911150342468210 (say 8 x 6998705380048511092 (say 8 x 8029390865643299872 (say 8 x 7743764876289992820 (o))))) else  -- this awk does not have arrays yet
  say 8 x 32497682768732274 (say 8 x 8027139070140705824 (say 8 x 7885644008510156320 (say 8 x 8316213806999365748 (o))))  -- there is no room left for texts
