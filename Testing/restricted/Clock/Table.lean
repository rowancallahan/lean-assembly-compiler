/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- Made by gen_table.py: each word of our Machine-mode code outside `decide`, what it decodes to. -/
import Restricted.KernelDec

namespace ClockSteps
open LeanRV64D LeanRV64D.Functions Sail Restricted

set_option maxRecDepth 100000

def table : List (BitVec 32 × instruction) := [
  (0x0000006f#32, .Make_instruction_J (.JAL (0#21, .Regidx 0#5))),
  (0x00000097#32, .Make_instruction_U (.UTYPE (0#20, .Regidx 1#5, .AUIPC))),
  (0x00000297#32, .Make_instruction_U (.UTYPE (0#20, .Regidx 5#5, .AUIPC))),
  (0x00000317#32, .Make_instruction_U (.UTYPE (0#20, .Regidx 6#5, .AUIPC))),
  (0x00000513#32, .Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI))),
  (0x00000993#32, .Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 19#5, .ADDI))),
  (0x0000100f#32, .Make_instruction_F (.FENCEI (0#12, .Regidx 0#5, .Regidx 0#5))),
  (0x00001097#32, .Make_instruction_U (.UTYPE (1#20, .Regidx 1#5, .AUIPC))),
  (0x000012b7#32, .Make_instruction_U (.UTYPE (1#20, .Regidx 5#5, .LUI))),
  (0x00002097#32, .Make_instruction_U (.UTYPE (2#20, .Regidx 1#5, .AUIPC))),
  (0x00003337#32, .Make_instruction_U (.UTYPE (3#20, .Regidx 6#5, .LUI))),
  (0x00005337#32, .Make_instruction_U (.UTYPE (5#20, .Regidx 6#5, .LUI))),
  (0x00008067#32, .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))),
  (0x00008637#32, .Make_instruction_U (.UTYPE (8#20, .Regidx 12#5, .LUI))),
  (0x00010913#32, .Make_instruction_I (.ITYPE (0#12, .Regidx 2#5, .Regidx 18#5, .ADDI))),
  (0x0002b303#32, .Make_instruction_L (.LOAD (0#12, .Regidx 5#5, .Regidx 6#5, false, 8))),
  (0x00040513#32, .Make_instruction_I (.ITYPE (0#12, .Regidx 8#5, .Regidx 10#5, .ADDI))),
  (0x00043283#32, .Make_instruction_L (.LOAD (0#12, .Regidx 8#5, .Regidx 5#5, false, 8))),
  (0x00050a63#32, .Make_instruction_B (.BTYPE (20#13, .Regidx 0#5, .Regidx 10#5, .BEQ))),
  (0x00051663#32, .Make_instruction_B (.BTYPE (12#13, .Regidx 0#5, .Regidx 10#5, .BNE))),
  (0x00053283#32, .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 5#5, false, 8))),
  (0x0005c303#32, .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 6#5, true, 1))),
  (0x00090113#32, .Make_instruction_I (.ITYPE (0#12, .Regidx 18#5, .Regidx 2#5, .ADDI))),
  (0x00098593#32, .Make_instruction_I (.ITYPE (0#12, .Regidx 19#5, .Regidx 11#5, .ADDI))),
  (0x000a0593#32, .Make_instruction_I (.ITYPE (0#12, .Regidx 20#5, .Regidx 11#5, .ADDI))),
  (0x000a0993#32, .Make_instruction_I (.ITYPE (0#12, .Regidx 20#5, .Regidx 19#5, .ADDI))),
  (0x00100297#32, .Make_instruction_U (.UTYPE (256#20, .Regidx 5#5, .AUIPC))),
  (0x001002b7#32, .Make_instruction_U (.UTYPE (256#20, .Regidx 5#5, .LUI))),
  (0x00100393#32, .Make_instruction_I (.ITYPE (1#12, .Regidx 0#5, .Regidx 7#5, .ADDI))),
  (0x00100417#32, .Make_instruction_U (.UTYPE (256#20, .Regidx 8#5, .AUIPC))),
  (0x00100513#32, .Make_instruction_I (.ITYPE (1#12, .Regidx 0#5, .Regidx 10#5, .ADDI))),
  (0x00100517#32, .Make_instruction_U (.UTYPE (256#20, .Regidx 10#5, .AUIPC))),
  (0x00100597#32, .Make_instruction_U (.UTYPE (256#20, .Regidx 11#5, .AUIPC))),
  (0x00100697#32, .Make_instruction_U (.UTYPE (256#20, .Regidx 13#5, .AUIPC))),
  (0x00150513#32, .Make_instruction_I (.ITYPE (1#12, .Regidx 10#5, .Regidx 10#5, .ADDI))),
  (0x00158593#32, .Make_instruction_I (.ITYPE (1#12, .Regidx 11#5, .Regidx 11#5, .ADDI))),
  (0x001fb423#32, .Make_instruction_S (.STORE (8#12, .Regidx 1#5, .Regidx 31#5, 8))),
  (0x00200393#32, .Make_instruction_I (.ITYPE (2#12, .Regidx 0#5, .Regidx 7#5, .ADDI))),
  (0x0025d593#32, .Make_instruction_S (.SHIFTIOP (2#6, .Regidx 11#5, .Regidx 11#5, .SRLI))),
  (0x00265613#32, .Make_instruction_S (.SHIFTIOP (2#6, .Regidx 12#5, .Regidx 12#5, .SRLI))),
  (0x002fb823#32, .Make_instruction_S (.STORE (16#12, .Regidx 2#5, .Regidx 31#5, 8))),
  (0x00300393#32, .Make_instruction_I (.ITYPE (3#12, .Regidx 0#5, .Regidx 7#5, .ADDI))),
  (0x003fbc23#32, .Make_instruction_S (.STORE (24#12, .Regidx 3#5, .Regidx 31#5, 8))),
  (0x00400393#32, .Make_instruction_I (.ITYPE (4#12, .Regidx 0#5, .Regidx 7#5, .ADDI))),
  (0x00428293#32, .Make_instruction_I (.ITYPE (4#12, .Regidx 5#5, .Regidx 5#5, .ADDI))),
  (0x00543023#32, .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 8#5, 8))),
  (0x005fb023#32, .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 31#5, 8))),
  (0x0062a023#32, .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 5#5, 4))),
  (0x0062b023#32, .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 5#5, 8))),
  (0x00650023#32, .Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 10#5, 1))),
  (0x0080006f#32, .Make_instruction_J (.JAL (8#21, .Regidx 0#5))),
  (0x00800293#32, .Make_instruction_I (.ITYPE (8#12, .Regidx 0#5, .Regidx 5#5, .ADDI))),
  (0x0082b983#32, .Make_instruction_L (.LOAD (8#12, .Regidx 5#5, .Regidx 19#5, false, 8))),
  (0x00853083#32, .Make_instruction_L (.LOAD (8#12, .Regidx 10#5, .Regidx 1#5, false, 8))),
  (0x009896b7#32, .Make_instruction_U (.UTYPE (2441#20, .Regidx 13#5, .LUI))),
  (0x00a36333#32, .Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 6#5, .Regidx 6#5, .OR))),
  (0x00d30333#32, .Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 6#5, .Regidx 6#5, .ADD))),
  (0x0100006f#32, .Make_instruction_J (.JAL (16#21, .Regidx 0#5))),
  (0x0102ba03#32, .Make_instruction_L (.LOAD (16#12, .Regidx 5#5, .Regidx 20#5, false, 8))),
  (0x01051513#32, .Make_instruction_S (.SHIFTIOP (16#6, .Regidx 10#5, .Regidx 10#5, .SLLI))),
  (0x01053103#32, .Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 2#5, false, 8))),
  (0x01061613#32, .Make_instruction_S (.SHIFTIOP (16#6, .Regidx 12#5, .Regidx 12#5, .SLLI))),
  (0x01328533#32, .Make_instruction_R (.RTYPE (.Regidx 19#5, .Regidx 5#5, .Regidx 10#5, .ADD))),
  (0x01428533#32, .Make_instruction_R (.RTYPE (.Regidx 20#5, .Regidx 5#5, .Regidx 10#5, .ADD))),
  (0x014285b3#32, .Make_instruction_R (.RTYPE (.Regidx 20#5, .Regidx 5#5, .Regidx 11#5, .ADD))),
  (0x01629293#32, .Make_instruction_S (.SHIFTIOP (22#6, .Regidx 5#5, .Regidx 5#5, .SLLI))),
  (0x01659593#32, .Make_instruction_S (.SHIFTIOP (22#6, .Regidx 11#5, .Regidx 11#5, .SLLI))),
  (0x01800293#32, .Make_instruction_I (.ITYPE (24#12, .Regidx 0#5, .Regidx 5#5, .ADDI))),
  (0x01853183#32, .Make_instruction_L (.LOAD (24#12, .Regidx 10#5, .Regidx 3#5, false, 8))),
  (0x01861613#32, .Make_instruction_S (.SHIFTIOP (24#6, .Regidx 12#5, .Regidx 12#5, .SLLI))),
  (0x01911113#32, .Make_instruction_S (.SHIFTIOP (25#6, .Regidx 2#5, .Regidx 2#5, .SLLI))),
  (0x01b2b023#32, .Make_instruction_S (.STORE (0#12, .Regidx 27#5, .Regidx 5#5, 8))),
  (0x020042b7#32, .Make_instruction_U (.UTYPE (8196#20, .Regidx 5#5, .LUI))),
  (0x0200c2b7#32, .Make_instruction_U (.UTYPE (8204#20, .Regidx 5#5, .LUI))),
  (0x02030463#32, .Make_instruction_B (.BTYPE (40#13, .Regidx 0#5, .Regidx 6#5, .BEQ))),
  (0x02053203#32, .Make_instruction_L (.LOAD (32#12, .Regidx 10#5, .Regidx 4#5, false, 8))),
  (0x024fb023#32, .Make_instruction_S (.STORE (32#12, .Regidx 4#5, .Regidx 31#5, 8))),
  (0x025fb423#32, .Make_instruction_S (.STORE (40#12, .Regidx 5#5, .Regidx 31#5, 8))),
  (0x026fb823#32, .Make_instruction_S (.STORE (48#12, .Regidx 6#5, .Regidx 31#5, 8))),
  (0x02730a63#32, .Make_instruction_B (.BTYPE (52#13, .Regidx 7#5, .Regidx 6#5, .BEQ))),
  (0x027fbc23#32, .Make_instruction_S (.STORE (56#12, .Regidx 7#5, .Regidx 31#5, 8))),
  (0x02853283#32, .Make_instruction_L (.LOAD (40#12, .Regidx 10#5, .Regidx 5#5, false, 8))),
  (0x02c080e7#32, .Make_instruction_J (.JALR (44#12, .Regidx 1#5, .Regidx 1#5))),
  (0x03053303#32, .Make_instruction_L (.LOAD (48#12, .Regidx 10#5, .Regidx 6#5, false, 8))),
  (0x03853383#32, .Make_instruction_L (.LOAD (56#12, .Regidx 10#5, .Regidx 7#5, false, 8))),
  (0x04053403#32, .Make_instruction_L (.LOAD (64#12, .Regidx 10#5, .Regidx 8#5, false, 8))),
  (0x0410011b#32, .Make_instruction_A (.ADDIW (65#12, .Regidx 0#5, .Regidx 2#5))),
  (0x0416061b#32, .Make_instruction_A (.ADDIW (65#12, .Regidx 12#5, .Regidx 12#5))),
  (0x04730663#32, .Make_instruction_B (.BTYPE (76#13, .Regidx 7#5, .Regidx 6#5, .BEQ))),
  (0x04853483#32, .Make_instruction_L (.LOAD (72#12, .Regidx 10#5, .Regidx 9#5, false, 8))),
  (0x048fb023#32, .Make_instruction_S (.STORE (64#12, .Regidx 8#5, .Regidx 31#5, 8))),
  (0x049fb423#32, .Make_instruction_S (.STORE (72#12, .Regidx 9#5, .Regidx 31#5, 8))),
  (0x04afb823#32, .Make_instruction_S (.STORE (80#12, .Regidx 10#5, .Regidx 31#5, 8))),
  (0x04bfbc23#32, .Make_instruction_S (.STORE (88#12, .Regidx 11#5, .Regidx 31#5, 8))),
  (0x050080e7#32, .Make_instruction_J (.JALR (80#12, .Regidx 1#5, .Regidx 1#5))),
  (0x05043503#32, .Make_instruction_L (.LOAD (80#12, .Regidx 8#5, .Regidx 10#5, false, 8))),
  (0x05053503#32, .Make_instruction_L (.LOAD (80#12, .Regidx 10#5, .Regidx 10#5, false, 8))),
  (0x05343823#32, .Make_instruction_S (.STORE (80#12, .Regidx 19#5, .Regidx 8#5, 8))),
  (0x05853583#32, .Make_instruction_L (.LOAD (88#12, .Regidx 10#5, .Regidx 11#5, false, 8))),
  (0x06051063#32, .Make_instruction_B (.BTYPE (96#13, .Regidx 0#5, .Regidx 10#5, .BNE))),
  (0x06053603#32, .Make_instruction_L (.LOAD (96#12, .Regidx 10#5, .Regidx 12#5, false, 8))),
  (0x06300513#32, .Make_instruction_I (.ITYPE (99#12, .Regidx 0#5, .Regidx 10#5, .ADDI))),
  (0x06450513#32, .Make_instruction_I (.ITYPE (100#12, .Regidx 10#5, .Regidx 10#5, .ADDI))),
  (0x06730e63#32, .Make_instruction_B (.BTYPE (124#13, .Regidx 7#5, .Regidx 6#5, .BEQ))),
  (0x06853683#32, .Make_instruction_L (.LOAD (104#12, .Regidx 10#5, .Regidx 13#5, false, 8))),
  (0x06cfb023#32, .Make_instruction_S (.STORE (96#12, .Regidx 12#5, .Regidx 31#5, 8))),
  (0x06dfb423#32, .Make_instruction_S (.STORE (104#12, .Regidx 13#5, .Regidx 31#5, 8))),
  (0x06efb823#32, .Make_instruction_S (.STORE (112#12, .Regidx 14#5, .Regidx 31#5, 8))),
  (0x06ffbc23#32, .Make_instruction_S (.STORE (120#12, .Regidx 15#5, .Regidx 31#5, 8))),
  (0x07053703#32, .Make_instruction_L (.LOAD (112#12, .Regidx 10#5, .Regidx 14#5, false, 8))),
  (0x07853783#32, .Make_instruction_L (.LOAD (120#12, .Regidx 10#5, .Regidx 15#5, false, 8))),
  (0x08000293#32, .Make_instruction_I (.ITYPE (128#12, .Regidx 0#5, .Regidx 5#5, .ADDI))),
  (0x08053803#32, .Make_instruction_L (.LOAD (128#12, .Regidx 10#5, .Regidx 16#5, false, 8))),
  (0x0810061b#32, .Make_instruction_A (.ADDIW (129#12, .Regidx 0#5, .Regidx 12#5))),
  (0x08853883#32, .Make_instruction_L (.LOAD (136#12, .Regidx 10#5, .Regidx 17#5, false, 8))),
  (0x09053903#32, .Make_instruction_L (.LOAD (144#12, .Regidx 10#5, .Regidx 18#5, false, 8))),
  (0x090fb023#32, .Make_instruction_S (.STORE (128#12, .Regidx 16#5, .Regidx 31#5, 8))),
  (0x091fb423#32, .Make_instruction_S (.STORE (136#12, .Regidx 17#5, .Regidx 31#5, 8))),
  (0x092fb823#32, .Make_instruction_S (.STORE (144#12, .Regidx 18#5, .Regidx 31#5, 8))),
  (0x093fbc23#32, .Make_instruction_S (.STORE (152#12, .Regidx 19#5, .Regidx 31#5, 8))),
  (0x09853983#32, .Make_instruction_L (.LOAD (152#12, .Regidx 10#5, .Regidx 19#5, false, 8))),
  (0x0a050513#32, .Make_instruction_I (.ITYPE (160#12, .Regidx 10#5, .Regidx 10#5, .ADDI))),
  (0x0a053a03#32, .Make_instruction_L (.LOAD (160#12, .Regidx 10#5, .Regidx 20#5, false, 8))),
  (0x0a853a83#32, .Make_instruction_L (.LOAD (168#12, .Regidx 10#5, .Regidx 21#5, false, 8))),
  (0x0b053b03#32, .Make_instruction_L (.LOAD (176#12, .Regidx 10#5, .Regidx 22#5, false, 8))),
  (0x0b4fb023#32, .Make_instruction_S (.STORE (160#12, .Regidx 20#5, .Regidx 31#5, 8))),
  (0x0b5fb423#32, .Make_instruction_S (.STORE (168#12, .Regidx 21#5, .Regidx 31#5, 8))),
  (0x0b6fb823#32, .Make_instruction_S (.STORE (176#12, .Regidx 22#5, .Regidx 31#5, 8))),
  (0x0b7fbc23#32, .Make_instruction_S (.STORE (184#12, .Regidx 23#5, .Regidx 31#5, 8))),
  (0x0b853b83#32, .Make_instruction_L (.LOAD (184#12, .Regidx 10#5, .Regidx 23#5, false, 8))),
  (0x0c053c03#32, .Make_instruction_L (.LOAD (192#12, .Regidx 10#5, .Regidx 24#5, false, 8))),
  (0x0c458593#32, .Make_instruction_I (.ITYPE (196#12, .Regidx 11#5, .Regidx 11#5, .ADDI))),
  (0x0c730a63#32, .Make_instruction_B (.BTYPE (212#13, .Regidx 7#5, .Regidx 6#5, .BEQ))),
  (0x0c853c83#32, .Make_instruction_L (.LOAD (200#12, .Regidx 10#5, .Regidx 25#5, false, 8))),
  (0x0d053d03#32, .Make_instruction_L (.LOAD (208#12, .Regidx 10#5, .Regidx 26#5, false, 8))),
  (0x0d853d83#32, .Make_instruction_L (.LOAD (216#12, .Regidx 10#5, .Regidx 27#5, false, 8))),
  (0x0d8fb023#32, .Make_instruction_S (.STORE (192#12, .Regidx 24#5, .Regidx 31#5, 8))),
  (0x0d9fb423#32, .Make_instruction_S (.STORE (200#12, .Regidx 25#5, .Regidx 31#5, 8))),
  (0x0dafb823#32, .Make_instruction_S (.STORE (208#12, .Regidx 26#5, .Regidx 31#5, 8))),
  (0x0dbfbc23#32, .Make_instruction_S (.STORE (216#12, .Regidx 27#5, .Regidx 31#5, 8))),
  (0x0e00006f#32, .Make_instruction_J (.JAL (224#21, .Regidx 0#5))),
  (0x0e053e03#32, .Make_instruction_L (.LOAD (224#12, .Regidx 10#5, .Regidx 28#5, false, 8))),
  (0x0e5fbc23#32, .Make_instruction_S (.STORE (248#12, .Regidx 5#5, .Regidx 31#5, 8))),
  (0x0e853e83#32, .Make_instruction_L (.LOAD (232#12, .Regidx 10#5, .Regidx 29#5, false, 8))),
  (0x0f028293#32, .Make_instruction_I (.ITYPE (240#12, .Regidx 5#5, .Regidx 5#5, .ADDI))),
  (0x0f053f03#32, .Make_instruction_L (.LOAD (240#12, .Regidx 10#5, .Regidx 30#5, false, 8))),
  (0x0f853f83#32, .Make_instruction_L (.LOAD (248#12, .Regidx 10#5, .Regidx 31#5, false, 8))),
  (0x0fcfb023#32, .Make_instruction_S (.STORE (224#12, .Regidx 28#5, .Regidx 31#5, 8))),
  (0x0fdfb423#32, .Make_instruction_S (.STORE (232#12, .Regidx 29#5, .Regidx 31#5, 8))),
  (0x0fefb823#32, .Make_instruction_S (.STORE (240#12, .Regidx 30#5, .Regidx 31#5, 8))),
  (0x100fb083#32, .Make_instruction_L (.LOAD (256#12, .Regidx 31#5, .Regidx 1#5, false, 8))),
  (0x10153023#32, .Make_instruction_S (.STORE (256#12, .Regidx 1#5, .Regidx 10#5, 8))),
  (0x10253423#32, .Make_instruction_S (.STORE (264#12, .Regidx 2#5, .Regidx 10#5, 8))),
  (0x10353823#32, .Make_instruction_S (.STORE (272#12, .Regidx 3#5, .Regidx 10#5, 8))),
  (0x10453c23#32, .Make_instruction_S (.STORE (280#12, .Regidx 4#5, .Regidx 10#5, 8))),
  (0x10559e63#32, .Make_instruction_B (.BTYPE (284#13, .Regidx 5#5, .Regidx 11#5, .BNE))),
  (0x108fb103#32, .Make_instruction_L (.LOAD (264#12, .Regidx 31#5, .Regidx 2#5, false, 8))),
  (0x10a01073#32, .Make_instruction_C (.CSRReg (266#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (0x110fb183#32, .Make_instruction_L (.LOAD (272#12, .Regidx 31#5, .Regidx 3#5, false, 8))),
  (0x11428293#32, .Make_instruction_I (.ITYPE (276#12, .Regidx 5#5, .Regidx 5#5, .ADDI))),
  (0x118fb203#32, .Make_instruction_L (.LOAD (280#12, .Regidx 31#5, .Regidx 4#5, false, 8))),
  (0x12000073#32, .Make_instruction_S (.SFENCE_VMA (.Regidx 0#5, .Regidx 0#5))),
  (0x12051263#32, .Make_instruction_B (.BTYPE (292#13, .Regidx 0#5, .Regidx 10#5, .BNE))),
  (0x120fb403#32, .Make_instruction_L (.LOAD (288#12, .Regidx 31#5, .Regidx 8#5, false, 8))),
  (0x12853023#32, .Make_instruction_S (.STORE (288#12, .Regidx 8#5, .Regidx 10#5, 8))),
  (0x128fb483#32, .Make_instruction_L (.LOAD (296#12, .Regidx 31#5, .Regidx 9#5, false, 8))),
  (0x12953423#32, .Make_instruction_S (.STORE (296#12, .Regidx 9#5, .Regidx 10#5, 8))),
  (0x130fb903#32, .Make_instruction_L (.LOAD (304#12, .Regidx 31#5, .Regidx 18#5, false, 8))),
  (0x13253823#32, .Make_instruction_S (.STORE (304#12, .Regidx 18#5, .Regidx 10#5, 8))),
  (0x13353c23#32, .Make_instruction_S (.STORE (312#12, .Regidx 19#5, .Regidx 10#5, 8))),
  (0x138fb983#32, .Make_instruction_L (.LOAD (312#12, .Regidx 31#5, .Regidx 19#5, false, 8))),
  (0x14068693#32, .Make_instruction_I (.ITYPE (320#12, .Regidx 13#5, .Regidx 13#5, .ADDI))),
  (0x140fba03#32, .Make_instruction_L (.LOAD (320#12, .Regidx 31#5, .Regidx 20#5, false, 8))),
  (0x14551e63#32, .Make_instruction_B (.BTYPE (348#13, .Regidx 5#5, .Regidx 10#5, .BNE))),
  (0x148fba83#32, .Make_instruction_L (.LOAD (328#12, .Regidx 31#5, .Regidx 21#5, false, 8))),
  (0x14c58593#32, .Make_instruction_I (.ITYPE (332#12, .Regidx 11#5, .Regidx 11#5, .ADDI))),
  (0x150fbb03#32, .Make_instruction_L (.LOAD (336#12, .Regidx 31#5, .Regidx 22#5, false, 8))),
  (0x15453023#32, .Make_instruction_S (.STORE (320#12, .Regidx 20#5, .Regidx 10#5, 8))),
  (0x15553423#32, .Make_instruction_S (.STORE (328#12, .Regidx 21#5, .Regidx 10#5, 8))),
  (0x15653823#32, .Make_instruction_S (.STORE (336#12, .Regidx 22#5, .Regidx 10#5, 8))),
  (0x15753c23#32, .Make_instruction_S (.STORE (344#12, .Regidx 23#5, .Regidx 10#5, 8))),
  (0x158fbb83#32, .Make_instruction_L (.LOAD (344#12, .Regidx 31#5, .Regidx 23#5, false, 8))),
  (0x15c080e7#32, .Make_instruction_J (.JALR (348#12, .Regidx 1#5, .Regidx 1#5))),
  (0x160fbc03#32, .Make_instruction_L (.LOAD (352#12, .Regidx 31#5, .Regidx 24#5, false, 8))),
  (0x168fbc83#32, .Make_instruction_L (.LOAD (360#12, .Regidx 31#5, .Regidx 25#5, false, 8))),
  (0x170fbd03#32, .Make_instruction_L (.LOAD (368#12, .Regidx 31#5, .Regidx 26#5, false, 8))),
  (0x17830313#32, .Make_instruction_I (.ITYPE (376#12, .Regidx 6#5, .Regidx 6#5, .ADDI))),
  (0x17853023#32, .Make_instruction_S (.STORE (352#12, .Regidx 24#5, .Regidx 10#5, 8))),
  (0x178fbd83#32, .Make_instruction_L (.LOAD (376#12, .Regidx 31#5, .Regidx 27#5, false, 8))),
  (0x17953423#32, .Make_instruction_S (.STORE (360#12, .Regidx 25#5, .Regidx 10#5, 8))),
  (0x17a53823#32, .Make_instruction_S (.STORE (368#12, .Regidx 26#5, .Regidx 10#5, 8))),
  (0x17b53c23#32, .Make_instruction_S (.STORE (376#12, .Regidx 27#5, .Regidx 10#5, 8))),
  (0x18001073#32, .Make_instruction_C (.CSRReg (384#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (0x180fb503#32, .Make_instruction_L (.LOAD (384#12, .Regidx 31#5, .Regidx 10#5, false, 8))),
  (0x185fb023#32, .Make_instruction_S (.STORE (384#12, .Regidx 5#5, .Regidx 31#5, 8))),
  (0x185fb423#32, .Make_instruction_S (.STORE (392#12, .Regidx 5#5, .Regidx 31#5, 8))),
  (0x1c029263#32, .Make_instruction_B (.BTYPE (452#13, .Regidx 0#5, .Regidx 5#5, .BNE))),
  (0x1c029663#32, .Make_instruction_B (.BTYPE (460#13, .Regidx 0#5, .Regidx 5#5, .BNE))),
  (0x1c029a63#32, .Make_instruction_B (.BTYPE (468#13, .Regidx 0#5, .Regidx 5#5, .BNE))),
  (0x1e428293#32, .Make_instruction_I (.ITYPE (484#12, .Regidx 5#5, .Regidx 5#5, .ADDI))),
  (0x20000293#32, .Make_instruction_I (.ITYPE (512#12, .Regidx 0#5, .Regidx 5#5, .ADDI))),
  (0x2010029b#32, .Make_instruction_A (.ADDIW (513#12, .Regidx 0#5, .Regidx 5#5))),
  (0x2010059b#32, .Make_instruction_A (.ADDIW (513#12, .Regidx 0#5, .Regidx 11#5))),
  (0x30001073#32, .Make_instruction_C (.CSRReg (768#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (0x30047073#32, .Make_instruction_C (.CSRImm (768#12, 8#5, .Regidx 0#5, .CSRRC))),
  (0x30200073#32, .Make_instruction_M (.MRET ())),
  (0x30201073#32, .Make_instruction_C (.CSRReg (770#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (0x30301073#32, .Make_instruction_C (.CSRReg (771#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (0x30429073#32, .Make_instruction_C (.CSRReg (772#12, .Regidx 5#5, .Regidx 0#5, .CSRRW))),
  (0x30529073#32, .Make_instruction_C (.CSRReg (773#12, .Regidx 5#5, .Regidx 0#5, .CSRRW))),
  (0x30531073#32, .Make_instruction_C (.CSRReg (773#12, .Regidx 6#5, .Regidx 0#5, .CSRRW))),
  (0x30601073#32, .Make_instruction_C (.CSRReg (774#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (0x30a01073#32, .Make_instruction_C (.CSRReg (778#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (0x3333031b#32, .Make_instruction_A (.ADDIW (819#12, .Regidx 6#5, .Regidx 6#5))),
  (0x340022f3#32, .Make_instruction_C (.CSRReg (832#12, .Regidx 0#5, .Regidx 5#5, .CSRRS))),
  (0x34051073#32, .Make_instruction_C (.CSRReg (832#12, .Regidx 10#5, .Regidx 0#5, .CSRRW))),
  (0x340f9ff3#32, .Make_instruction_C (.CSRReg (832#12, .Regidx 31#5, .Regidx 31#5, .CSRRW))),
  (0x341022f3#32, .Make_instruction_C (.CSRReg (833#12, .Regidx 0#5, .Regidx 5#5, .CSRRS))),
  (0x34129073#32, .Make_instruction_C (.CSRReg (833#12, .Regidx 5#5, .Regidx 0#5, .CSRRW))),
  (0x34201073#32, .Make_instruction_C (.CSRReg (834#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (0x342022f3#32, .Make_instruction_C (.CSRReg (834#12, .Regidx 0#5, .Regidx 5#5, .CSRRS))),
  (0x34301073#32, .Make_instruction_C (.CSRReg (835#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (0x343022f3#32, .Make_instruction_C (.CSRReg (835#12, .Regidx 0#5, .Regidx 5#5, .CSRRS))),
  (0x3a001073#32, .Make_instruction_C (.CSRReg (928#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (0x3a0022f3#32, .Make_instruction_C (.CSRReg (928#12, .Regidx 0#5, .Regidx 5#5, .CSRRS))),
  (0x3a029073#32, .Make_instruction_C (.CSRReg (928#12, .Regidx 5#5, .Regidx 0#5, .CSRRW))),
  (0x3a201073#32, .Make_instruction_C (.CSRReg (930#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (0x3a2022f3#32, .Make_instruction_C (.CSRReg (930#12, .Regidx 0#5, .Regidx 5#5, .CSRRS))),
  (0x3b059073#32, .Make_instruction_C (.CSRReg (944#12, .Regidx 11#5, .Regidx 0#5, .CSRRW))),
  (0x3b161073#32, .Make_instruction_C (.CSRReg (945#12, .Regidx 12#5, .Regidx 0#5, .CSRRW))),
  (0x40a585b3#32, .Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 11#5, .Regidx 11#5, .SUB))),
  (0x5553031b#32, .Make_instruction_A (.ADDIW (1365#12, .Regidx 6#5, .Regidx 6#5))),
  (0x674080e7#32, .Make_instruction_J (.JALR (1652#12, .Regidx 1#5, .Regidx 1#5))),
  (0x6806869b#32, .Make_instruction_A (.ADDIW (1664#12, .Regidx 13#5, .Regidx 13#5))),
  (0x710080e7#32, .Make_instruction_J (.JALR (1808#12, .Regidx 1#5, .Regidx 1#5))),
  (0x764080e7#32, .Make_instruction_J (.JALR (1892#12, .Regidx 1#5, .Regidx 1#5))),
  (0x7a4010ef#32, .Make_instruction_J (.JAL (6052#21, .Regidx 1#5))),
  (0x948080e7#32, .Make_instruction_J (.JALR (2376#12, .Regidx 1#5, .Regidx 1#5))),
  (0xb0201073#32, .Make_instruction_C (.CSRReg (2818#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (0xbc9ff06f#32, .Make_instruction_J (.JAL (2096072#21, .Regidx 0#5))),
  (0xf0028293#32, .Make_instruction_I (.ITYPE (3840#12, .Regidx 5#5, .Regidx 5#5, .ADDI))),
  (0xf14022f3#32, .Make_instruction_C (.CSRReg (3860#12, .Regidx 0#5, .Regidx 5#5, .CSRRS))),
  (0xf29ff06f#32, .Make_instruction_J (.JAL (2096936#21, .Regidx 0#5))),
  (0xf59ff06f#32, .Make_instruction_J (.JAL (2096984#21, .Regidx 0#5))),
  (0xf61ff06f#32, .Make_instruction_J (.JAL (2096992#21, .Regidx 0#5))),
  (0xf7c50513#32, .Make_instruction_I (.ITYPE (3964#12, .Regidx 10#5, .Regidx 10#5, .ADDI))),
  (0xf99ff06f#32, .Make_instruction_J (.JAL (2097048#21, .Regidx 0#5))),
  (0xfd1ff06f#32, .Make_instruction_J (.JAL (2097104#21, .Regidx 0#5))),
  (0xfe0296e3#32, .Make_instruction_B (.BTYPE (8172#13, .Regidx 0#5, .Regidx 5#5, .BNE))),
  (0xfe428293#32, .Make_instruction_I (.ITYPE (4068#12, .Regidx 5#5, .Regidx 5#5, .ADDI))),
  (0xff040413#32, .Make_instruction_I (.ITYPE (4080#12, .Regidx 8#5, .Regidx 8#5, .ADDI))),
  (0xff82b303#32, .Make_instruction_L (.LOAD (4088#12, .Regidx 5#5, .Regidx 6#5, false, 8))),
  (0xffb00993#32, .Make_instruction_I (.ITYPE (4091#12, .Regidx 0#5, .Regidx 19#5, .ADDI))),
  (0xfff28293#32, .Make_instruction_I (.ITYPE (4095#12, .Regidx 5#5, .Regidx 5#5, .ADDI)))]

theorem table_decodes : ∀ p ∈ table, ∀ u m, Mach u m → ext_decode p.1 u = .ok p.2 u := by
  unfold table
  refine List.forall_mem_cons.2 ⟨dec_0000006f, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00000097, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00000297, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00000317, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00000513, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00000993, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0000100f, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00001097, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_000012b7, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00002097, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00003337, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00005337, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00008067, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00008637, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00010913, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0002b303, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00040513, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00043283, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00050a63, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00051663, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00053283, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0005c303, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00090113, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00098593, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_000a0593, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_000a0993, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00100297, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_001002b7, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00100393, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00100417, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00100513, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00100517, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00100597, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00100697, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00150513, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00158593, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_001fb423, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00200393, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0025d593, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00265613, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_002fb823, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00300393, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_003fbc23, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00400393, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00428293, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00543023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_005fb023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0062a023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0062b023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00650023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0080006f, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00800293, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0082b983, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00853083, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_009896b7, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00a36333, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_00d30333, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0100006f, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0102ba03, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_01051513, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_01053103, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_01061613, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_01328533, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_01428533, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_014285b3, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_01629293, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_01659593, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_01800293, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_01853183, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_01861613, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_01911113, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_01b2b023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_020042b7, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0200c2b7, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_02030463, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_02053203, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_024fb023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_025fb423, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_026fb823, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_02730a63, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_027fbc23, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_02853283, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_02c080e7, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_03053303, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_03853383, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_04053403, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0410011b, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0416061b, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_04730663, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_04853483, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_048fb023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_049fb423, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_04afb823, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_04bfbc23, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_050080e7, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_05043503, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_05053503, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_05343823, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_05853583, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_06051063, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_06053603, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_06300513, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_06450513, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_06730e63, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_06853683, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_06cfb023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_06dfb423, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_06efb823, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_06ffbc23, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_07053703, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_07853783, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_08000293, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_08053803, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0810061b, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_08853883, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_09053903, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_090fb023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_091fb423, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_092fb823, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_093fbc23, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_09853983, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0a050513, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0a053a03, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0a853a83, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0b053b03, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0b4fb023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0b5fb423, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0b6fb823, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0b7fbc23, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0b853b83, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0c053c03, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0c458593, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0c730a63, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0c853c83, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0d053d03, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0d853d83, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0d8fb023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0d9fb423, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0dafb823, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0dbfbc23, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0e00006f, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0e053e03, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0e5fbc23, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0e853e83, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0f028293, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0f053f03, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0f853f83, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0fcfb023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0fdfb423, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_0fefb823, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_100fb083, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_10153023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_10253423, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_10353823, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_10453c23, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_10559e63, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_108fb103, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_10a01073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_110fb183, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_11428293, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_118fb203, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_12000073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_12051263, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_120fb403, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_12853023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_128fb483, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_12953423, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_130fb903, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_13253823, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_13353c23, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_138fb983, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_14068693, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_140fba03, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_14551e63, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_148fba83, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_14c58593, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_150fbb03, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_15453023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_15553423, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_15653823, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_15753c23, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_158fbb83, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_15c080e7, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_160fbc03, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_168fbc83, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_170fbd03, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_17830313, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_17853023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_178fbd83, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_17953423, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_17a53823, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_17b53c23, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_18001073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_180fb503, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_185fb023, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_185fb423, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_1c029263, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_1c029663, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_1c029a63, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_1e428293, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_20000293, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_2010029b, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_2010059b, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_30001073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_30047073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_30200073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_30201073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_30301073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_30429073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_30529073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_30531073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_30601073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_30a01073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_3333031b, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_340022f3, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_34051073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_340f9ff3, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_341022f3, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_34129073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_34201073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_342022f3, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_34301073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_343022f3, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_3a001073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_3a0022f3, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_3a029073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_3a201073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_3a2022f3, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_3b059073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_3b161073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_40a585b3, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_5553031b, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_674080e7, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_6806869b, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_710080e7, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_764080e7, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_7a4010ef, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_948080e7, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_b0201073, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_bc9ff06f, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_f0028293, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_f14022f3, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_f29ff06f, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_f59ff06f, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_f61ff06f, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_f7c50513, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_f99ff06f, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_fd1ff06f, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_fe0296e3, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_fe428293, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_ff040413, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_ff82b303, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_ffb00993, ?_⟩
  refine List.forall_mem_cons.2 ⟨dec_fff28293, ?_⟩
  exact fun _ h => nomatch h

end ClockSteps
