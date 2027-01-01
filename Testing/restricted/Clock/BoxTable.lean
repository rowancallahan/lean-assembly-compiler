/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- Written by gen_boxtable.py: the instruction at each of the 136 words of box.S. -/
import Restricted.BoxDec
import Restricted.BoxCode
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

def boxInstr : List instruction := [
  (.Make_instruction_C (.CSRImm (768#12, 8#5, .Regidx 0#5, .CSRRC))),
  (.Make_instruction_S (.STORE (256#12, .Regidx 1#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (264#12, .Regidx 2#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (272#12, .Regidx 3#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (280#12, .Regidx 4#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (288#12, .Regidx 8#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (296#12, .Regidx 9#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (304#12, .Regidx 18#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (312#12, .Regidx 19#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (320#12, .Regidx 20#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (328#12, .Regidx 21#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (336#12, .Regidx 22#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (344#12, .Regidx 23#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (352#12, .Regidx 24#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (360#12, .Regidx 25#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (368#12, .Regidx 26#5, .Regidx 10#5, 8))),
  (.Make_instruction_S (.STORE (376#12, .Regidx 27#5, .Regidx 10#5, 8))),
  (.Make_instruction_C (.CSRReg (832#12, .Regidx 10#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_U (.UTYPE (0#20, .Regidx 5#5, .AUIPC))),
  (.Make_instruction_I (.ITYPE (240#12, .Regidx 5#5, .Regidx 5#5, .ADDI))),
  (.Make_instruction_C (.CSRReg (773#12, .Regidx 5#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_C (.CSRReg (770#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_C (.CSRReg (771#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_C (.CSRReg (928#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_C (.CSRReg (930#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_S (.SHIFTIOP (2#6, .Regidx 11#5, .Regidx 11#5, .SRLI))),
  (.Make_instruction_S (.SHIFTIOP (2#6, .Regidx 12#5, .Regidx 12#5, .SRLI))),
  (.Make_instruction_C (.CSRReg (944#12, .Regidx 11#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_C (.CSRReg (945#12, .Regidx 12#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_U (.UTYPE (1#20, .Regidx 5#5, .LUI))),
  (.Make_instruction_I (.ITYPE (3840#12, .Regidx 5#5, .Regidx 5#5, .ADDI))),
  (.Make_instruction_C (.CSRReg (928#12, .Regidx 5#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_S (.SFENCE_VMA (.Regidx 0#5, .Regidx 0#5))),
  (.Make_instruction_C (.CSRReg (266#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_C (.CSRReg (384#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_C (.CSRReg (768#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_C (.CSRReg (774#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_I (.ITYPE (128#12, .Regidx 0#5, .Regidx 5#5, .ADDI))),
  (.Make_instruction_C (.CSRReg (772#12, .Regidx 5#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_U (.UTYPE (8204#20, .Regidx 5#5, .LUI))),
  (.Make_instruction_L (.LOAD (4088#12, .Regidx 5#5, .Regidx 6#5, false, 8))),
  (.Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 6#5, .Regidx 6#5, .ADD))),
  (.Make_instruction_U (.UTYPE (8196#20, .Regidx 5#5, .LUI))),
  (.Make_instruction_S (.STORE (0#12, .Regidx 6#5, .Regidx 5#5, 8))),
  (.Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 5#5, false, 8))),
  (.Make_instruction_C (.CSRReg (833#12, .Regidx 5#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_L (.LOAD (8#12, .Regidx 10#5, .Regidx 1#5, false, 8))),
  (.Make_instruction_L (.LOAD (16#12, .Regidx 10#5, .Regidx 2#5, false, 8))),
  (.Make_instruction_L (.LOAD (24#12, .Regidx 10#5, .Regidx 3#5, false, 8))),
  (.Make_instruction_L (.LOAD (32#12, .Regidx 10#5, .Regidx 4#5, false, 8))),
  (.Make_instruction_L (.LOAD (40#12, .Regidx 10#5, .Regidx 5#5, false, 8))),
  (.Make_instruction_L (.LOAD (48#12, .Regidx 10#5, .Regidx 6#5, false, 8))),
  (.Make_instruction_L (.LOAD (56#12, .Regidx 10#5, .Regidx 7#5, false, 8))),
  (.Make_instruction_L (.LOAD (64#12, .Regidx 10#5, .Regidx 8#5, false, 8))),
  (.Make_instruction_L (.LOAD (72#12, .Regidx 10#5, .Regidx 9#5, false, 8))),
  (.Make_instruction_L (.LOAD (88#12, .Regidx 10#5, .Regidx 11#5, false, 8))),
  (.Make_instruction_L (.LOAD (96#12, .Regidx 10#5, .Regidx 12#5, false, 8))),
  (.Make_instruction_L (.LOAD (104#12, .Regidx 10#5, .Regidx 13#5, false, 8))),
  (.Make_instruction_L (.LOAD (112#12, .Regidx 10#5, .Regidx 14#5, false, 8))),
  (.Make_instruction_L (.LOAD (120#12, .Regidx 10#5, .Regidx 15#5, false, 8))),
  (.Make_instruction_L (.LOAD (128#12, .Regidx 10#5, .Regidx 16#5, false, 8))),
  (.Make_instruction_L (.LOAD (136#12, .Regidx 10#5, .Regidx 17#5, false, 8))),
  (.Make_instruction_L (.LOAD (144#12, .Regidx 10#5, .Regidx 18#5, false, 8))),
  (.Make_instruction_L (.LOAD (152#12, .Regidx 10#5, .Regidx 19#5, false, 8))),
  (.Make_instruction_L (.LOAD (160#12, .Regidx 10#5, .Regidx 20#5, false, 8))),
  (.Make_instruction_L (.LOAD (168#12, .Regidx 10#5, .Regidx 21#5, false, 8))),
  (.Make_instruction_L (.LOAD (176#12, .Regidx 10#5, .Regidx 22#5, false, 8))),
  (.Make_instruction_L (.LOAD (184#12, .Regidx 10#5, .Regidx 23#5, false, 8))),
  (.Make_instruction_L (.LOAD (192#12, .Regidx 10#5, .Regidx 24#5, false, 8))),
  (.Make_instruction_L (.LOAD (200#12, .Regidx 10#5, .Regidx 25#5, false, 8))),
  (.Make_instruction_L (.LOAD (208#12, .Regidx 10#5, .Regidx 26#5, false, 8))),
  (.Make_instruction_L (.LOAD (216#12, .Regidx 10#5, .Regidx 27#5, false, 8))),
  (.Make_instruction_L (.LOAD (224#12, .Regidx 10#5, .Regidx 28#5, false, 8))),
  (.Make_instruction_L (.LOAD (232#12, .Regidx 10#5, .Regidx 29#5, false, 8))),
  (.Make_instruction_L (.LOAD (240#12, .Regidx 10#5, .Regidx 30#5, false, 8))),
  (.Make_instruction_L (.LOAD (248#12, .Regidx 10#5, .Regidx 31#5, false, 8))),
  (.Make_instruction_L (.LOAD (80#12, .Regidx 10#5, .Regidx 10#5, false, 8))),
  (.Make_instruction_M (.MRET ())),
  (.Make_instruction_C (.CSRReg (832#12, .Regidx 31#5, .Regidx 31#5, .CSRRW))),
  (.Make_instruction_S (.STORE (8#12, .Regidx 1#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (16#12, .Regidx 2#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (24#12, .Regidx 3#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (32#12, .Regidx 4#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (40#12, .Regidx 5#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (48#12, .Regidx 6#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (56#12, .Regidx 7#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (64#12, .Regidx 8#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (72#12, .Regidx 9#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (80#12, .Regidx 10#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (88#12, .Regidx 11#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (96#12, .Regidx 12#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (104#12, .Regidx 13#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (112#12, .Regidx 14#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (120#12, .Regidx 15#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (128#12, .Regidx 16#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (136#12, .Regidx 17#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (144#12, .Regidx 18#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (152#12, .Regidx 19#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (160#12, .Regidx 20#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (168#12, .Regidx 21#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (176#12, .Regidx 22#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (184#12, .Regidx 23#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (192#12, .Regidx 24#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (200#12, .Regidx 25#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (208#12, .Regidx 26#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (216#12, .Regidx 27#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (224#12, .Regidx 28#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (232#12, .Regidx 29#5, .Regidx 31#5, 8))),
  (.Make_instruction_S (.STORE (240#12, .Regidx 30#5, .Regidx 31#5, 8))),
  (.Make_instruction_C (.CSRReg (832#12, .Regidx 0#5, .Regidx 5#5, .CSRRS))),
  (.Make_instruction_S (.STORE (248#12, .Regidx 5#5, .Regidx 31#5, 8))),
  (.Make_instruction_C (.CSRReg (833#12, .Regidx 0#5, .Regidx 5#5, .CSRRS))),
  (.Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 31#5, 8))),
  (.Make_instruction_C (.CSRReg (834#12, .Regidx 0#5, .Regidx 5#5, .CSRRS))),
  (.Make_instruction_S (.STORE (384#12, .Regidx 5#5, .Regidx 31#5, 8))),
  (.Make_instruction_C (.CSRReg (835#12, .Regidx 0#5, .Regidx 5#5, .CSRRS))),
  (.Make_instruction_S (.STORE (392#12, .Regidx 5#5, .Regidx 31#5, 8))),
  (.Make_instruction_L (.LOAD (256#12, .Regidx 31#5, .Regidx 1#5, false, 8))),
  (.Make_instruction_L (.LOAD (264#12, .Regidx 31#5, .Regidx 2#5, false, 8))),
  (.Make_instruction_L (.LOAD (272#12, .Regidx 31#5, .Regidx 3#5, false, 8))),
  (.Make_instruction_L (.LOAD (280#12, .Regidx 31#5, .Regidx 4#5, false, 8))),
  (.Make_instruction_L (.LOAD (288#12, .Regidx 31#5, .Regidx 8#5, false, 8))),
  (.Make_instruction_L (.LOAD (296#12, .Regidx 31#5, .Regidx 9#5, false, 8))),
  (.Make_instruction_L (.LOAD (304#12, .Regidx 31#5, .Regidx 18#5, false, 8))),
  (.Make_instruction_L (.LOAD (312#12, .Regidx 31#5, .Regidx 19#5, false, 8))),
  (.Make_instruction_L (.LOAD (320#12, .Regidx 31#5, .Regidx 20#5, false, 8))),
  (.Make_instruction_L (.LOAD (328#12, .Regidx 31#5, .Regidx 21#5, false, 8))),
  (.Make_instruction_L (.LOAD (336#12, .Regidx 31#5, .Regidx 22#5, false, 8))),
  (.Make_instruction_L (.LOAD (344#12, .Regidx 31#5, .Regidx 23#5, false, 8))),
  (.Make_instruction_L (.LOAD (352#12, .Regidx 31#5, .Regidx 24#5, false, 8))),
  (.Make_instruction_L (.LOAD (360#12, .Regidx 31#5, .Regidx 25#5, false, 8))),
  (.Make_instruction_L (.LOAD (368#12, .Regidx 31#5, .Regidx 26#5, false, 8))),
  (.Make_instruction_L (.LOAD (376#12, .Regidx 31#5, .Regidx 27#5, false, 8))),
  (.Make_instruction_L (.LOAD (384#12, .Regidx 31#5, .Regidx 10#5, false, 8))),
  (.Make_instruction_C (.CSRReg (928#12, .Regidx 0#5, .Regidx 0#5, .CSRRW))),
  (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))]

theorem boxInstr_length : boxInstr.length = 136 := by rfl

theorem box_decodes (k : Nat) (hk : k < boxCode.length) (u : St) (m : BitVec 64) (h : Mach u m) :
    ext_decode boxCode[k] u = .ok (boxInstr[k]'(by rw [boxInstr_length]; exact hk)) u := by
  match k, hk with
  | 0, _ => exact dec_30047073 u m h
  | 1, _ => exact dec_10153023 u m h
  | 2, _ => exact dec_10253423 u m h
  | 3, _ => exact dec_10353823 u m h
  | 4, _ => exact dec_10453c23 u m h
  | 5, _ => exact dec_12853023 u m h
  | 6, _ => exact dec_12953423 u m h
  | 7, _ => exact dec_13253823 u m h
  | 8, _ => exact dec_13353c23 u m h
  | 9, _ => exact dec_15453023 u m h
  | 10, _ => exact dec_15553423 u m h
  | 11, _ => exact dec_15653823 u m h
  | 12, _ => exact dec_15753c23 u m h
  | 13, _ => exact dec_17853023 u m h
  | 14, _ => exact dec_17953423 u m h
  | 15, _ => exact dec_17a53823 u m h
  | 16, _ => exact dec_17b53c23 u m h
  | 17, _ => exact dec_34051073 u m h
  | 18, _ => exact dec_00000297 u m h
  | 19, _ => exact dec_0f028293 u m h
  | 20, _ => exact dec_30529073 u m h
  | 21, _ => exact dec_30201073 u m h
  | 22, _ => exact dec_30301073 u m h
  | 23, _ => exact dec_3a001073 u m h
  | 24, _ => exact dec_3a201073 u m h
  | 25, _ => exact dec_0025d593 u m h
  | 26, _ => exact dec_00265613 u m h
  | 27, _ => exact dec_3b059073 u m h
  | 28, _ => exact dec_3b161073 u m h
  | 29, _ => exact dec_000012b7 u m h
  | 30, _ => exact dec_f0028293 u m h
  | 31, _ => exact dec_3a029073 u m h
  | 32, _ => exact dec_12000073 u m h
  | 33, _ => exact dec_10a01073 u m h
  | 34, _ => exact dec_18001073 u m h
  | 35, _ => exact dec_30001073 u m h
  | 36, _ => exact dec_30601073 u m h
  | 37, _ => exact dec_08000293 u m h
  | 38, _ => exact dec_30429073 u m h
  | 39, _ => exact dec_0200c2b7 u m h
  | 40, _ => exact dec_ff82b303 u m h
  | 41, _ => exact dec_00d30333 u m h
  | 42, _ => exact dec_020042b7 u m h
  | 43, _ => exact dec_0062b023 u m h
  | 44, _ => exact dec_00053283 u m h
  | 45, _ => exact dec_34129073 u m h
  | 46, _ => exact dec_00853083 u m h
  | 47, _ => exact dec_01053103 u m h
  | 48, _ => exact dec_01853183 u m h
  | 49, _ => exact dec_02053203 u m h
  | 50, _ => exact dec_02853283 u m h
  | 51, _ => exact dec_03053303 u m h
  | 52, _ => exact dec_03853383 u m h
  | 53, _ => exact dec_04053403 u m h
  | 54, _ => exact dec_04853483 u m h
  | 55, _ => exact dec_05853583 u m h
  | 56, _ => exact dec_06053603 u m h
  | 57, _ => exact dec_06853683 u m h
  | 58, _ => exact dec_07053703 u m h
  | 59, _ => exact dec_07853783 u m h
  | 60, _ => exact dec_08053803 u m h
  | 61, _ => exact dec_08853883 u m h
  | 62, _ => exact dec_09053903 u m h
  | 63, _ => exact dec_09853983 u m h
  | 64, _ => exact dec_0a053a03 u m h
  | 65, _ => exact dec_0a853a83 u m h
  | 66, _ => exact dec_0b053b03 u m h
  | 67, _ => exact dec_0b853b83 u m h
  | 68, _ => exact dec_0c053c03 u m h
  | 69, _ => exact dec_0c853c83 u m h
  | 70, _ => exact dec_0d053d03 u m h
  | 71, _ => exact dec_0d853d83 u m h
  | 72, _ => exact dec_0e053e03 u m h
  | 73, _ => exact dec_0e853e83 u m h
  | 74, _ => exact dec_0f053f03 u m h
  | 75, _ => exact dec_0f853f83 u m h
  | 76, _ => exact dec_05053503 u m h
  | 77, _ => exact dec_30200073 u m h
  | 78, _ => exact dec_340f9ff3 u m h
  | 79, _ => exact dec_001fb423 u m h
  | 80, _ => exact dec_002fb823 u m h
  | 81, _ => exact dec_003fbc23 u m h
  | 82, _ => exact dec_024fb023 u m h
  | 83, _ => exact dec_025fb423 u m h
  | 84, _ => exact dec_026fb823 u m h
  | 85, _ => exact dec_027fbc23 u m h
  | 86, _ => exact dec_048fb023 u m h
  | 87, _ => exact dec_049fb423 u m h
  | 88, _ => exact dec_04afb823 u m h
  | 89, _ => exact dec_04bfbc23 u m h
  | 90, _ => exact dec_06cfb023 u m h
  | 91, _ => exact dec_06dfb423 u m h
  | 92, _ => exact dec_06efb823 u m h
  | 93, _ => exact dec_06ffbc23 u m h
  | 94, _ => exact dec_090fb023 u m h
  | 95, _ => exact dec_091fb423 u m h
  | 96, _ => exact dec_092fb823 u m h
  | 97, _ => exact dec_093fbc23 u m h
  | 98, _ => exact dec_0b4fb023 u m h
  | 99, _ => exact dec_0b5fb423 u m h
  | 100, _ => exact dec_0b6fb823 u m h
  | 101, _ => exact dec_0b7fbc23 u m h
  | 102, _ => exact dec_0d8fb023 u m h
  | 103, _ => exact dec_0d9fb423 u m h
  | 104, _ => exact dec_0dafb823 u m h
  | 105, _ => exact dec_0dbfbc23 u m h
  | 106, _ => exact dec_0fcfb023 u m h
  | 107, _ => exact dec_0fdfb423 u m h
  | 108, _ => exact dec_0fefb823 u m h
  | 109, _ => exact dec_340022f3 u m h
  | 110, _ => exact dec_0e5fbc23 u m h
  | 111, _ => exact dec_341022f3 u m h
  | 112, _ => exact dec_005fb023 u m h
  | 113, _ => exact dec_342022f3 u m h
  | 114, _ => exact dec_185fb023 u m h
  | 115, _ => exact dec_343022f3 u m h
  | 116, _ => exact dec_185fb423 u m h
  | 117, _ => exact dec_100fb083 u m h
  | 118, _ => exact dec_108fb103 u m h
  | 119, _ => exact dec_110fb183 u m h
  | 120, _ => exact dec_118fb203 u m h
  | 121, _ => exact dec_120fb403 u m h
  | 122, _ => exact dec_128fb483 u m h
  | 123, _ => exact dec_130fb903 u m h
  | 124, _ => exact dec_138fb983 u m h
  | 125, _ => exact dec_140fba03 u m h
  | 126, _ => exact dec_148fba83 u m h
  | 127, _ => exact dec_150fbb03 u m h
  | 128, _ => exact dec_158fbb83 u m h
  | 129, _ => exact dec_160fbc03 u m h
  | 130, _ => exact dec_168fbc83 u m h
  | 131, _ => exact dec_170fbd03 u m h
  | 132, _ => exact dec_178fbd83 u m h
  | 133, _ => exact dec_180fb503 u m h
  | 134, _ => exact dec_3a001073 u m h
  | 135, _ => exact dec_00008067 u m h
  | n + 136, h => exact absurd h (by simp [boxCode])

end Restricted
