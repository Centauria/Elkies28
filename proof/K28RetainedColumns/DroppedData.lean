import FullData.ExactInput

/- Generated from the independently audited 307 zero original columns. -/
namespace Elkies28.K28RetainedColumns

open Elkies28.FlatLead

private def droppedOriginalPage (p : Nat) : Nat :=
  if p < 2 then
        if p < 1 then
                0x8326417120ae503948162c0af60575013f807d3fee1fee0fecb7f0cbf7c1f8dcfb947dc03eb39f26ef89a7c31be0a1f034f7f37a95bd1a5e72ef24e7782bbb4dda46ec3375cebaca1d530e87d740639b31c86ce41e71e538b4dbbeadddc6eb6b73b1b6f6db786bf735979ac32d5d56acf3472d9eacc6fa61a2302f17660ba13589c2c0615dc4a336
              else
                0x94c74a306503927f9937cc9b4e4d6b26909338c97be4b5d2518927dc8fae471f237091adc8b7e43ef21ce90e4c849641e320c78f89c7c4a3df31e978f0c47452384f1b2a8d6f4698e326d18898c2245ffa2d8d15dc8acbc514a281913398907c463a1f1b0f708744437f61b0b0c278604c2c8615e70a2b8511c27ea11e3086a83eec1ec20ef906df
      else
        if p < 3 then
                0xa3a8d1cc28d9546bfa351d19ee8beb452ea1f5d0ea684ef424da0f9d073a838f4183a0bf505d682e9410ba06e5026281193f419f73cfb167b093cbd9e244ec7675833aaa9d4f4e586715138259c07cdef66f6737a89bcccd6d26a4d34949a13cccf665cf32b098fbcc66a627531319840cbfbe5ec52f4a97764bb2e5c432dc696c8cb09e54b329b0
              else
                if p < 4 then
                          0xad90d6bfab3cf59e3acb2d64bab23158ffac2c56146afaf56a8aaf055766ab15557faaae55542aa755509aa6555262a8d5545daa2854fcaa7dd5367a99454c3aa479523aa89fd44daa15f4feba7f553f9e9eeb4ee5a77053a7a9cf14dd9a6bbd33ee990d4c4da5fb52cea96674b2ba59552c5a95454a01a4d7524b2922748a1a426d200a8fdd4758
                        else
                          0x5a8d6d36d6976b4a85a36ad15d68adb442d9eb6cf01677bb3a859aa6cc8965a7b2cfd93a2c8936354b1a2d8b9ec559627db0c65851ec1af60afb0195809ebfad5fc9af95d7c12be055eedaf71d7b1ebd815e68af23d771eba715d29ae62572e6b95b5be6adb9d6d66b6ad5b44

/-- The 307 original indices which are being deleted, packed in 17-bit slots. -/
def droppedOriginalCode (j : Nat) : Nat :=
  if j < 307 then slot (droppedOriginalPage (j / 64)) 17 (j % 64) else 0

/-- A binary search tree over the sorted dropped indices; 307 is the miss code.
The audited checks below, rather than this implementation choice, establish semantics. -/
def droppedIndexCode (c : Nat) : Nat :=
    if c < 79795 then
      if c < 68647 then
        if c < 62569 then
          if c < 56685 then
            if c < 53078 then
              if c < 47635 then
                if c < 45080 then
                  if c < 44770 then
                    if c = 41782 then 0 else 307
                  else
                    if c = 44770 then 1 else 307
                else
                  if c < 45368 then
                    if c = 45080 then 2 else 307
                  else
                    if c = 45368 then 3 else 307
              else
                if c < 49340 then
                  if c < 47920 then
                    if c = 47635 then 4 else 307
                  else
                    if c = 47920 then 5 else 307
                else
                  if c < 49988 then
                    if c = 49340 then 6 else 307
                  else
                    if c < 50938 then
                      if c = 49988 then 7 else 307
                    else
                      if c = 50938 then 8 else 307
            else
              if c < 54878 then
                if c < 54686 then
                  if c < 53707 then
                    if c = 53078 then 9 else 307
                  else
                    if c = 53707 then 10 else 307
                else
                  if c < 54741 then
                    if c = 54686 then 11 else 307
                  else
                    if c < 54809 then
                      if c = 54741 then 12 else 307
                    else
                      if c = 54809 then 13 else 307
              else
                if c < 56184 then
                  if c < 55278 then
                    if c = 54878 then 14 else 307
                  else
                    if c = 55278 then 15 else 307
                else
                  if c < 56187 then
                    if c = 56184 then 16 else 307
                  else
                    if c < 56556 then
                      if c = 56187 then 17 else 307
                    else
                      if c = 56556 then 18 else 307
          else
            if c < 59517 then
              if c < 58314 then
                if c < 56821 then
                  if c < 56796 then
                    if c = 56685 then 19 else 307
                  else
                    if c = 56796 then 20 else 307
                else
                  if c < 58067 then
                    if c = 56821 then 21 else 307
                  else
                    if c = 58067 then 22 else 307
              else
                if c < 58422 then
                  if c < 58398 then
                    if c = 58314 then 23 else 307
                  else
                    if c = 58398 then 24 else 307
                else
                  if c < 59084 then
                    if c = 58422 then 25 else 307
                  else
                    if c < 59404 then
                      if c = 59084 then 26 else 307
                    else
                      if c = 59404 then 27 else 307
            else
              if c < 60707 then
                if c < 60200 then
                  if c < 60056 then
                    if c = 59517 then 28 else 307
                  else
                    if c = 60056 then 29 else 307
                else
                  if c < 60317 then
                    if c = 60200 then 30 else 307
                  else
                    if c < 60467 then
                      if c = 60317 then 31 else 307
                    else
                      if c = 60467 then 32 else 307
              else
                if c < 61189 then
                  if c < 61139 then
                    if c = 60707 then 33 else 307
                  else
                    if c = 61139 then 34 else 307
                else
                  if c < 62030 then
                    if c = 61189 then 35 else 307
                  else
                    if c < 62359 then
                      if c = 62030 then 36 else 307
                    else
                      if c = 62359 then 37 else 307
        else
          if c < 66234 then
            if c < 64384 then
              if c < 63528 then
                if c < 63475 then
                  if c < 62763 then
                    if c = 62569 then 38 else 307
                  else
                    if c = 62763 then 39 else 307
                else
                  if c < 63514 then
                    if c = 63475 then 40 else 307
                  else
                    if c = 63514 then 41 else 307
              else
                if c < 63642 then
                  if c < 63587 then
                    if c = 63528 then 42 else 307
                  else
                    if c = 63587 then 43 else 307
                else
                  if c < 63799 then
                    if c = 63642 then 44 else 307
                  else
                    if c < 64206 then
                      if c = 63799 then 45 else 307
                    else
                      if c = 64206 then 46 else 307
            else
              if c < 65227 then
                if c < 64622 then
                  if c < 64404 then
                    if c = 64384 then 47 else 307
                  else
                    if c = 64404 then 48 else 307
                else
                  if c < 65008 then
                    if c = 64622 then 49 else 307
                  else
                    if c < 65049 then
                      if c = 65008 then 50 else 307
                    else
                      if c = 65049 then 51 else 307
              else
                if c < 65464 then
                  if c < 65392 then
                    if c = 65227 then 52 else 307
                  else
                    if c = 65392 then 53 else 307
                else
                  if c < 65786 then
                    if c = 65464 then 54 else 307
                  else
                    if c < 65855 then
                      if c = 65786 then 55 else 307
                    else
                      if c = 65855 then 56 else 307
          else
            if c < 67504 then
              if c < 66930 then
                if c < 66245 then
                  if c < 66237 then
                    if c = 66234 then 57 else 307
                  else
                    if c = 66237 then 58 else 307
                else
                  if c < 66452 then
                    if c = 66245 then 59 else 307
                  else
                    if c = 66452 then 60 else 307
              else
                if c < 67148 then
                  if c < 67012 then
                    if c = 66930 then 61 else 307
                  else
                    if c = 67012 then 62 else 307
                else
                  if c < 67295 then
                    if c = 67148 then 63 else 307
                  else
                    if c < 67452 then
                      if c = 67295 then 64 else 307
                    else
                      if c = 67452 then 65 else 307
            else
              if c < 68131 then
                if c < 67690 then
                  if c < 67549 then
                    if c = 67504 then 66 else 307
                  else
                    if c = 67549 then 67 else 307
                else
                  if c < 67825 then
                    if c = 67690 then 68 else 307
                  else
                    if c < 68090 then
                      if c = 67825 then 69 else 307
                    else
                      if c = 68090 then 70 else 307
              else
                if c < 68339 then
                  if c < 68139 then
                    if c = 68131 then 71 else 307
                  else
                    if c = 68139 then 72 else 307
                else
                  if c < 68385 then
                    if c = 68339 then 73 else 307
                  else
                    if c < 68617 then
                      if c = 68385 then 74 else 307
                    else
                      if c = 68617 then 75 else 307
      else
        if c < 74731 then
          if c < 72414 then
            if c < 70668 then
              if c < 69488 then
                if c < 69117 then
                  if c < 68997 then
                    if c = 68647 then 76 else 307
                  else
                    if c = 68997 then 77 else 307
                else
                  if c < 69256 then
                    if c = 69117 then 78 else 307
                  else
                    if c = 69256 then 79 else 307
              else
                if c < 70030 then
                  if c < 69517 then
                    if c = 69488 then 80 else 307
                  else
                    if c = 69517 then 81 else 307
                else
                  if c < 70159 then
                    if c = 70030 then 82 else 307
                  else
                    if c < 70457 then
                      if c = 70159 then 83 else 307
                    else
                      if c = 70457 then 84 else 307
            else
              if c < 71678 then
                if c < 71063 then
                  if c < 70738 then
                    if c = 70668 then 85 else 307
                  else
                    if c = 70738 then 86 else 307
                else
                  if c < 71132 then
                    if c = 71063 then 87 else 307
                  else
                    if c < 71366 then
                      if c = 71132 then 88 else 307
                    else
                      if c = 71366 then 89 else 307
              else
                if c < 71817 then
                  if c < 71748 then
                    if c = 71678 then 90 else 307
                  else
                    if c = 71748 then 91 else 307
                else
                  if c < 71990 then
                    if c = 71817 then 92 else 307
                  else
                    if c < 72291 then
                      if c = 71990 then 93 else 307
                    else
                      if c = 72291 then 94 else 307
          else
            if c < 73927 then
              if c < 73240 then
                if c < 72743 then
                  if c < 72490 then
                    if c = 72414 then 95 else 307
                  else
                    if c = 72490 then 96 else 307
                else
                  if c < 72980 then
                    if c = 72743 then 97 else 307
                  else
                    if c = 72980 then 98 else 307
              else
                if c < 73465 then
                  if c < 73367 then
                    if c = 73240 then 99 else 307
                  else
                    if c = 73367 then 100 else 307
                else
                  if c < 73490 then
                    if c = 73465 then 101 else 307
                  else
                    if c < 73491 then
                      if c = 73490 then 102 else 307
                    else
                      if c = 73491 then 103 else 307
            else
              if c < 74231 then
                if c < 74021 then
                  if c < 73969 then
                    if c = 73927 then 104 else 307
                  else
                    if c = 73969 then 105 else 307
                else
                  if c < 74185 then
                    if c = 74021 then 106 else 307
                  else
                    if c < 74190 then
                      if c = 74185 then 107 else 307
                    else
                      if c = 74190 then 108 else 307
              else
                if c < 74587 then
                  if c < 74463 then
                    if c = 74231 then 109 else 307
                  else
                    if c = 74463 then 110 else 307
                else
                  if c < 74608 then
                    if c = 74587 then 111 else 307
                  else
                    if c < 74639 then
                      if c = 74608 then 112 else 307
                    else
                      if c = 74639 then 113 else 307
        else
          if c < 77345 then
            if c < 75513 then
              if c < 75247 then
                if c < 75032 then
                  if c < 75003 then
                    if c = 74731 then 114 else 307
                  else
                    if c = 75003 then 115 else 307
                else
                  if c < 75182 then
                    if c = 75032 then 116 else 307
                  else
                    if c = 75182 then 117 else 307
              else
                if c < 75408 then
                  if c < 75377 then
                    if c = 75247 then 118 else 307
                  else
                    if c = 75377 then 119 else 307
                else
                  if c < 75445 then
                    if c = 75408 then 120 else 307
                  else
                    if c < 75475 then
                      if c = 75445 then 121 else 307
                    else
                      if c = 75475 then 122 else 307
            else
              if c < 76208 then
                if c < 75804 then
                  if c < 75769 then
                    if c = 75513 then 123 else 307
                  else
                    if c = 75769 then 124 else 307
                else
                  if c < 75969 then
                    if c = 75804 then 125 else 307
                  else
                    if c < 76174 then
                      if c = 75969 then 126 else 307
                    else
                      if c = 76174 then 127 else 307
              else
                if c < 76839 then
                  if c < 76377 then
                    if c = 76208 then 128 else 307
                  else
                    if c = 76377 then 129 else 307
                else
                  if c < 77201 then
                    if c = 76839 then 130 else 307
                  else
                    if c < 77254 then
                      if c = 77201 then 131 else 307
                    else
                      if c = 77254 then 132 else 307
          else
            if c < 78327 then
              if c < 77807 then
                if c < 77548 then
                  if c < 77515 then
                    if c = 77345 then 133 else 307
                  else
                    if c = 77515 then 134 else 307
                else
                  if c < 77642 then
                    if c = 77548 then 135 else 307
                  else
                    if c < 77666 then
                      if c = 77642 then 136 else 307
                    else
                      if c = 77666 then 137 else 307
              else
                if c < 78129 then
                  if c < 77953 then
                    if c = 77807 then 138 else 307
                  else
                    if c = 77953 then 139 else 307
                else
                  if c < 78138 then
                    if c = 78129 then 140 else 307
                  else
                    if c < 78234 then
                      if c = 78138 then 141 else 307
                    else
                      if c = 78234 then 142 else 307
            else
              if c < 78996 then
                if c < 78567 then
                  if c < 78512 then
                    if c = 78327 then 143 else 307
                  else
                    if c = 78512 then 144 else 307
                else
                  if c < 78653 then
                    if c = 78567 then 145 else 307
                  else
                    if c < 78887 then
                      if c = 78653 then 146 else 307
                    else
                      if c = 78887 then 147 else 307
              else
                if c < 79284 then
                  if c < 79142 then
                    if c = 78996 then 148 else 307
                  else
                    if c = 79142 then 149 else 307
                else
                  if c < 79769 then
                    if c = 79284 then 150 else 307
                  else
                    if c < 79784 then
                      if c = 79769 then 151 else 307
                    else
                      if c = 79784 then 152 else 307
    else
      if c < 87026 then
        if c < 83793 then
          if c < 82187 then
            if c < 80669 then
              if c < 80040 then
                if c < 79887 then
                  if c < 79805 then
                    if c = 79795 then 153 else 307
                  else
                    if c = 79805 then 154 else 307
                else
                  if c < 79909 then
                    if c = 79887 then 155 else 307
                  else
                    if c = 79909 then 156 else 307
              else
                if c < 80542 then
                  if c < 80225 then
                    if c = 80040 then 157 else 307
                  else
                    if c = 80225 then 158 else 307
                else
                  if c < 80554 then
                    if c = 80542 then 159 else 307
                  else
                    if c < 80577 then
                      if c = 80554 then 160 else 307
                    else
                      if c = 80577 then 161 else 307
            else
              if c < 81639 then
                if c < 81085 then
                  if c < 80968 then
                    if c = 80669 then 162 else 307
                  else
                    if c = 80968 then 163 else 307
                else
                  if c < 81284 then
                    if c = 81085 then 164 else 307
                  else
                    if c < 81605 then
                      if c = 81284 then 165 else 307
                    else
                      if c = 81605 then 166 else 307
              else
                if c < 82060 then
                  if c < 81729 then
                    if c = 81639 then 167 else 307
                  else
                    if c = 81729 then 168 else 307
                else
                  if c < 82072 then
                    if c = 82060 then 169 else 307
                  else
                    if c < 82140 then
                      if c = 82072 then 170 else 307
                    else
                      if c = 82140 then 171 else 307
          else
            if c < 82551 then
              if c < 82307 then
                if c < 82293 then
                  if c < 82292 then
                    if c = 82187 then 172 else 307
                  else
                    if c = 82292 then 173 else 307
                else
                  if c < 82302 then
                    if c = 82293 then 174 else 307
                  else
                    if c = 82302 then 175 else 307
              else
                if c < 82382 then
                  if c < 82375 then
                    if c = 82307 then 176 else 307
                  else
                    if c = 82375 then 177 else 307
                else
                  if c < 82419 then
                    if c = 82382 then 178 else 307
                  else
                    if c < 82509 then
                      if c = 82419 then 179 else 307
                    else
                      if c = 82509 then 180 else 307
            else
              if c < 83579 then
                if c < 82923 then
                  if c < 82857 then
                    if c = 82551 then 181 else 307
                  else
                    if c = 82857 then 182 else 307
                else
                  if c < 83246 then
                    if c = 82923 then 183 else 307
                  else
                    if c < 83445 then
                      if c = 83246 then 184 else 307
                    else
                      if c = 83445 then 185 else 307
              else
                if c < 83647 then
                  if c < 83619 then
                    if c = 83579 then 186 else 307
                  else
                    if c = 83619 then 187 else 307
                else
                  if c < 83658 then
                    if c = 83647 then 188 else 307
                  else
                    if c < 83760 then
                      if c = 83658 then 189 else 307
                    else
                      if c = 83760 then 190 else 307
        else
          if c < 85243 then
            if c < 84481 then
              if c < 84045 then
                if c < 83950 then
                  if c < 83800 then
                    if c = 83793 then 191 else 307
                  else
                    if c = 83800 then 192 else 307
                else
                  if c < 83970 then
                    if c = 83950 then 193 else 307
                  else
                    if c = 83970 then 194 else 307
              else
                if c < 84243 then
                  if c < 84129 then
                    if c = 84045 then 195 else 307
                  else
                    if c = 84129 then 196 else 307
                else
                  if c < 84268 then
                    if c = 84243 then 197 else 307
                  else
                    if c < 84398 then
                      if c = 84268 then 198 else 307
                    else
                      if c = 84398 then 199 else 307
            else
              if c < 84787 then
                if c < 84758 then
                  if c < 84642 then
                    if c = 84481 then 200 else 307
                  else
                    if c = 84642 then 201 else 307
                else
                  if c < 84778 then
                    if c = 84758 then 202 else 307
                  else
                    if c < 84779 then
                      if c = 84778 then 203 else 307
                    else
                      if c = 84779 then 204 else 307
              else
                if c < 84982 then
                  if c < 84794 then
                    if c = 84787 then 205 else 307
                  else
                    if c = 84794 then 206 else 307
                else
                  if c < 85069 then
                    if c = 84982 then 207 else 307
                  else
                    if c < 85126 then
                      if c = 85069 then 208 else 307
                    else
                      if c = 85126 then 209 else 307
          else
            if c < 85995 then
              if c < 85728 then
                if c < 85465 then
                  if c < 85367 then
                    if c = 85243 then 210 else 307
                  else
                    if c = 85367 then 211 else 307
                else
                  if c < 85624 then
                    if c = 85465 then 212 else 307
                  else
                    if c < 85662 then
                      if c = 85624 then 213 else 307
                    else
                      if c = 85662 then 214 else 307
              else
                if c < 85877 then
                  if c < 85733 then
                    if c = 85728 then 215 else 307
                  else
                    if c = 85733 then 216 else 307
                else
                  if c < 85991 then
                    if c = 85877 then 217 else 307
                  else
                    if c < 85994 then
                      if c = 85991 then 218 else 307
                    else
                      if c = 85994 then 219 else 307
            else
              if c < 86588 then
                if c < 86326 then
                  if c < 86191 then
                    if c = 85995 then 220 else 307
                  else
                    if c = 86191 then 221 else 307
                else
                  if c < 86335 then
                    if c = 86326 then 222 else 307
                  else
                    if c < 86586 then
                      if c = 86335 then 223 else 307
                    else
                      if c = 86586 then 224 else 307
              else
                if c < 86824 then
                  if c < 86798 then
                    if c = 86588 then 225 else 307
                  else
                    if c = 86798 then 226 else 307
                else
                  if c < 86887 then
                    if c = 86824 then 227 else 307
                  else
                    if c < 87022 then
                      if c = 86887 then 228 else 307
                    else
                      if c = 87022 then 229 else 307
      else
        if c < 89704 then
          if c < 88344 then
            if c < 87388 then
              if c < 87192 then
                if c < 87133 then
                  if c < 87120 then
                    if c = 87026 then 230 else 307
                  else
                    if c = 87120 then 231 else 307
                else
                  if c < 87146 then
                    if c = 87133 then 232 else 307
                  else
                    if c = 87146 then 233 else 307
              else
                if c < 87305 then
                  if c < 87242 then
                    if c = 87192 then 234 else 307
                  else
                    if c = 87242 then 235 else 307
                else
                  if c < 87354 then
                    if c = 87305 then 236 else 307
                  else
                    if c < 87376 then
                      if c = 87354 then 237 else 307
                    else
                      if c = 87376 then 238 else 307
            else
              if c < 87720 then
                if c < 87434 then
                  if c < 87423 then
                    if c = 87388 then 239 else 307
                  else
                    if c = 87423 then 240 else 307
                else
                  if c < 87513 then
                    if c = 87434 then 241 else 307
                  else
                    if c < 87520 then
                      if c = 87513 then 242 else 307
                    else
                      if c = 87520 then 243 else 307
              else
                if c < 88145 then
                  if c < 88023 then
                    if c = 87720 then 244 else 307
                  else
                    if c = 88023 then 245 else 307
                else
                  if c < 88152 then
                    if c = 88145 then 246 else 307
                  else
                    if c < 88319 then
                      if c = 88152 then 247 else 307
                    else
                      if c = 88319 then 248 else 307
          else
            if c < 88921 then
              if c < 88551 then
                if c < 88421 then
                  if c < 88366 then
                    if c = 88344 then 249 else 307
                  else
                    if c = 88366 then 250 else 307
                else
                  if c < 88547 then
                    if c = 88421 then 251 else 307
                  else
                    if c = 88547 then 252 else 307
              else
                if c < 88865 then
                  if c < 88830 then
                    if c = 88551 then 253 else 307
                  else
                    if c = 88830 then 254 else 307
                else
                  if c < 88900 then
                    if c = 88865 then 255 else 307
                  else
                    if c < 88918 then
                      if c = 88900 then 256 else 307
                    else
                      if c = 88918 then 257 else 307
            else
              if c < 89284 then
                if c < 89062 then
                  if c < 88947 then
                    if c = 88921 then 258 else 307
                  else
                    if c = 88947 then 259 else 307
                else
                  if c < 89261 then
                    if c = 89062 then 260 else 307
                  else
                    if c < 89273 then
                      if c = 89261 then 261 else 307
                    else
                      if c = 89273 then 262 else 307
              else
                if c < 89400 then
                  if c < 89385 then
                    if c = 89284 then 263 else 307
                  else
                    if c = 89385 then 264 else 307
                else
                  if c < 89543 then
                    if c = 89400 then 265 else 307
                  else
                    if c < 89671 then
                      if c = 89543 then 266 else 307
                    else
                      if c = 89671 then 267 else 307
        else
          if c < 90949 then
            if c < 90070 then
              if c < 89837 then
                if c < 89799 then
                  if c < 89792 then
                    if c = 89704 then 268 else 307
                  else
                    if c = 89792 then 269 else 307
                else
                  if c < 89827 then
                    if c = 89799 then 270 else 307
                  else
                    if c = 89827 then 271 else 307
              else
                if c < 89860 then
                  if c < 89858 then
                    if c = 89837 then 272 else 307
                  else
                    if c = 89858 then 273 else 307
                else
                  if c < 89899 then
                    if c = 89860 then 274 else 307
                  else
                    if c < 90057 then
                      if c = 89899 then 275 else 307
                    else
                      if c = 90057 then 276 else 307
            else
              if c < 90439 then
                if c < 90162 then
                  if c < 90151 then
                    if c = 90070 then 277 else 307
                  else
                    if c = 90151 then 278 else 307
                else
                  if c < 90287 then
                    if c = 90162 then 279 else 307
                  else
                    if c < 90327 then
                      if c = 90287 then 280 else 307
                    else
                      if c = 90327 then 281 else 307
              else
                if c < 90749 then
                  if c < 90508 then
                    if c = 90439 then 282 else 307
                  else
                    if c = 90508 then 283 else 307
                else
                  if c < 90796 then
                    if c = 90749 then 284 else 307
                  else
                    if c < 90855 then
                      if c = 90796 then 285 else 307
                    else
                      if c = 90855 then 286 else 307
          else
            if c < 92032 then
              if c < 91559 then
                if c < 91209 then
                  if c < 90964 then
                    if c = 90949 then 287 else 307
                  else
                    if c = 90964 then 288 else 307
                else
                  if c < 91368 then
                    if c = 91209 then 289 else 307
                  else
                    if c < 91551 then
                      if c = 91368 then 290 else 307
                    else
                      if c = 91551 then 291 else 307
              else
                if c < 91817 then
                  if c < 91716 then
                    if c = 91559 then 292 else 307
                  else
                    if c = 91716 then 293 else 307
                else
                  if c < 91984 then
                    if c = 91817 then 294 else 307
                  else
                    if c < 92027 then
                      if c = 91984 then 295 else 307
                    else
                      if c = 92027 then 296 else 307
            else
              if c < 92378 then
                if c < 92293 then
                  if c < 92077 then
                    if c = 92032 then 297 else 307
                  else
                    if c = 92077 then 298 else 307
                else
                  if c < 92333 then
                    if c = 92293 then 299 else 307
                  else
                    if c < 92334 then
                      if c = 92333 then 300 else 307
                    else
                      if c = 92334 then 301 else 307
              else
                if c < 92534 then
                  if c < 92496 then
                    if c = 92378 then 302 else 307
                  else
                    if c = 92496 then 303 else 307
                else
                  if c < 92598 then
                    if c = 92534 then 304 else 307
                  else
                    if c < 92725 then
                      if c = 92598 then 305 else 307
                    else
                      if c = 92725 then 306 else 307

end Elkies28.K28RetainedColumns
