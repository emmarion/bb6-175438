From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e23_seq lin3e23_val4 lin3e53_q3d lin3e56_memo.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Definition gSB5 : N := Z.to_N (WA 3922 - cCA c_e4 - 3 * zA 3922 c_e4 gA_e4 gB_e4 0).
Definition gSA5 : N := Z.to_N NA_e4.
Definition TkB5 : list N :=
  [2; gSB5 - Z.to_N gB_e4 - 4922; 2; nth 1 q3_Tk 0 - 10263]%N ++ skipn 2 q3_Tk.
Definition lv5 : Lv := mkLv 3922 c_e4 gA_e4 gB_e4 NA_e4 q3_Tk TkB5 gSB5 gSA5 30 22.
