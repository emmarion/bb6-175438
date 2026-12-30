(* 1 former file, as a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk c6_to_z09_h2 e137_to_e293_walk e21_to_e196_balance e227_to_e373_lift e37_to_e127_toti e478_to_f03_fits
 e83_to_e105_model e89_to_e701_range.
From L3 Require lin3e705_price lin3v09_head.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3f01_trail.
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e36_res lin3e92_inv lin3e83_law lin3e108_l1s lin3e37_lean lin3e137_cnt lin3e368_origin lin3e451_pairs
 lin3e478_moves lin3e705_price lin3e705_end lin3f01_tight.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition tailAt n l h a t (g:N) (R:list run) dst :=
 let m:=S n in let k:=level n in let r:=leftCount m in
 let u:=turnsLeft m h in let i:=i0K k+(a-2) in
 let ms:=plan k (tailOffset m) (u-1) in
 TrL k (a+2*u) (tailSeed m+1) (trlG k g ms) (trlO k i t g [] ms) R
  (residual k (a+2*u) r l) dst.
End lin3f01_trail.
