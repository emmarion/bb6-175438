From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e263_age lin3e259_block lin3e283_test lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf.
Import ListNotations.
From L3 Require Import lin3e309_factors lin3e312_test lin3e312_cut lin3e289_level lin3e288_higher lin3e312_boundary.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque DatedInv output canPay cntA currentR local_price root_value.
Theorem five_boundary l Rt top c :
 let p:=higher 5 14 15 0 in
 let ds:=shelf (lowD 5 3) (d3K 5 12 13 3) p 1 in
 let z:=delayed 8 1 1 2 in
 let out:=output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 51 in
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 144 top c ->
 ~canPay ds (p 1) z 195 (currentR 5 8 195) out /\
 exists dst, c -[tm]->+ dst /\ DatedInv 1 (cntA 2 true) l Rt ds 8 z 195 out dst.
Proof.
 intros p ds z out T.
 assert (B:local_price 5 0 (established 8 1 1) 144 (root_value 5 8 144) 52).
 { rewrite weight_zero. exact (proj1 (proj2 (proj2 first_miss))). }
 exact (proj2 (first_refusal 1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 51
   (le_n 5) ltac:(clear;lia) ltac:(clear;lia) ltac:(change (52<64);clear;lia)
   (fun i H=>three_rows_five i ltac:(clear -H;lia)) (proj1 first_miss) (proj1 (proj2 first_miss)) B T)).
Qed.
