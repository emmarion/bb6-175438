From L3 Require lin3e313_five lin3e316_place lin3e316_turn lin3e319_cut lin3e336_front lin3e336_rows lin3e338_six lin3e339_entry_run lin3e339_middle lin3e339_middle_run lin3e340_dated lin3e340_dated_run lin3e340_item lin3e340_pack lin3e342_mix lin3e38_lvl lin3e41_tow.
From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e319_cut lin3e313_five lin3e336_rows lin3e339_middle lin3e336_front lin3e340_pack lin3e340_dated lin3e338_six lin3e316_turn lin3e316_place lin3e340_item.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque next_marks next_pay lin3e339_entry.first_three paid195 lin3e340_class.mark marks_ok end_ok behind.
From L3 Require Import lin3e342_mix.
Theorem join_border st es ts Rt tail :
 rest_classes tail (behind row5 es st ts 14 Rt) ->
 rest_classes (border::tail) (below_six (changed row5 middle_cash st 14 es ts Rt)).
Proof.
 intro S0. unfold border. rewrite top_split,mid_split.
 destruct lin3e339_entry_run.three_left as [L T]. destruct lin3e339_middle_run.middle_marks as [M E].
 assert (H:marks_ok (PL 5 2) (paid195::next_marks row5 middle_cash 14))
   by (constructor;[exact lin3e340_dated_run.actual_payment|exact M]).
 assert (B:1<=PL 5 2) by (pose proof (proj1 (regPL 5 2 ltac:(clear;lia)));lia).
 pose proof (mixed_suffix _ _ _ _ _ _ _ B T H E S0) as K.
 rewrite L in K. cbn [length] in K. rewrite mid_len,one_mark in K.
 change (dP row5) with (PL 5 2). exact K.
Qed.
