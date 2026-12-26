From BusyCoq Require TM.
From L3 Require lin3e471_path_run.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e358_entry lin3e472_entry lin3e472_room.
Local Open Scope Z_scope.
From Coq Require Import String.
From L3 Require Import lin3e472_m4.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Theorem M4 :
 exists gd, c0 -[L3]->+ seven_entry gd /\ room_after 3 gd seven_fund.
Proof.
 destruct lin3e471_path_run.blank_sweep6 as (total & _ & s & W & G & n & F & R & _ & Run).
 exact (end_to_entry 3 finalQ 999992294 0 s W G n eq_refl
   ltac:(unfold finalQ;lia) ltac:(discriminate) seven_room F R Run).
Qed.
