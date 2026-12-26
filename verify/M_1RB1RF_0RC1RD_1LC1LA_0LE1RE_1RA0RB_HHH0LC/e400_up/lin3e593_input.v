From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e15_cross lin3e35_mwin lin3e503_back lin3e15_ucls lin3e40_w3.
Import ListNotations.
From L3 Require Import lin3e40_x lin3e593_tail.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fourth_input P h c y :
 (5<=h<=P)%nat -> 8*N.of_nat P+11<=4^N.of_nat h ->
 (c mod 4=3)%Z ->
 Z.to_N ((AP P+16-(c-3)) mod mZ h)=y ->
 y<4^N.of_nat h -> y mod 256=200 -> okW (lowW y h) ->
 WokG (AP P) ucf3A P h c=true.
Proof.
 intros H B C Y V R O.
 destruct (split_tail y h (proj1 H) V R O) as (x & n & E & A & T).
 destruct (upgrade x n (uvi ucf3A) ltac:(vm_compute;split;congruence) A) as (l & s & D).
 destruct (upgrade x n (uvo ucf3A) ltac:(vm_compute;split;congruence) A) as (m & t & G).
 set (u:=lowW x n) in *.
 pose proof (okGS_len _ _ _ D) as L. pose proof (okGS_len _ _ _ G) as I.
 assert (W:length ((pD::u)++ordinaryTail)=h) by (rewrite <-E;apply lowW_length).
 assert (J:NF ((pD::u)++ordinaryTail)) by (rewrite <-E;apply NF_lowW).
 refine (WokG_word ucf3A P h c (pD::u) _ _ _ _ (proj2 H) C _ J W
   (okGS_D _ _ _ D) (okGS_D _ _ _ G) _ _).
 { change (Z.to_N ((AP P+16-(c-c mod 4)) mod mZ h)=Tv ((pD::u)++ordinaryTail)).
   rewrite C,Y;exact (eq_sym T). }
 all: rewrite length_app in L,I,W;unfold ordinaryTail in W;cbn [ucf3A uvi uvo length] in L,I,W;
   pose proof (pow4_Lp (length u+3)) as P1;
   replace h with (S (length u+3)) in B by lia;
   replace (length u+4)%nat with (S (length u+3)) in I by lia;rewrite LpN_S in I;lia.
Qed.
Lemma leading_ok x h : x<4^N.of_nat (S h) ->
 okW (lowW x h) -> okb (lowW x (S h))=true.
Proof.
 intros V O. assert (F:okW (lowW x (S h))).
 { cbn [lowW]. rewrite N.div_small by exact V. exact (conj O I). }
 destruct (ok_complete _ F) as (l & s & C). exact (okS_okb _ _ _ C).
Qed.
