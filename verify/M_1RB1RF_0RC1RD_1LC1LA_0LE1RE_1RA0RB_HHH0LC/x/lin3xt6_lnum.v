From L3 Require lin3xm9_room lin3xm9_ser lin3xm9_tail lin3xm9_trail.
From L3 Require lin3xj2_ser lin3v09_head lin3i03_lead lin3i03_walk lin3e223_place lin3e93_sweep lin3e105_skel lin3h96_gap lin3e257_budget lin3e368_origin lin3e395_band lin3f27_link lin3h92_meter lin3h94_tail lin3h94_fold lin3h96_walk lin3i03_fold lin3i03_lead lin3i03_meter lin3i39_tail lin3i42_link lin3v20_cross2 lin3v20_room lin3x03_ltwo lin3x03_tape lin3x07_site lin3x07_cross lin3e221_blocks lin3f12_gap lin3w48_c_y01g_num lin3w48_c_y01g_fast lin3w48_c_w11_tests lin3v20_tail4 lin3e308_factor lin3e137_cnt lin3e36_resK.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap lin3e20_zone lin3e41_tow lin3e331_unit.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e37_lean lin3e36_res lin3e36_resK lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
From L3 Require Import lin3e27_geo lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Opaque pK lin3e35_kap.P0K Yq Z.pow lin3h92_meter.lastTurnL.
From L3 Require Import lin3w48_c_w11_tests lin3w48_c_y01g_fast lin3w48_c_y01g_num lin3ex6u_base lin3y01g_cap.
Local Open Scope bool_scope.
From L3 Require lin3xt6_line lin3x31_line lin3x28_full lin3x07_short lin3x03_tape.
From L3 Require Import lin3e308_factor.
Local Open Scope Z_scope.
(* lin3xt6_lnum: the line's stop CrossThree by its number test, 160*1021 y < X <= 1280*1021 y (5/8 < R <= 5), no clause on the head; the exit size stands in the window of the line checkers (within 8 of qeShort). *)
Theorem line_three_spec n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat -> 0<y -> 160*1021*y<2^pK k -> 2^pK k<=5*256*1021*y ->
 stopSpec k (nextEight (indexO true Q+8)) (twoExtra (S (S (countO true Q)))) lin3e787_stop.CrossThree.
Proof.
 intros k Q y K FD Y A B.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & C1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
  cbv beta iota zeta delta [stopSpec].
 rewrite !crossing_amount,merge_amount by (try (clear - K;lia);apply Vd;clear;lia).
 rewrite ?B1,?C1,U. clear - Y A B. generalize dependent (2^pK k). intros. lia.
Qed.
Definition threeAnyT (k:nat) (Q:Z) : bool := firstT k Q &&& underT k Q (160*1021+1) 1 &&& overT k Q (1280*1021) 1.
Theorem line_three_any n Q : (9<=level n)%nat -> (level n mod 4=1)%nat -> turnT (level n) Q=true -> threeAnyT (level n) Q=true ->
 exists fr qe,lin3x07_site.passF n (fun FbN=>lin3e395_band.initial_width (S n) FbN) fr qe /\ (lin3x07_short.qeShort n<=qe<=lin3x07_short.qeShort n+8)%nat.
Proof.
 intros K K41 T H. assert (K7:(7<=level n)%nat) by (clear - K;lia). unfold threeAnyT in H. repeat rewrite lazy_and in H. destruct H as ((F & A) & B). destruct (band_base n Q T) as (E & Y & P).
 apply (under_ok _ _ Q E Y (160*1021+1) 1 ltac:(discriminate) ltac:(discriminate)) in A. apply (over_ok _ _ Q E Y (1280*1021) 1 ltac:(discriminate) ltac:(discriminate)) in B.
 pose proof (first_ok n Q K7 T F) as Fd.
 assert (A':160*1021*measuredL (level n) (lastTurnL (level n))<2^pK (level n)) by (revert A P;generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n));clear;intros;lia).
 assert (B':2^pK (level n)<=5*256*1021*measuredL (level n) (lastTurnL (level n))) by (revert B;generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n));clear;intros;lia).
 pose proof (lin3x31_line.qe_near n) as Nr.
 destruct (lin3xt6_line.pass_three_any n K41 K Fd (line_three_spec n K7 Fd P A' B')) as [Pa|Pa];do 2 eexists;(split;[exact Pa|]);[|exact Nr].
 revert Nr. unfold lin3x28_full.qeFull,lin3x28_full.frontFull,lin3x07_short.qeShort. destruct (Nat.even _);cbn [lin3x03_tape.slack];clear;lia.
Qed.
