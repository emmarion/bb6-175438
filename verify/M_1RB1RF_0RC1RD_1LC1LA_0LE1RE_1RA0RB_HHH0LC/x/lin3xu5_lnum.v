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
From L3 Require lin3xu5_head lin3xu5_line lin3x32_one lin3x75_band lin3xs4_line lin3x32_band.
(* lin3xu5_lnum: THE LINE'S STOP CrossOne BY ITS NUMBER TEST, X <= 5 y (R <= 5; X = 2^pK, y = measuredL), no clause on the head, none on k mod 8.
   lean_head_line: the head lemma over measuredL (15 y < 4 X).  line_one_whole: a passF with exit size qeShort, hence PRODUCT's LinePass (line_one_part). *)
Theorem lean_head_line n : let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (level n mod 4=1)%nat -> (9<=k)%nat -> (first_dateO true k<=Q)%nat -> 2^pK k<=5*y -> 15*y<4*2^pK k -> lin3xu5_head.leanHeadO true n (pairsO true Q) (twoExtra (S (S (countO true Q)))).
Proof.
 intros k Q y Irr K FD Up Ed.
 destruct (lin3v20_room.stop_room n Irr K) as (_ & _ & Count & _).
 assert (U:Yq k (nextEight (indexO true Q+8)) (2+twoExtra (S (S (countO true Q))))=y).
 { replace (nextEight (indexO true Q+8)) with (17+8*(Q+2))%nat by (unfold nextEight,indexO;cbn [origin];clear;lia).
   replace (twoExtra (S (S (countO true Q)))) with (2+2*(Q+2))%nat by (unfold twoExtra,countO;cbn [origin];clear;lia).
   exact (meter_formulaL k (Q+2)). }
 apply (lin3xu5_head.lean_headO true n Q FD Count);fold k;rewrite U;assumption.
Qed.
Theorem line_one_whole n : let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (level n mod 4=1)%nat -> (9<=k)%nat -> (first_dateO true k<=Q)%nat -> 0<y -> 2^pK k<=5*y ->
 exists fr,lin3x07_site.passF n (fun FbN=>lin3e395_band.initial_width (S n) FbN) fr (lin3x07_short.qeShort n).
Proof.
 intros k Q y Irr K FD P Up. assert (K7:(7<=k)%nat) by (clear - K;lia).
 rewrite <-(lin3x32_one.size_one n K Irr).
 destruct (Z_lt_le_dec (15*y) (4*2^pK k)) as [Ed|Ed].
 - eexists. exact (lin3xu5_line.pass_one_lean n Irr K FD (lin3x75_band.line_one_refused n K7 FD Up) (lean_head_line n Irr K FD Up Ed)).
 - eexists. exact (lin3x32_one.pass_oneF n Irr K FD (lin3x32_band.line_one_band n K7 FD P Ed)).
Qed.
Definition oneAnyT (k:nat) (Q:Z) : bool := firstT k Q &&& overT k Q 5 1.
Theorem line_one_part n Q : (9<=level n)%nat -> (level n mod 4=1)%nat -> turnT (level n) Q=true -> oneAnyT (level n) Q=true -> lin3xs4_line.LinePass n.
Proof.
 intros K K41 T H. assert (K7:(7<=level n)%nat) by (clear - K;lia). unfold oneAnyT in H. rewrite lazy_and in H. destruct H as (F & A). destruct (band_base n Q T) as (E & Y & P).
 apply (over_ok _ _ Q E Y 5 1 ltac:(discriminate) ltac:(discriminate)) in A. rewrite Z.mul_1_l in A.
 destruct (line_one_whole n K41 K (first_ok n Q K7 T F) P A) as (fr & Pa).
 exists fr,(lin3x07_short.qeShort n). split;[exact Pa|]. split;[apply le_n|apply Nat.le_add_r].
Qed.
