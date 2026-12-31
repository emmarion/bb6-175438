(* 1 former file, as a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3d38_level0.
From L3 Require Import d0_to_e18_cycle d18_to_d26_hand e101_to_i18_meter e136_to_e608_balance e17_to_e54_endl e22_to_e57_ev e74_to_e96_ind
 r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e453_pinch.
Import lin3r_rules lin3r_round lin3d25_train lin3d38_level0 lin3e35_kap lin3e23_body lin3e17_any lin3e84_seq lin3e96_ind lin3e140_dth lin3e140_gap
 lin3e196_num lin3e13_turn lin3e9_inv lin3e140_val lin3d28_dd.
Local Open Scope Z_scope.
(* The register that reads the last pair dies in the gap behind it. It leaves a marker and a gap, both within bounds. *)
Theorem pinch_one m g Z :
 let ka:=(S m+2)%nat in
 Nat.odd m=true ->
 exists a h,scale m<=a<=3*scale m /\ deadGap m (Z.of_nat h) /\
 progress tm (lin3t_round.CHr (Lres m) (btoks [Z.to_N (lastTok m)]) [Tp] (openTrain Long (PK ka) g Z))
   (Barr0 (retS (map N.to_nat (pinchK m)) ([S0]^^(Z.to_nat a) *> train Short (qS m) h (train Long (S (PK ka)) g Z)))).
Proof.
 intros ka Ho. set (X0:=Z.to_N (lastTok m)). destruct (last_token m) as (T & _).
 destruct (small_end m Ho) as (W & c & n & HL & Cc & M4 & HV & HU & EX & RS).
 assert (Hq:(2<=qS m)%nat) by (unfold qS;lia).
 pose proof (gap_range m (Ew W+Z.of_nat c) ltac:(lia) M4) as HG.
 assert (Room:12*Z.of_nat (qS m)<=scale m) by lia. assert (Fit:Z.of_nat c+2<=lastTok m) by (unfold qS in Room;lia).
 pose proof (walk_labels [X0] (Lres m) (openTrain Long (PK ka) g Z) ltac:(repeat constructor;lia)) as B. cbn [lin3e9_ret.gapsR] in B.
 set (G:=(X0-2-N.of_nat c)%N). replace (N.to_nat (X0-2)) with (c+N.to_nat G)%nat in B by lia.
 rewrite lin3b1_jump.zeros_add in B. replace (Ew W+Z.of_nat c-(lastTok m-2)) with (Ew W-Z.of_N G) in HG by lia.
 specialize (RS ([S0]^^(N.to_nat G) *> [S1]^^6 *> openTrain Long (PK ka) g Z)).
 unfold lin3e76_res.stopBase in RS. unfold Lres.
 set (r:=train Long (S (PK ka)) g Z) in *. pose proof (proj1 HG) as G0.
 destruct (death_pinch (qS m) W n G (map N.to_nat (pinchK m)) r Hq HL (lin3e91_sweep.pinchK_ge2 m) HV ltac:(lia)) as (X & HX2 & EX' & RD).
 exists (Z.of_nat (X-2)),(Z.to_nat (lin3e136_gap.gdead (qS m) (Ew W-Z.of_N G))).
 split;[lia|]. rewrite Z2Nat.id by lia. split;[exact HG|]. rewrite Nat2Z.id. exact (evstep_progress_trans _ _ _ _ B (evstep_progress_trans _ _ _ _ RS RD)).
Qed.
End lin3e453_pinch.
