(* lin3ya7_fast, by hand (stage lin3ya7): the rest tests of lin3ya7_rest with the numbers computed fast, for any table and any root that have a fast form; the gone exit under fourLift (own marker 0 spent), with its two price tests; the paid table rowsK.
   No checker of its own beyond these conjunctions, no level, no step bound. *)
From Coq Require Import Arith Lia List ZArith NArith Bool.
From L3 Require lin3e221_loop lin3e83_law lin3e707_token lin3xb4_cap lin3h92_meter lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3ya0_z_y03_num lin3y03_num lin3exe_zero lin3xe1_wire lin3xs6_z_ex6u_base lin3xs6_z_x07_four lin3xg2_dates lin3ya0_z_xk4_wide lin3ya0_z_xk4_fast lin3xg2_level lin3ya0_z_xe5_level lin3ya0_z_xg2_root lin3ya0_width.
From L3 Require Import lin3y01h_cap lin3ex6u_base lin3xg8_line lin3ya0_z_xg8_line lin3ya3_line lin3ya3_lstop lin3ya7_exit lin3ya7_rest lin3ya7_inst.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Section Fast.
Variables tab tabq root rootq : nat -> LineLevel -> bool.
Hypothesis TQ : forall N r,tabq N r=tab N r.
Hypothesis RQ : forall N r,rootq N r=root N r.
Definition headQ (N:nat) (r:LineLevel) : bool := lin3xs6_z_ex6u_base.classT N r &&& (q_w48_c_y01g_num_turnT (level N) (lQ r) &&& lin3w48_c_y01g_num.roomT (level N) (startZ r) (lQ r) &&& rootq N r).
Definition passQ (N:nat) (r:LineLevel) : bool := headQ N (lin3xe1_wire.asPass r) &&& (lin3w48_c_y01g_num.sizeT 0 N (N-3) (lQ r) (lQ r) (startZ r) &&& q_w48_c_y01g_num_zeroT0 (level N) (lQ r)) &&& tabq N (lin3xe1_wire.asPass r).
Definition lateQ (N:nat) (r:LineLevel) : bool := headQ N r &&& (isLift r &&& liftSizeT N r &&& q_w48_c_y01g_num_zeroT0 (level N) (lQ r+1)) &&& tabq N r.
Definition goneQ (N:nat) (r:LineLevel) : bool := headQ N r &&& (liftSizeT N r &&& q_w48_c_y01g_num_zeroT0 (level N) (lQ r)) &&& tabq N r.
Lemma head_q N r : headQ N r=headG root N r. Proof. unfold headQ,headG. rewrite q_w48_c_y01g_num_turnT_ok,RQ. reflexivity. Qed.
Theorem pass_q N r : passQ N r=passG tab root N r. Proof. unfold passQ,passG. rewrite head_q,q_w48_c_y01g_num_zeroT0_ok,TQ. reflexivity. Qed.
Theorem late_q N r : lateQ N r=lateG tab root N r. Proof. unfold lateQ,lateG. rewrite head_q,q_w48_c_y01g_num_zeroT0_ok,TQ. reflexivity. Qed.
Theorem gone_q N r : goneQ N r=goneG tab root N r. Proof. unfold goneQ,goneG. rewrite head_q,q_w48_c_y01g_num_zeroT0_ok,TQ. reflexivity. Qed.
End Fast.
(* the two price tests of a spent marker 0: toll <= value <= toll + fee *)
Definition spentT (N:nat) (r:LineLevel) : bool := (1<=?lQ r)%Z &&& lin3ya0_z_y03_num.geT (level N) (lQ r) lin3exe_zero.tollZC lin3exe_zero.tollZA &&& lin3ya0_z_y03_num.ltT (level N) (lQ r) 40960 1.
Theorem spent_ok N r : 9<=level N -> lin3ya0_z_w48_c_y01g_num.turnT (level N) (lQ r)=true -> spentT N r=true ->
 (lin3e227_upper.tollL (upperP (level N))<=lastValue N)%Z /\ (lastValue N-lin3e227_upper.tollL (upperP (level N))<=64*lin3e93_sweep.p4 (upperP (level N)))%Z.
Proof.
 intros K9 Tu H. unfold spentT in H. repeat rewrite lazy_and in H. destruct H as ((Q1 & Toll) & Fee). apply Z.leb_le in Q1.
 assert (K7:7<=level N) by (clear - K9;lia). pose proof (proj2 (lin3ya0_z_w48_c_y01g_num.turn_ok _ _ Tu)) as LZ.
 assert (Pk:(64<=lin3e83_law.pK (level N))%Z).
 { pose proof (proj1 (lin3e707_token.large_scale (level N) ltac:(clear - K9;lia))) as A. change (lin3e83_law.pK (level N)) with (Z.of_nat (P0K (level N))). clear - A. lia. }
 unfold lastValue. split.
 - apply (lin3ya0_z_y03_num.ge_ok _ _ K7 Q1) in Toll;[|vm_compute;discriminate|vm_compute;discriminate]. rewrite <-LZ,Nat2Z.id in Toll. unfold lin3exe_zero.tollZA,lin3exe_zero.tollZC in Toll. exact (lin3xb4_cap.toll_zeroL _ _ K7 Pk Toll).
 - apply (lin3ya0_z_y03_num.lt_ok _ _ K7 Q1) in Fee;[|vm_compute;discriminate|vm_compute;discriminate]. rewrite <-LZ,Nat2Z.id in Fee. exact (lin3xb4_cap.fee_capL (level N) (lin3h92_meter.lastTurnL (level N)) K7 Pk ltac:(clear - Fee;lia)).
Qed.
(* fourLift has both endings: marker 0 kept (lateG) or spent (goneG with spentT); fullLine too (rests_full has the price tests in its stop) *)
Definition liftG (tab root:nat->LineLevel->bool) (N:nat) (r:LineLevel) : bool := if lateG tab root N r then true else spentT N r &&& goneG tab root N r.
Theorem rests_liftboth tab root : coreGives tab root -> restsK KLift (liftG tab root).
Proof.
 intros Core N r T. unfold liftG in T. destruct (lateG tab root N r) eqn:E;[exact (rests_lift tab root Core N r E)|]. apply lazy_and in T. destruct T as (S & T).
 destruct (rests_full tab root Core N r T) as (_ & F). split;[|exact F]. destruct F as (Tu & K9 & K41).
 intros a b c d e f. exact (gone_rest tab root Core N r T (conj (late_lift N K41 K9 f) (spent_ok N r K9 Tu S)) a b c d e).
Qed.
Definition liftQ (tabq rootq:nat->LineLevel->bool) (N:nat) (r:LineLevel) : bool := if lateQ tabq rootq N r then true else spentT N r &&& goneQ tabq rootq N r.
Theorem lift_q tab tabq root rootq : (forall N r,tabq N r=tab N r) -> (forall N r,rootq N r=root N r) -> forall N r,liftQ tabq rootq N r=liftG tab root N r.
Proof. intros A B N r. unfold liftQ,liftG. rewrite (late_q _ _ _ _ A B),(gone_q _ _ _ _ A B). reflexivity. Qed.
(* the paid table *)
Definition tabK : nat->LineLevel->bool := lin3xg2_dates.onRow lin3ya0_z_xk4_wide.rowsK.
Definition tabKq : nat->LineLevel->bool := lin3xg2_dates.onRow lin3ya0_z_xk4_fast.rowsKQ.
Theorem tabK_given : tableGiven tabK. Proof. exact (given_table _ lin3ya0_z_xk4_wide.tableK_sound). Qed.
Theorem tabK_q N r : tabKq N r=tabK N r.
Proof. unfold tabKq,tabK. rewrite lin3ya0_z_xk4_fast.tabQ_ok. exact (lin3ya0_z_xk4_wide.onRow_K N r). Qed.
Definition rootKq : nat->LineLevel->bool := rootOr q_xe5_level_rootT32 rootSecond.
Theorem root_q N r : rootKq N r=rootAll N r. Proof. unfold rootKq,rootAll,rootOr. rewrite q_xe5_level_rootT32_ok. reflexivity. Qed.
End WidthS.
