(* 2 former files, each a module of its old name. *)
From Coq Require Import List ZArith Lia.
From L3 Require Import c5_to_c5_start c5_to_xv5_slot d0_to_e18_cycle e137_to_e293_walk e20_to_xh4_ser e221_to_e308_gate
 e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti
 e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e478_to_e478_gen e494_to_h10_route e495_to_e498_short e556_to_i44_tape e573_to_e601_four
 e623_to_w03_size e726_to_xu2_inst e768_to_ya5_kstop e83_to_e105_model e9_to_e16_pi h17_to_x17_mark h90_to_h90_root h95_to_xx3_read i38_to_x03_budget x32_to_yb1_grow5
 xe2_to_xy4_adic.
From L3 Require lin3zh4_num.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3c5_size.
(* The numbers of level 5: widths of the row fronts, sizes of the train at the rear, room for every date up to 210, and the last turn 213 of the root.
   The contact row, here and in the files that follow, is the last row of the line, next to the rear: it is the row whose visits meet the rear. On level 5 it is the third row, with front size T5. *)
Import lin3e221_loop lin3e223_place lin3e20_zone lin3e35_kap lin3e626_kind.
Lemma p0_5 : Z.of_nat (P0K 5)=7847%Z. Proof. vm_compute. reflexivity. Qed.
Lemma n5 : lin3e137_cnt.cntA 2 true=1957.
Proof. exact (proj2 lin3e137_cnt.opening_counts). Qed.
Definition T5 := lin3e38_lvl.PL 5 3.
Local Open Scope Z_scope.
Local Notation y5 := (lin3h92_meter.measuredL 5 213).
Lemma band5 : lin3e787_stop.pick (2^lin3e83_law.pK 5) y5=lin3e787_stop.CrossThree.
Proof. vm_cast_no_check (eq_refl lin3e787_stop.CrossThree). Qed.
Local Opaque lin3h92_meter.turnsOKL P0K lin3e137_cnt.cntA N.to_nat.
Theorem turn5 : lin3h92_meter.lastTurnL (level 1)=213%nat.
Proof. exact (lin3i38_budget.line_third 5 213 band5). Qed.
Local Open Scope nat_scope.
Lemma sizes5 : exists p,P0K 5=p /\ Z.of_nat p=7847%Z /\ PK 5=2*p+2 /\ upperP 5=8*p+16 /\ lin3e38_lvl.PL 5 2=32*p+72 /\ T5=128*p+296.
Proof. exists (P0K 5). split;[reflexivity|]. split;[exact p0_5|]. unfold T5,upperP. cbn [lin3e38_lvl.PL]. unfold Pnx,PK.
 generalize (P0K 5). clear. intro p. repeat split;lia. Qed.
Lemma T5_is : Z.of_nat T5=1004712%Z.
Proof. destruct sizes5 as (p & _ & V & _ & _ & _ & E). lia. Qed.
Lemma turns_left h u : 2*h+2*u+1=1957 -> lin3h94_tail.turnsLeftO true 2 h=u.
Proof.
 intro H. unfold lin3h94_tail.turnsLeftO,lin3h94_tail.leftCountO. rewrite n5. replace (Nat.even 1957) with false by reflexivity.
 replace (1957-2*h-1) with (u*2) by lia. apply Nat.div_mul. lia.
Qed.
Local Opaque lin3h94_tail.turnsLeftO PK lin3h92_meter.lastTurnL.
Lemma pairs5 : lin3h05_origin.pairsO true 213=868 /\ lin3h05_origin.countO true 213=428.
Proof. unfold lin3h05_origin.pairsO,lin3h05_origin.countO. change (lin3e368_origin.origin true) with 1. split;lia. Qed.
Lemma short5 : lin3x07_short.qeShort 1=3*PK 5+10+108*(PK 5+3)+432.
Proof. unfold lin3x07_short.qeShort,lin3e227_relay.twoExtra. rewrite turn5,(proj1 pairs5),(proj2 pairs5).
 rewrite (turns_left (S (S 868)) 108 ltac:(clear;lia)). change (level 1) with 5. lia. Qed.
End lin3c5_size.

Module lin3c5_root.
(* The root of level 5. At date 208 it is over its limit for the first time and pays at once; at its last turn 213 the zero slot is still affordable; the root law, the guard of its row and the last pass follow from the general laws. *)
Section Limits.
Import lin3e223_place lin3e257_measured lin3e573_order lin3e9_unit lin3h68_root lin3zh4_num.
Local Open Scope Z_scope.
Theorem price5 : firstOverL true 5 208 /\ rootFirstL true 5 208.
Proof.
 exact (first_by_price true 5 208 ltac:(lia) ltac:(vm_compute;reflexivity)).
Qed.
Definition root5 := proj1 price5.
Definition pays5 := proj2 price5.
Theorem zero5 : valueAt (lowD 5 3) (@lin3h15_e504_hist.due true 5 0%nat) 213 0<=AP (upperP 5).
Proof.
 apply (lin3xw5_facts.kept_before 5 212 (le_n _)).
 apply (proj2 (lin3i38_budget.turn_cutL (lin3e221_loop.level 1))).
 rewrite lin3c5_size.turn5. exact (le_n _).
Qed.
End Limits.

Section Laws.
Import lin3e221_loop lin3e223_place lin3c5_size.
Local Notation QL := (lin3h92_meter.lastTurnL (level 1)).
Local Notation FV := lin3f27_link.FV.
Theorem root_cover5 : exists h Br f,forall B B1,
 (forall X,B1 X=B X) -> lin3ya7_step.rootLawOn 1 208 208 h Br (f,3) B B1.
Proof.
 destruct (lin3ya7_roots.hold_slot true 1 49 0 208 1 9 (le_n 5) root5 pays5 eq_refl ltac:(lia)
    (le_n 1) (proj1 lin3xv7_root.rok_nine) (proj2 lin3xv7_root.rok_nine)) as (h & Br & f & Out).
 exists h,Br,f. intros B B1 Maps. refine (lin3ya7_roots.line_law 1 208 false 208 h Br f B B1 (le_n 5) root5 _ Out Maps).
 rewrite turn5. lia.
Qed.
Lemma date5 : lin3h05_origin.first_dateO true (level 1)<=QL.
Proof. rewrite turn5. apply Nat.leb_le. reflexivity. Qed.
Lemma spec5 : lin3xs8_lband.lineSpec 1 lin3e787_stop.CrossThree.
Proof.
 pose proof band5 as P. rewrite <-turn5 in P. rewrite <-P. exact (lin3xs8_lband.line_site 1 date5).
Qed.
Theorem pass5 : exists fr qe,fr<>FV /\ lin3x07_short.qeShort 1<=qe<=S (lin3x07_short.qeShort 1) /\
 lin3ya7_exit.lineExit 1 213 fr qe.
Proof.
 destruct (lin3v20_room.line_room 1 QL (le_n _)) as (Space & Fit).
 rewrite <-turn5. apply (lin3ya7_exit.immediate 1 (le_n 5) eq_refl).
 - rewrite turn5. exact zero5.
 - intro RT. exact (lin3xs4_stop.older_pass true 1 QL RT date5 Space Fit
     lin3e787_stop.CrossThree spec5 (or_introl eq_refl)).
Qed.
End Laws.
End lin3c5_root.
