From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e223_place lin3e35_kap lin3e472_room lin3e565_tail lin3e584_plan lin3e584_row lin3e648_initial lin3e653_find lin3e653_site lin3e653_start lin3e698_fourth lin3e714_train lin3e727_object lin3e729_row lin3e735_blank lin3e735_full lin3e735_read lin3e735_third lin3e736_profile lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e35_kap lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e223_place lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e653_start lin3e727_object.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e724_law.twoSize.
From L3 Require Import lin3e472_room.
Local Open Scope nat_scope.
Local Opaque lin3e727_after.afterTwo lin3e729_outer.baseRear.
From L3 Require Import lin3e729_row lin3e698_fourth.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.vtrain lin3e566_law.thirdValue lin3e570_row.rowFund horizonY thirdLength.
From L3 Require Import lin3e735_full.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Transparent lin3e570_row.rowPrice.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowPrice lin3e729_slots.oldSlots scanning.
From L3 Require Import lin3e735_read lin3e735_third lin3e584_row lin3e584_plan lin3e653_find lin3e653_site lin3e648_initial lin3e735_blank.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt lin3e93_sweep.p4 readingNext afterThird.
From L3 Require Import lin3e736_profile.
Local Open Scope nat_scope.
Local Opaque profile amount fourthAge.
Definition childRoom k q :=
 let u:=fourthAge k in let P:=Pnx (thirdP k) in
 fullRoom 12 P (q+u/2-1) /\ q+u/2<=limit P /\ 64<=q.
Theorem to_child n k q w R c :
 let P:=Pnx (thirdP k) in let u:=fourthAge k in
 7<=k -> u=thirdLength (horizonY k) -> 9<=u -> u mod 4=1 -> childRoom k q ->
 readingNext n 12 P q (fourthRear k w R) c ->
 exists dst,c -[tm]->* dst /\
 scanning n 13 false (Pnx P) (q+u/2) (runsZ (Pnx P) w R) dst.
Proof.
 intros P u K Cut L I [Room [U Q]] H.
 change (readingNext n 12 P q
   (wrapRow (profile k 0) (amount k 0) u (thirdLength (horizonY k)) (runsZ (Pnx P) w R)) c) in H.
 rewrite <-Cut in H.
 assert (E:limitAt (profile k 0) (amount k 0) u=u).
 { rewrite Cut at 1. reflexivity. }
 exact (profile_empty n k 0 _ _ _ u 12 q (runsZ (Pnx P) w R) c K (Nat.le_0_l _)
   (fourth_facts k (k-7) ltac:(lia)) (fun _=>eq_refl) L I E Room U Q H).
Qed.
Lemma fourth_dates : fourthAge 7=thirdLength (horizonY 7) /\ 9<=fourthAge 7 /\ fourthAge 7 mod 4=1.
Proof.
 destruct lin3e698_fourth.lower_seven as [Y A]. rewrite Y,A.
 split;[reflexivity|]. split;[lia|reflexivity].
Qed.
Lemma child_room : childRoom 7 afterThird.
Proof.
 unfold childRoom. rewrite (proj2 lin3e698_fourth.lower_seven).
 change (49/2) with 24. unfold fullRoom,limit. rewrite Nat.pow_2_r.
 pose proof third_swept_size as S0. change (Z.of_nat afterThird=600171207%Z) in S0. pose proof seven_level.
 unfold thirdP,upperP,Pnx,PK. repeat split;try lia;nia.
Qed.
Definition atChild := afterThird+fourthAge 7/2.
Lemma child_size : Z.of_nat atChild=600171231%Z.
Proof.
 unfold atChild. rewrite (proj2 lin3e698_fourth.lower_seven). change (49/2) with 24.
 pose proof third_swept_size as S0. change (Z.of_nat afterThird=600171207%Z) in S0. lia.
Qed.
