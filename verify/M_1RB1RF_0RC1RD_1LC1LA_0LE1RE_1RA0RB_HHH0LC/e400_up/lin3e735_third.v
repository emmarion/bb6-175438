From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e223_place lin3e35_kap lin3e38_lvl lin3e40_w4 lin3e41_fin lin3e42_fast lin3e437_six lin3e472_room lin3e554_source lin3e565_tail lin3e566_law lin3e572_step lin3e597_fund lin3e653_start lin3e698_fourth lin3e714_train lin3e727_object lin3e729_inner lin3e729_row lin3e734_first lin3e735_full lin3e735_only lin3e735_plain lin3e735_read lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e35_kap lin3e42_fast lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e38_lvl lin3e223_place lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e41_fin lin3e437_six lin3e554_source lin3e653_start lin3e727_object.
Local Open Scope nat_scope.
Local Opaque initialUpper horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e724_law.twoSize.
From L3 Require Import lin3e472_room.
Local Open Scope nat_scope.
Local Opaque lin3e727_after.afterTwo.
From L3 Require Import lin3e40_w4 lin3e566_law lin3e572_step lin3e597_fund lin3e729_row lin3e729_inner lin3e698_fourth lin3e734_first.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.vtrain thirdValue lin3e570_row.rowFund horizonY thirdLength.
From L3 Require Import lin3e735_plain lin3e735_full.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Transparent lin3e570_row.rowPrice.
From L3 Require Import lin3e735_only.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowPrice lin3e729_slots.oldSlots scanning.
From L3 Require Import lin3e735_read.
Local Open Scope nat_scope.
Local Opaque readingNext.
Definition thirdP k := Pnx (Pnx (upperP k)).
Definition thirdRoom k q :=
 let P:=thirdP k in let y:=horizonY k in
 fullRoom 11 P (q+y/2) /\ S (q+y/2)<=limit P /\ 64<=q.
Theorem read_third k n q T c :
 let x:=horizonX k in let y:=horizonY k in let P:=thirdP k in
 7<=k -> y=thirdLength x -> 9<=y -> y mod 4=3 -> thirdRoom k q ->
 scanning n 11 true P q (thirdWrap k T) c ->
 exists dst,c -[tm]->* dst /\ readingNext n 12 (Pnx P) (beyondRow P y q) T dst.
Proof.
 intros x y P K E L D [Room [U Q]] H.
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 change (scanning n 11 true P q (wrapRow (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k))
   y (thirdLength x) T) c) in H.
 rewrite <-E,(start_regular k x ltac:(lia) X) in H.
 refine (sweep_lone_row n (d4K k 0 0 0) (thirdValue k 0) y 11 q T c L D
   (plain_third _ K) (regA_PL k 3 ltac:(lia)) _ _ Room U Q H).
 - change (4*M4K k<=4^Z.of_nat (PL k 3))%Z. unfold M4K. pose proof (Nat2Z.is_nonneg (PL k 3)). lia.
 - intros i I. exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) I).
Qed.
Lemma room_seven_third : thirdRoom 7 (afterSlots 3 3484 3391).
Proof.
 unfold thirdRoom. rewrite (proj1 lin3e698_fourth.lower_seven).
 change (207/2) with 103. unfold fullRoom,limit. rewrite Nat.pow_2_r.
 pose proof size_original. pose proof seven_level.
 unfold thirdP,Pnx,upperP,PK. unfold Pnx. repeat split;try lia;nia.
Qed.
Lemma third_swept_size :
 Z.of_nat (beyondRow (thirdP 7) (horizonY 7) (afterSlots 3 3484 3391))=600171207%Z.
Proof.
 rewrite (proj1 lin3e698_fourth.lower_seven). unfold beyondRow,aloneSize.
 change (207/2) with 103. unfold thirdP,upperP,Pnx,PK.
 pose proof size_original. pose proof seven_level. lia.
Qed.
