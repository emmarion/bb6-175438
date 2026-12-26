From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e223_place lin3e35_kap lin3e472_room lin3e584_plan lin3e584_row lin3e642_clock lin3e644_row lin3e648_wide lin3e714_train lin3e727_object lin3e729_law lin3e734_pair lin3e735_third lin3e736_fourth lin3e736_profile lin3e737_ramp lin3e738_frame lin3e738_ten lin3r_rules.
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
From L3 Require Import lin3e223_place lin3e734_pair.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e727_object.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e724_law.twoSize.
From L3 Require Import lin3e729_law lin3e472_room.
Local Open Scope nat_scope.
Local Opaque lin3e727_after.afterTwo lin3e729_outer.baseRear.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.vtrain lin3e566_law.thirdValue lin3e570_row.rowFund lin3e653_start.horizonY lin3e565_tail.thirdLength.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Transparent lin3e570_row.rowPrice.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowPrice lin3e729_slots.oldSlots scanning.
From L3 Require Import lin3e735_third lin3e584_row lin3e584_plan lin3e648_wide lin3e644_row.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt lin3e93_sweep.p4 lin3e735_read.readingNext lin3e735_blank.afterThird.
From L3 Require Import lin3e736_fourth.
Local Open Scope nat_scope.
Local Opaque lin3e626_kind.suffix atChild preservedEdge lin3e735_blank.fourthRear.
From L3 Require Import lin3e738_frame.
Local Open Scope nat_scope.
Local Opaque scanning preservedEdge lin3e626_kind.suffix childExact atChild lin3e735_blank.fourthRear.
From L3 Require Import lin3e738_ten lin3e642_clock lin3e737_ramp lin3e736_profile lin3e734_pair lin3e729_law.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 profile amount runsZ.
Definition savedP k := Pnx (Pnx (thirdP k)).
Definition looseSize := overSlots (savedP 7) (atChild+5).
Lemma saved_size : Z.of_nat (savedP 7)=257247912%Z.
Proof. unfold savedP,thirdP,upperP,Pnx,PK. pose proof seven_level. lia. Qed.
Lemma staged_seven :
 stagedRoom 13 (savedP 7) (atChild+5) /\ 64<=atChild.
Proof.
 unfold stagedRoom,halfP,limit. rewrite Nat.pow_2_r.
 pose proof child_size. pose proof saved_size. repeat split;try lia;nia.
Qed.
Lemma loose_size : Z.of_nat looseSize=1371914980%Z.
Proof.
 unfold looseSize,overSlots,PEof. pose proof child_size. pose proof saved_size. lia.
Qed.
Theorem saved_pass n k b q w R c :
 let P:=savedP k in
 7<=k -> preservedEdge k 0 w R -> childExact k w ->
 stagedRoom b P (q+5) -> 64<=q ->
 scanning n b false P q (runsZ P w R) c ->
 exists dst,c -[tm]->* dst /\ scanning n (b+1+1) true (Pnx P) (overSlots P (q+5))
    (runsZ (Pnx P) (List.tl w) R) dst.
Proof.
 intros P K (s & p & rho & v & _ & _ & _ & A) X Room Q Start.
 refine (scan_ten n (profile k 1) (amount k 1) b q w R c v A X
   (fifth_last k (k-7) ltac:(lia)) _ _ _ Room Q Start).
 - exact (profile_plain k 1 _ _ _ K ltac:(lia) (facts_first k (k-7) ltac:(lia)) (fun _=>eq_refl)).
 - exact (proj1 (proj2 (profiles k 1 K ltac:(lia)))).
 - change (4*((4^Z.of_nat P-(12*Z.of_nat P+16))/4)<=4^Z.of_nat P)%Z.
   pose proof (Nat2Z.is_nonneg P). lia.
Qed.
