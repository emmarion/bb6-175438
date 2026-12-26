From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e223_place lin3e41_tow lin3e565_tail lin3e584_row lin3e653_start lin3e698_fourth lin3e698_second lin3e727_object lin3e729_outer lin3e734_first lin3e735_read lin3e735_third lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e41_tow lin3e223_place lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e653_start lin3e727_object.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e724_law.twoSize.
From L3 Require Import lin3e729_outer lin3e698_second.
Local Open Scope nat_scope.
Local Opaque lin3e727_after.afterTwo baseRear.
From L3 Require Import lin3e698_fourth lin3e734_first.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.vtrain lin3e566_law.thirdValue lin3e570_row.rowFund horizonY thirdLength.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Transparent lin3e570_row.rowPrice.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowPrice lin3e729_slots.oldSlots scanning.
From L3 Require Import lin3e735_read lin3e584_row.
Local Open Scope nat_scope.
Local Opaque readingNext fourthWrap.
From L3 Require Import lin3e735_third.
Local Open Scope nat_scope.
Local Opaque thirdP beyondRow lin3e626_kind.suffix.
Definition afterThird := beyondRow (thirdP 7) (horizonY 7) (afterSlots 3 3484 3391).
Definition fourthRear k w R :=
 fourthWrap k (runsZ (Pnx (dP (profile k 0))) w R).
Local Transparent thirdP baseRear.
Lemma from_base k n q w R c :
 let x:=horizonX k in let y:=horizonY k in let P:=Pnx (Pnx (upperP k)) in
 7<=k -> y=thirdLength x -> 9<=y -> y mod 4=3 -> thirdRoom k q ->
 scanning n 11 true P q (baseRear k w R) c ->
 exists dst,c -[tm]->* dst /\ readingNext n 12 (Pnx (thirdP k)) (beyondRow (thirdP k) y q) (fourthRear k w R) dst.
Proof.
 intros x y P K E L D H G. unfold baseRear in G.
 exact (read_third k n q (fourthRear k w R) c K E L D H G).
Qed.
Local Opaque thirdP baseRear.
Lemma seven_dates : horizonY 7=thirdLength (horizonX 7) /\
 9<=horizonY 7 /\ horizonY 7 mod 4=3.
Proof.
 rewrite (proj1 lin3e698_fourth.lower_seven),(proj1 second_seven).
 split;[reflexivity|]. split;[lia|reflexivity].
Qed.
