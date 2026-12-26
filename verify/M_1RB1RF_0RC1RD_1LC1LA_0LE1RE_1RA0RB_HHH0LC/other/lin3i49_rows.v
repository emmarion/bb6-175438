From L3 Require lin3e20_zone lin3e223_place lin3e227_upper lin3e38_lvl lin3e41_fin lin3e41_tow lin3e437_six lin3e554_source lin3e566_law lin3e570_block lin3e570_row lin3e584_plan lin3e584_row lin3e641_begin lin3e653_find lin3e653_site lin3e653_start lin3e671_law lin3e722_price lin3e725_tag lin3e735_plain lin3f58_third.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e41_tow lin3e223_place lin3e227_upper lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e653_find lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e722_price.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_fin lin3e437_six lin3e554_source lin3e653_start lin3e570_row lin3e570_block lin3e725_tag lin3e722_price.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e671_law lin3e223_place.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e584_row.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e725_tag lin3e566_law lin3e41_fin lin3f58_third lin3e735_plain lin3e653_site lin3e653_find lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt rowPrice tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg limitAt fourthAge.
From L3 Require Import lin3e566_law lin3e641_begin lin3e570_block lin3e722_price.
Local Open Scope nat_scope.
Local Notation a14 := (4096*(4096*1+2695)+1306).
Local Notation c2 := (4096*1686+1769).
Local Notation c3 := (4096*420+3691).
Local Notation c4 := (4096*105+740).
Local Notation c5 := (4096*26+1196).
Local Notation c6 := (4096*6+2344).
Local Notation m1 := (4096*52+2416).
Local Notation m2 := (4096*13+596).
Local Notation p0 := (lin3e584_row.profile 14 0).
Local Notation p1 := (lin3e584_row.profile 14 1).
Local Notation p2 := (lin3e584_row.profile 14 2).
Local Notation b0 := (lin3e584_plan.amount 14 0).
Local Notation b1 := (lin3e584_plan.amount 14 1).
Local Notation b2 := (lin3e584_plan.amount 14 2).
Local Notation C14 := (lin3e671_law.rootDate 14).
Definition cuts14 : Prop :=
 C14=S (S (2*a14)) /\
 horizonX 14=S (2*c2) /\ (tollL (dP (secondD 14))<=rowPrice (secondD 14) (initialUpper 14) (S (2*c2)))%Z /\
 horizonY 14=S (S (2*c3)) /\ (tollL (PL 14 3)<=rowPrice (d4K 14 0 0 0) (thirdValue 14 0) (S (S (2*c3))))%Z /\
 fourthAge 14=S (S (2*c4)) /\ (tollL (PL 14 4)<=rowPrice p0 b0 (S (S (2*c4))))%Z /\
 limitAt p1 b1 m1=S (2*c5) /\ (tollL (PL 14 5)<=rowPrice p1 b1 (S (2*c5)))%Z /\
 limitAt p2 b2 m2=S (S (2*c6)) /\ (tollL (PL 14 6)<=rowPrice p2 b2 (S (S (2*c6))))%Z.
Lemma third_early k i : 7<=k -> 1<=i -> i<horizonY k ->
 earlyPrice (dP (d4K k 0 0 0)) (rowPrice (d4K k 0 0 0) (thirdValue k 0) i).
Proof.
 intros K I1 I. pose proof (plain_third k K) as Pl.
 destruct (price_bounds _ _ i (third_funded k i K I)) as [L U].
 pose proof (third_money k) as Mo.
 split;[exact L|]. split;[clear - U Mo;lia|].
 exact (plain_digit _ _ i (i/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)).
Qed.
Section Rows.
Hypothesis H : cuts14.
Lemma dp2 k : dP (secondD k)=Pnx (upperP k).
Proof. reflexivity. Qed.
Lemma dp4 k a : k=a+7 -> dP (lin3e584_row.profile k 0)=Pnx (Pnx (Pnx (upperP k))).
Proof. intro E. rewrite (proj1 (fourth_credit k a E)). reflexivity. Qed.
End Rows.
