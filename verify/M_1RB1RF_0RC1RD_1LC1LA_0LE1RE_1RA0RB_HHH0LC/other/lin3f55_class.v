From L3 Require lin3e41_tow lin3e42_fast lin3e570_slots lin3e640_stop lin3e714_train lin3e723_intro lin3e725_tag lin3e734_prices lin3f23_bottom lin3f27_link lin3f50_ten.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e42_fast lin3e723_intro.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e42_fast lin3e570_slots lin3e714_train lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f23_bottom.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e725_tag lin3f23_bottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f27_link lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3f50_ten lin3e725_tag lin3e640_stop lin3f27_link lin3e714_train lin3f23_bottom lin3e734_prices.
Local Open Scope nat_scope.
Lemma word_from_price D g : RegA D -> 128<=D -> priceB D g -> residueB D g=3 -> wordOK D g.
Proof.
 intros R L Pr Rs. unfold wordOK. cbv zeta.
 pose proof (fun q Q=>merged_word D g q R L Pr Rs Q) as H. cbv zeta in H.
 assert (Z0:0<=lin3e714_train.limit (2*D+1)) by lia.
 destruct (H 0 Z0) as (B & _ & N).
 split;[exact B|]. split;[|split;[exact (proj2 (proj1 (proj2 (H 0 Z0))))|exact N]].
 intros q Q. exact (proj1 (proj1 (proj2 (H q Q)))).
Qed.
Lemma ten_word d r : let P:=dP d in
 RegA P -> plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z -> 128<=P -> lastPrices d r 3 ->
 wordOK P (savedAt d r 7 (keptAt d r 3)).
Proof.
 intros P R A M L LP. pose proof (ten_window d r A M LP) as Pay.
 destruct (from_previous d r 3 R (proj1 (proj2 A)) Pay) as (_ & Pb & Rb).
 exact (word_from_price P _ R L Pb Rb).
Qed.
