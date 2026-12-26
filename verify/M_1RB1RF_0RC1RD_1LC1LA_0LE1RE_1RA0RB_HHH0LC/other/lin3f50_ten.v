From L3 Require lin3e105_skel lin3e11_inv lin3e20_zone lin3e227_upper lin3e34_tr lin3e41_tow lin3e42_fast lin3e525_tick lin3e551_read lin3e570_slots lin3e572_start lin3e594_prefix lin3e626_kind lin3e628_ratio lin3e640_stop lin3e714_train lin3e725_tag lin3e734_prices lin3e735_read lin3e735_train lin3e737_size lin3e737_slots lin3e738_exact lin3e739_lower lin3e739_pay lin3f10_guard lin3f27_link lin3f31_pair lin3f31_ten.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e105_skel lin3e227_upper lin3e525_tick lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e594_prefix.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e42_fast lin3f10_guard.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e42_fast lin3e570_slots lin3e714_train lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e105_skel.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e11_inv lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e525_tick.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3e105_skel lin3e626_kind lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e737_slots lin3e734_prices lin3e737_size lin3e735_train lin3e735_read lin3e739_lower lin3e739_pay lin3e738_exact lin3e640_stop lin3e725_tag lin3e594_prefix lin3f31_pair lin3f31_ten lin3e551_read lin3e34_tr lin3e11_inv lin3e628_ratio lin3e626_kind lin3e525_tick lin3e572_start lin3e714_train lin3f27_link.
Local Open Scope nat_scope.
Lemma ten_form d r v w :
 let P:=dP d in let C:=Pnx P in
 atTen d r 3 v w -> exactTen d r 3 w ->
 w=(passGaps d r 10 5++[sixGap P],Some (feeAt d r 7),Some (savedAt d r 7 (keptAt d r 3)))
   ::singleton C (sentAt d r 3 (N.of_nat v)).
Proof.
 intros P C (((Rec & _) & _) & _ & Tl & _) Ex.
 destruct Rec as (rs & G & a & b & t & -> & _ & Led & _).
 unfold exactTen in Ex. change (6-3) with 3 in Ex. rewrite (odd_quiet d r 3 eq_refl) in Ex.
 cbn [tl] in Tl. subst t.
 unfold lvOf,visible in Ex. rewrite last_last,length_app in Ex. cbn [length] in Ex.
 unfold gapsOf in Ex. rewrite length_map in Ex.
 injection Ex as E1 E2 E3 E4. subst G a b.
 assert (L:length rs=5) by (change ((3+4+3)/2) with 5 in E1;lia).
 rewrite L in Led. unfold lvOf,passGaps,saved. rewrite <-Led. reflexivity.
Qed.
Lemma ten_window d r :
 plainRow d r -> (4*dM d<=4^Z.of_nat (dP d))%Z -> lastPrices d r 3 -> paidWindow d r 3.
Proof.
 intros A M [[F _] V]. apply paid_window;[exact A|exact M|].
 intros i I. destruct (lt_dec i 7);[apply F|apply V];lia.
Qed.
Theorem ten_guard0 mg d r fr lo hi yhi s p v w :
 let P:=dP d in let C:=Pnx P in
 RegA P -> plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z -> 128<=P ->
 wordOK P (savedAt d r 7 (keptAt d r 3)) ->
 rOK mg -> rOK (mg+3) -> 64<=lo -> afterGaps fr 5=F1 ->
 P+40<=lo+5-gapAdj fr 5 ->
 hi+5+3*P+12<=limit P -> hi+5+3*P+C+10<=limit C -> hi+5+3*P+C+13<=yhi ->
 stableSize s p (S C) -> payBand p (S C) v -> atTen d r 3 v w -> exactTen d r 3 w ->
 lastPrices d r 3 ->
 exists bd,tenGuard1 mg P fr w lo hi F1 bd yhi.
Proof.
 intros P C R A M L W R1 R2 Lo AG Room H1 H2 H3 St Band Ten Ex LP.
 pose proof (ten_window d r A M LP) as Pay.
 pose proof (proj1 (proj2 A)) as M4. fold P in M4.
 destruct (from_previous d r 3 R M4 Pay) as ((FA & FR) & _ & _).
 pose proof (small_charge P _ _ R M4 (Pay 8 ltac:(lia)) (Pay 9 ltac:(lia))) as SC.
 assert (Tg:pricesFit d r 10 5).
 { refine (original_prices d r 10 A ltac:(lia) (marker_room d R M) _).
   destruct LP as [_ V]. exact (V 9 ltac:(lia)). }
 destruct Tg as [Len Tg].
 assert (LB:looseBand C (Z.to_N (sentAt d r 3 (N.of_nat v)-tollL C))).
 { destruct Ten as (_ & _ & _ & Nar & _).
   exact (paid_loose d r 3 v p R (proj1 (proj2 St)) Band (proj1 LP) Nar). }
 rewrite (ten_form d r v w Ten Ex). fold P C.
 exists (rN (Z.to_N (sentAt d r 3 (N.of_nat v)-tollL C))).
 exists (passGaps d r 10 5),(sixGap P),(Some (feeAt d r 7)).
 exists (Some (savedAt d r 7 (keptAt d r 3))),(sentAt d r 3 (N.of_nat v)).
 rewrite Len. fold C.
 split;[reflexivity|]. split;[exact R1|]. split;[exact R2|]. split;[exact L|]. split;[exact Lo|].
 split;[exact Room|].
 split;[cbn [botLow];unfold C,Pnx in *;lia|].
 split;[exact H1|]. split;[exact H2|]. split;[exact H3|]. split;[exact Tg|].
 split.
 { rewrite AG. split;[reflexivity|]. split;[reflexivity|]. split;[|exact W].
   exact (fee_small P _ L (conj (proj1 FA) SC) FR). }
 split;[rewrite AG;reflexivity|]. split;[discriminate|]. split;[exact LB|reflexivity].
Qed.
