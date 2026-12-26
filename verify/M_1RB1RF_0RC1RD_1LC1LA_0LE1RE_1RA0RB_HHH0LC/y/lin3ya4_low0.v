(* lin3ya4_low0, by hand (stage lin3ya4): THE OCCUPIED ROOT AT C = 1 mod 4, 16 X < A, 15 A <= 352 X, READ BY THE CHILD.   X = 4^P, A = 12P+16+4 contact.
   occ_bottom6 : lin3xs6_z_x05_word.occ_bottom (arrival KE margin 19, exit F1 margin 21, growth 2P+6) with contact <= 6 X in the place of 4 X (slots: lin3xv5_slot.slot_oneV).
   law_low     : the line's merge (lin3w43_face.enter_high, retry band) as a root law over the slots of date C+1.
   read_low    : its reading, lin3ya4_miss0.lawF with exit F1.
   No level cap; no level, no step bound. *)
From BusyCoq Require Individual62.
From L3 Require lin3e38_sz lin3e505_pay lin3e669_origin lin3e671_law lin3e707_cost lin3e722_cap lin3f27_link lin3f79_base lin3xs6_z_f80_f27_link lin3i42_link lin3x05_guard lin3x05_one lin3x05_slot.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e38_sz lin3e38_lvl lin3e223_place lin3e669_origin lin3e671_law lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e259_index lin3e716_fields lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e42_fast lin3e39_sz lin3e722_cap lin3e723_word lin3e723_intro lin3e786_switch lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e42_fast lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e786_switch lin3e223_place lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_cost lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e786_switch lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3e20_zone lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e786_switch.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3f40_pay lin3xs6_z_f40_pay lin3f27_link lin3xs6_z_f27_link lin3e131_tgw lin3e735_fee.
From L3 Require Import lin3x05_word.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
From L3 Require lin3xv5_poly lin3xv5_slot lin3xv5_cover lin3xv2_cover lin3xv7_cover lin3xv7_root lin3ya4_miss0 lin3ya4_occ0 lin3ya8_z_xt2_prod lin3xt2_prod lin3xs4_product lin3xs4_roots lin3w43_face lin3e773_lower lin3e772_index lin3i08_join lin3e9_unit lin3e41_tow lin3e257_measured lin3e720_land lin3e221_loop.
Local Open Scope nat_scope.
Lemma square6 P x : RegA P -> lin3xv5_poly.widePriceV P x -> (p4 (2*P+1)<=Z.of_N (middleFee P x)<=64*p4 (2*P+4))%Z.
Proof.
 intros R [B [H _]]. pose proof (lin3e722_cap.og_full P R) as O. pose proof (lin3e38_sz.A_big P (proj1 R)) as L.
 unfold middleFee. rewrite !p4_eq.
 replace (Z.of_nat (2*P+1)) with (Z.of_nat P+Z.of_nat P+1)%Z by lia. replace (Z.of_nat (2*P+4)) with (Z.of_nat P+Z.of_nat P+4)%Z by lia.
 rewrite !Z.pow_add_r by lia. change (4^1)%Z with 4%Z. change (4^4)%Z with 256%Z.
 set (A:=(4^Z.of_nat P)%Z) in *.
 assert (E:(0<=A*x /\ A*x<=6*(A*A))%Z) by nia. assert (E2:(1000000*A<=A*A)%Z) by nia.
 rewrite Z2N.id by lia. split;lia.
Qed.
Theorem occ_bottom6 k U y e :
 let C:=rootDate k in let P:=upperP k in
 7<=k -> 12<=C -> C mod 4=1 -> (lin3x05_guard.contact k<=6*4^Z.of_nat P)%Z ->
 Pnx P+36<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 21 (p4 (Pnx P)) K1 1 (y+2*P+6) 3 e' /\
  den (lin3x05_one.occBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Proof.
 intros C P K L12 M X Y Lim A. pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 assert (XE:(lin3e505_pay.exitPay k C (markerAt 2 C)<=6*4^Z.of_nat (upperP k))%Z).
 { unfold lin3e505_pay.exitPay. rewrite <-(lin3e669_origin.bottom_cash k C ltac:(lia)). exact X. }
 destruct (lin3xv5_slot.slot_oneV k C K F L12 M XE) as [Bg Fr]. fold P in Bg.
 pose proof (lin3x05_slot.slots_step k C K F L12 M) as St.
 unfold lin3x05_one.occBottom. fold C.
 destruct St as (G & a & _ & _ & _ & Es). rewrite Es in Bg |- *.
 unfold lin3i42_link.botOKG in Bg. destruct Bg as (_ & D4 & Ga & Pb & Ch & Rb).
 pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 pose proof (square6 P _ (regA_PL k 1 ltac:(lia)) (lin3xv5_slot.root_wideV k C K ltac:(lia) XE)) as [B1 B2].
 assert (Big:lin3f27_link.bigGap P (middleFee P (lin3e505_pay.exitPay k C (markerAt 2 C)))).
 { destruct Ga as [_ Gr]. split;[|split;[exact B2|exact Gr]].
   intros q0 Q. pose proof (lin3e707_cost.small_cost (2*P+1) q0 ltac:(lia) Q). exact (Z.le_trans _ _ _ H B1). }
 assert (Lm:limit P<=limit (2*P+1)) by (unfold limit;apply Nat.pow_le_mono_l;lia).
 destruct (lin3xs6_z_f80_f27_link.bottom_word 19 P _ _ y e ltac:(unfold rOK;lia) ltac:(unfold rOK;lia) ltac:(lia) Big
   (word_ok P _ ltac:(lia) D4 Pb Ch Rb) ltac:(unfold Pnx in Y;lia) ltac:(lia) A) as (o & l & e' & Run & Mg & D).
 exists o,l,e'. split;[exact Run|]. split;[exact Mg|].
 rewrite (lin3x05_one.second_same k C U L12 ltac:(lia)).
 unfold originalRear. exact (D _).
Qed.
Local Close Scope Z_scope.
Local Open Scope nat_scope.
Theorem read_low k : 7<=k -> 12<=rootDate k -> rootDate k mod 4=1 -> (lin3x05_guard.contact k<=6*4^Z.of_nat (upperP k))%Z ->
 lin3ya4_miss0.lawF (fun U=>lin3ya4_occ0.edgeB k (secondOut k (rootDate k) U)) lin3f27_link.F1 k (2*upperP k+6).
Proof.
 intros K C12 M X6. unfold lin3ya4_miss0.lawF. cbv zeta. intros U y e Y Lim H.
 destruct (occ_bottom6 k U y e K C12 M X6 Y ltac:(lia) H) as (o & l & e' & S1 & Mg & D).
 exists o,l,e',(y+2*upperP k+6). split;[exact S1|]. split;[exact Mg|]. split;[lia|].
 rewrite <-D. unfold lin3x05_one.occBottom,lin3ya4_occ0.edgeB. rewrite (lin3x05_one.second_same k (rootDate k) U C12 ltac:(lia)).
 destruct (lin3e720_land.slots k (S (rootDate k))) as [[[n G] a] b]. reflexivity.
Qed.
Theorem law_low n0 z : let k:=lin3e221_loop.level (S n0) in let A:=(12*Z.of_nat (upperP k)+16+4*lin3x05_guard.contact k)%Z in let X:=(4^Z.of_nat (upperP k))%Z in
 k=z+7 -> rootDate k mod 4=1 -> (16*X<A)%Z -> (15*A<=352*X)%Z ->
 (lin3x05_guard.contact k<=6*X)%Z /\ (lin3x05_guard.contact k<=lin3e9_unit.AP (upperP k))%Z /\
 lin3ya8_z_xt2_prod.RootLawG n0 (rootDate k) (lin3xt2_prod.mkG (S (rootDate k)) (markerAt 2 (rootDate k)) (lin3ya4_occ0.edgeB k) lin3f27_link.F1).
Proof.
 intros k A X Kz M Lo Hi. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. fold k in K. pose proof (lin3xv2_cover.X_big n0 z Kz) as XB.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia) ltac:(lia)) as X0.
 pose proof (proj1 (lin3e669_origin.bottom_ready k K)) as V. pose proof (proj1 (proj2 V)) as Reg. pose proof (lin3xv7_cover.odd_one _ M) as Od.
 assert (Sc:lin3e41_tow.dP (lin3e257_measured.lowD k 3)=upperP k) by (symmetry;exact (lin3i08_join.root_scale k)).
 pose proof (proj2 (proj2 (proj2 (proj2 (lin3xv7_root.root_nums k K Od))))) as X0'.
 assert (Pr:lin3e773_lower.retryPrice (lin3e257_measured.lowD k 3) (lin3x05_guard.contact k)).
 { split;[lia|]. unfold lin3e773_lower.retryBand,lin3e772_index.chargeAt. cbv zeta. rewrite Sc. right. fold k in XB. unfold A,X in *. split;lia. }
 pose proof (proj1 (lin3e773_lower.retry_limits _ _ Reg Pr)) as XA. rewrite Sc in XA.
 split;[unfold A,X in *;lia|]. split;[exact XA|].
 pose proof (lin3xs4_roots.occ_law n0 lin3f27_link.F1 (lin3w43_face.enter_high (S n0) K M (conj Od Pr))) as L.
 intros U c At. destruct (L U c At) as (dst & R & S1). exists dst. split;[exact R|].
 revert S1. fold k. rewrite (lin3x05_one.second_same k (rootDate k) U ltac:(pose proof (lin3xv5_cover.Big n0 z Kz) as BC;fold k in BC;lia) ltac:(lia)).
 unfold lin3ya8_z_xt2_prod.rearG,lin3xs4_product.rearOf,lin3xs4_roots.occR. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rF].
 fold k. rewrite (lin3x05_slot.mark_odd _ Od). exact (fun S=>S).
Qed.
