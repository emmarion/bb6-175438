From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e131_tgw lin3e20_zone lin3e223_place lin3e259_index lin3e38_lvl lin3e38_sz lin3e39_sz lin3e42_fast lin3e505_pay lin3e669_origin lin3e671_law lin3e707_cost lin3e714_reserve lin3e714_train lin3e716_fields lin3e722_cap lin3e723_intro lin3e723_word lin3e735_band lin3e735_fee lin3e786_switch lin3e93_sweep lin3f10_guard lin3f27_link lin3f40_pay lin3f79_base lin3f80_f27_link lin3i42_link lin3x05_guard lin3x05_one lin3x05_slot lin3x05_slotg lin3x05_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e38_sz lin3e38_lvl lin3e223_place lin3e669_origin lin3e671_law lin3e707_cost lin3e714_reserve lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e259_index lin3e716_fields lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e42_fast lin3e39_sz lin3e722_cap lin3e723_word lin3e723_intro lin3e786_switch lin3f10_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e42_fast lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e714_reserve lin3e707_cost lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e786_switch lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3f27_link lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e20_zone lin3f27_link.
Import ListNotations.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3f40_pay lin3f27_link lin3e131_tgw lin3e735_fee.
Local Open Scope nat_scope.
Lemma word_ok P (g:N) : 128<=P -> P mod 4=0 -> priceB P g -> ChSz P -> residueB P g=3 -> lin3f27_link.wordOK P g.
Proof.
 intros L D4 Pb Ch Rb. set (p:=2*P+3).
 destruct (lin3e735_band.full_cost P g L D4 Pb Rb) as (J & W & Z0). fold p in J,W,Z0.
 split;[exact (bchk_fz _ _ (child_length _ Ch) ltac:(unfold p;lia) J)|]. fold p. split;[|split;[exact (proj2 W)|exact Z0]].
 intros q Q. pose proof (lin3e707_cost.small_cost (2*P+1) q ltac:(lia) Q) as S0.
 assert (p4 (2*P+1)<=p4 p)%Z by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold p;lia). lia.
Qed.
Lemma middle_square P x :
 RegA P -> lin3x05_wide.widePrice P x ->
 (p4 (2*P+1)<=Z.of_N (middleFee P x)<=64*p4 (2*P+4))%Z.
Proof.
 intros R [B [H _]]. pose proof (lin3e722_cap.og_full P R) as O. pose proof (lin3e38_sz.A_big P (proj1 R)) as L.
 unfold middleFee. rewrite !p4_eq.
 replace (Z.of_nat (2*P+1)) with (Z.of_nat P+Z.of_nat P+1)%Z by lia. replace (Z.of_nat (2*P+4)) with (Z.of_nat P+Z.of_nat P+4)%Z by lia.
 rewrite !Z.pow_add_r by lia. change (4^1)%Z with 4%Z. change (4^4)%Z with 256%Z.
 set (A:=(4^Z.of_nat P)%Z) in *.
 assert (E:(0<=A*x /\ A*x<=4*(A*A))%Z) by nia. assert (E2:(1000000*A<=A*A)%Z) by nia.
 rewrite Z2N.id by lia. split;lia.
Qed.
Theorem occ_bottom k U y e :
 let C:=rootDate k in let P:=upperP k in
 7<=k -> 12<=C -> C mod 4=1 -> (lin3x05_guard.contact k<=4*4^Z.of_nat P)%Z ->
 Pnx P+36<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 21 (p4 (Pnx P)) K1 1 (y+2*P+6) 3 e' /\
  den (lin3x05_one.occBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Proof.
 intros C P K L12 M X Y Lim A. pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 assert (XE:(lin3e505_pay.exitPay k C (markerAt 2 C)<=4*4^Z.of_nat (upperP k))%Z).
 { unfold lin3e505_pay.exitPay. rewrite <-(lin3e669_origin.bottom_cash k C ltac:(lia)). exact X. }
 destruct (lin3x05_slotg.slot_one k C K F L12 M XE) as [Bg Fr]. fold P in Bg.
 pose proof (lin3x05_slot.slots_step k C K F L12 M) as St.
 unfold lin3x05_one.occBottom. fold C.
 destruct St as (G & a & _ & _ & _ & Es). rewrite Es in Bg |- *.
 unfold lin3i42_link.botOKG in Bg. destruct Bg as (_ & D4 & Ga & Pb & Ch & Rb).
 pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 pose proof (middle_square P _ (regA_PL k 1 ltac:(lia)) (lin3x05_slotg.root_wide k C K ltac:(lia) XE)) as [B1 B2].
 assert (Big:lin3f27_link.bigGap P (middleFee P (lin3e505_pay.exitPay k C (markerAt 2 C)))).
 { destruct Ga as [_ Gr]. split;[|split;[exact B2|exact Gr]].
   intros q0 Q. pose proof (lin3e707_cost.small_cost (2*P+1) q0 ltac:(lia) Q). exact (Z.le_trans _ _ _ H B1). }
 assert (Lm:limit P<=limit (2*P+1)) by (unfold limit;apply Nat.pow_le_mono_l;lia).
 destruct (lin3f80_f27_link.bottom_word 19 P _ _ y e ltac:(unfold rOK;lia) ltac:(unfold rOK;lia) ltac:(lia) Big
   (word_ok P _ ltac:(lia) D4 Pb Ch Rb) ltac:(unfold Pnx in Y;lia) ltac:(lia) A) as (o & l & e' & Run & Mg & D).
 exists o,l,e'. split;[exact Run|]. split;[exact Mg|].
 rewrite (lin3x05_one.second_same k C U L12 ltac:(lia)).
 unfold originalRear. exact (D _).
Qed.
