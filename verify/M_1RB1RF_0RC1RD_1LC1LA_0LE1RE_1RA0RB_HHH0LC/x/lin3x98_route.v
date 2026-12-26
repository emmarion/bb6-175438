From L3 Require lin3e223_place lin3e224_cross lin3e229_hit lin3e255_tick lin3e257_measured lin3e259_index lin3e271_full lin3e288_class lin3e38_fin lin3e38_sz lin3e41_tow lin3e42_fast lin3e549_bounds lin3e557_fields lin3e769_ready lin3h15_base lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_pay lin3h16_e507_bill lin3h16_e507_seq lin3h16_e511_scale lin3h17_e516_origin lin3h17_e546_order lin3h17_e557_band lin3h17_e595_gate lin3h68_root lin3x71_child lin3x93_return lin3x93_route.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_sz lin3e41_tow lin3e223_place lin3e257_measured.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e259_index.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e259_index lin3e549_bounds lin3e557_fields lin3e229_hit lin3e255_tick lin3e271_full lin3e42_fast.
Local Open Scope nat_scope.
Local Transparent lin3e27_geo.lam2.
From L3 Require Import lin3e38_fin lin3e288_class.
From Coq Require Import Bool.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : lin3h15_base.Line}.
Local Transparent lin3e257_budget.localNext lin3e257_gate.scaleR lin3e549_second.normalGap lin3e257_gate.outR lin3e230_cost.thirdGap lin3e257_div.bill lin3e288_reserve.save lowD lin3e288_reserve.hold.
Theorem over_route23L k u :
 let P:=upperP k in let d:=rootAge u in let x:=lin3h15_e505_pay.exitPay k (callDate u) (S (S d)) in
 7<=k -> lin3h68_root.firstOverL LINE_ k (callDate u) -> k+7<=lin3h16_e511_scale.spanT d ->
 (1024*4^Z.of_nat P*x+256*4^Z.of_nat P+8<=5888*(4^Z.of_nat P*4^Z.of_nat P))%Z ->
 lin3x93_return.route23 P x (lin3h16_e507_seq.fee k d).
Proof.
 intros P d x K F Sp X. set (h:=lin3h17_e595_gate.paymentWidth k d). set (y:=lin3h15_e505_pay.exitPay k).
 assert (EC:callDate u=2*d+3) by (unfold callDate,d,rootAge;lia).
 pose proof (proj1 F (2*d+2) ltac:(lia)) as L. unfold lin3h68_root.limitL in L.
 assert (B:forall q m,(q<=2*d+2)%nat -> m=markerAt 2 q -> (0<=y q m<=M2K k)%Z).
 { intros q m Q M. exact (lin3h17_e557_band.actual_range k q m (2*d+2) ltac:(lia) Q L M). }
 pose proof (B (2*d+1) (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as B1.
 pose proof (B (2*d+2) (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as C1.
 assert (O:(y (2*d+1)%nat (S d)<=x)%Z).
 { unfold x,y. rewrite EC,<-!lin3h15_e505_pay.mark_out by lia. unfold lin3h15_e504_update.mark. rewrite !lin3h15_e504_hist.written_value by lia.
   eapply Z.le_trans;[apply lin3h17_e546_order.later_index;[lia|lia]|].
   eapply Z.le_trans;[apply lin3h17_e546_order.later_index;[lia|lia]|].
   replace (S (S (S (2*d+1)))) with (S (2*d+3)) by lia. apply lin3h17_e546_order.older_index;lia. }
 pose proof (max_width _ (root_ok k 0 0 0 ltac:(lia))) as M. change (4*M2K k<=4^Z.of_nat P)%Z in M.
 pose proof (proj1 (regA_PL k 1 ltac:(lia))) as Reg. change (RegSz P) in Reg.
 assert (E:hitValue P x (Z.of_N (lin3h16_e507_seq.fee k d))=hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x).
 { change (hitValue (dP (lowD k 3)) x (Z.of_N (train_cost (dP (lowD k 3)) (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d))))=
     hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x).
   rewrite (train_price (lowD k 3) _ _ (root_ok k (k+5) (k+6) 3 ltac:(lia)) (proj1 B1) (proj1 C1)).
   exact (hit_closed P _ _ x Reg). }
 pose proof (lin3x93_route.hit_band23 P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x Reg (proj1 B1) ltac:(lia) (proj1 C1) ltac:(lia) O X) as Band.
 destruct (lin3h17_e595_gate.regular_payment k d K Sp) as (Lw & H). fold h in Lw,H.
 assert (Eh:hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x=lin3h16_e507_bill.realHit k d x).
 { unfold lin3h16_e507_bill.realHit. replace (2*d+1)%nat with (S d+d)%nat by lia. replace (2*d+2)%nat with (S d+S d)%nat by lia.
   unfold y. rewrite !lin3h17_e516_origin.rise_mark by lia. reflexivity. }
 unfold lin3x93_return.route23. cbv zeta. rewrite E. split;[exact (proj1 Band)|]. split;[exact (proj2 Band)|].
 rewrite Eh in Band |- *.
 apply (lin3x71_child.root_room (lin3e224_cross.qHigh k) h h 3);[lia|exact (proj2 Band)|].
 exact (eq_trans (lin3h16_e507_bill.charge_window k d h h 3 x ltac:(lia) Lw ltac:(lia)) H).
Qed.
Corollary over_readyL k u :
 let P:=upperP k in let d:=rootAge u in let x:=lin3h15_e505_pay.exitPay k (callDate u) (S (S d)) in
 7<=k -> lin3h68_root.firstOverL LINE_ k (callDate u) -> k+7<=lin3h16_e511_scale.spanT d ->
 (1024*4^Z.of_nat P*x+256*4^Z.of_nat P+8<=5888*(4^Z.of_nat P*4^Z.of_nat P))%Z ->
 lin3e769_ready.slotReady P x (lin3h16_e507_seq.fee k d).
Proof.
 intros P d x K F Sp X. exact (lin3x93_return.route23_ready _ _ _ (over_route23L k u K F Sp X)).
Qed.
End Line.
