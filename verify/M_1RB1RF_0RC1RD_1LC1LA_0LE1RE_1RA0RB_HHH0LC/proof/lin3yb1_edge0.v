From L3 Require Import e110_to_h08_path e184_to_e227_upper e20_to_ex5_tie e224_to_e483_uniform e229_to_e302_slope e232_to_e493_land e246_to_h10_exit
 e246_to_i25_sizes e259_to_i38_budget e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e39_to_w08_pow e491_to_e706_join e499_to_e512_hit
 e557_to_e557_band e648_to_x93_return e697_to_h22_four e774_to_xy4_slot2 h17_to_h17_e595_range.
(* The hit of the visit of the line's root C = 4m+15 up to 15 A <= 352 X, A = 12P+16+4x, X = 4^P (lin3x93_route.hit_bandE and lin3x71_child.root_edge). *)
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e41_tow lin3e229_hit.
Import lin3e38_sz lin3e41_tow lin3e223_place lin3e257_measured lin3e259_index lin3e549_bounds lin3e557_fields lin3e229_hit lin3e255_tick lin3e271_full
 lin3e42_fast lin3e38_fin lin3e288_class.
From Coq Require Import Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Section Line.
Context {LINE_ : lin3h15_base.Line}.
Local Transparent lin3e257_budget.localNext lin3e257_gate.scaleR lin3e549_second.normalGap lin3e257_gate.outR lin3e230_cost.thirdGap lin3e257_div.bill lin3e288_reserve.save lowD lin3e288_reserve.hold.
Theorem over_routeEL k u :
 let P:=upperP k in let d:=rootAge u in let x:=lin3h15_e505_pay.exitPay k (callDate u) (S (S d)) in
 7<=k -> lin3h68_root.firstOverL LINE_ k (callDate u) -> k+7<=lin3h16_e511_scale.spanT d ->
 (15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P)%Z ->
 lin3e582_route.childReady (2*S P+2) (lin3e229_hit.hitValue P x (Z.of_N (lin3h16_e507_seq.fee k d))).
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
 pose proof (lin3x93_route.hit_bandE P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x Reg (proj1 B1) ltac:(lia) (proj1 C1) ltac:(lia) O X) as Band.
 destruct (lin3h17_e595_gate.regular_payment k d K Sp) as (Lw & H). fold h in Lw,H.
 assert (Eh:hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x=lin3h16_e507_bill.realHit k d x).
 { unfold lin3h16_e507_bill.realHit. replace (2*d+1)%nat with (S d+d)%nat by lia. replace (2*d+2)%nat with (S d+S d)%nat by lia.
   unfold y. rewrite !lin3h17_e516_origin.rise_mark by lia. reflexivity. }
 rewrite E.
 rewrite Eh in Band |- *.
 change P with (dP (root k h h 3)).
 apply (lin3x71_child.root_edge _ (dkc (root k h h 3)) (djc (root k h h 3)) (dkk (root k h h 3)));[lia|exact (proj2 Band)|].
 exact (eq_trans (lin3h16_e507_bill.charge_window k d h h 3 x ltac:(lia) Lw ltac:(lia)) H).
Qed.
End Line.
