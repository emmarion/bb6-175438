From L3 Require lin3e223_place lin3e229_hit lin3e255_tick lin3e257_measured lin3e259_index lin3e271_full lin3e288_class lin3e38_fin lin3e38_sz lin3e41_tow lin3e42_fast lin3e504_hist lin3e504_update lin3e505_pay lin3e507_bill lin3e507_seq lin3e516_origin lin3e546_order lin3e548_cut lin3e549_bounds lin3e557_band lin3e557_fields lin3e595_gate lin3x71_child lin3x93_return.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_sz lin3e41_tow lin3e223_place lin3e257_measured lin3e504_hist.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.valueAt.
From L3 Require Import lin3e259_index lin3e548_cut lin3e504_update.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e505_pay lin3e548_cut lin3e504_hist lin3e259_index lin3e549_bounds lin3e595_gate lin3e557_band lin3e557_fields lin3e507_seq lin3e229_hit lin3e255_tick lin3e516_origin lin3e507_bill lin3e271_full lin3e546_order lin3e42_fast.
Local Open Scope nat_scope.
Local Transparent lin3e27_geo.lam2.
From L3 Require Import lin3e38_fin lin3e288_class.
From Coq Require Import Bool.
Local Open Scope nat_scope.
Theorem hit_band23 P b c x : RegSz P ->
 (0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P -> b<=x ->
 1024*4^Z.of_nat P*x+256*4^Z.of_nat P+8<=5888*(4^Z.of_nat P*4^Z.of_nat P) ->
 4*Z.of_nat (2*S P+2)+8<=hitY P b c x /\ 8*hitY P b c x+8<=23*4^Z.of_nat (2*S P+2))%Z.
Proof.
 intros Reg B0 B1 C0 C1 O X. pose proof (A_big _ Reg). pose proof (n_A _ Reg).
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4)%Z by lia.
 rewrite !Z.pow_add_r by lia. change (4^4)%Z with 256%Z. unfold hitY.
 replace (Z.of_nat (2*S P+2)) with (2*Z.of_nat P+4)%Z by lia.
 set (A:=(4^Z.of_nat P)%Z) in *.
 assert (0<=A*(x-b))%Z by (apply Z.mul_nonneg_nonneg;lia).
 assert (0<=A*b)%Z by (apply Z.mul_nonneg_nonneg;lia).
 replace (A*(32+128*(x-b)))%Z with (32*A+128*(A*(x-b)))%Z by ring.
 assert (A*(x-b)=A*x-A*b)%Z by ring.
 replace (1024*A*x)%Z with (1024*(A*x))%Z in X by ring.
 split;lia.
Qed.
Local Transparent lin3e257_budget.localNext lin3e257_gate.scaleR lin3e504_hist.due lin3e549_second.normalGap lin3e257_gate.outR lin3e230_cost.thirdGap lin3e257_div.bill fee lin3e288_reserve.save lowD lin3e288_reserve.hold.
Theorem over_route23 k u :
 let P:=upperP k in let d:=rootAge u in let x:=exitPay k (callDate u) (S (S d)) in
 7<=k -> firstOver k (callDate u) ->
 (1024*4^Z.of_nat P*x+256*4^Z.of_nat P+8<=5888*(4^Z.of_nat P*4^Z.of_nat P))%Z ->
 lin3x93_return.route23 P x (fee k d).
Proof.
 intros P d x K F X. set (h:=paymentWidth k d). set (y:=exitPay k).
 assert (EC:callDate u=2*d+3) by (unfold callDate,d,rootAge;lia).
 pose proof (proj1 F (2*d+2) ltac:(lia)) as L.
 assert (B:forall q m,(q<=2*d+2)%nat -> m=markerAt 2 q -> (0<=y q m<=M2K k)%Z).
 { intros q m Q M. exact (actual_range k q m (2*d+2) ltac:(lia) Q L M). }
 pose proof (B (2*d+1) (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as B1.
 pose proof (B (2*d+2) (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as C1.
 assert (O:(y (2*d+1)%nat (S d)<=x)%Z).
 { unfold x,y. rewrite EC,<-!mark_out by lia. unfold mark. rewrite !written_value by lia.
   eapply Z.le_trans;[apply later_index;[lia|lia]|].
   eapply Z.le_trans;[apply later_index;[lia|lia]|].
   replace (S (S (S (2*d+1)))) with (S (2*d+3)) by lia. apply older_index;lia. }
 pose proof (max_width _ (root_ok k 0 0 0 ltac:(lia))) as M. change (4*M2K k<=4^Z.of_nat P)%Z in M.
 pose proof (proj1 (regA_PL k 1 ltac:(lia))) as Reg. change (RegSz P) in Reg.
 assert (E:hitValue P x (Z.of_N (fee k d))=hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x).
 { change (hitValue (dP (lowD k 3)) x (Z.of_N (train_cost (dP (lowD k 3)) (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d))))=
     hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x).
   rewrite (train_price (lowD k 3) _ _ (root_ok k (k+5) (k+6) 3 ltac:(lia)) (proj1 B1) (proj1 C1)).
   exact (hit_closed P _ _ x Reg). }
 pose proof (hit_band23 P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x Reg (proj1 B1) ltac:(lia) (proj1 C1) ltac:(lia) O X) as Band.
 destruct (regular_payment k d K) as (Lw & H).
 assert (Eh:hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x=realHit k d x).
 { unfold realHit. replace (2*d+1)%nat with (S d+d)%nat by lia. replace (2*d+2)%nat with (S d+S d)%nat by lia.
   unfold y. rewrite !rise_mark by lia. reflexivity. }
 unfold lin3x93_return.route23. cbv zeta. rewrite E. split;[exact (proj1 Band)|]. split;[exact (proj2 Band)|].
 rewrite Eh in Band |- *.
 change P with (dP (root k h h 3)).
 apply (lin3x71_child.root_room _ (dkc (root k h h 3)) (djc (root k h h 3)) (dkk (root k h h 3)));[lia|exact (proj2 Band)|].
 exact (eq_trans (charge_window k d h h 3 x ltac:(lia) Lw ltac:(lia)) H).
Qed.
