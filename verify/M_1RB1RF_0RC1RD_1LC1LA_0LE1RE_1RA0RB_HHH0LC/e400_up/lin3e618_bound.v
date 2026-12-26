From L3 Require lin3e216_room lin3e221_loop lin3e471_path lin3e472_room lin3e473_tower lin3e476_entries lin3e476_step lin3e584_plan lin3e597_height lin3e604_sum lin3e618_room lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e476_step lin3e584_plan lin3e597_height lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e197_guard.minGap lin3e91_chain.thrD.
From L3 Require Import lin3e216_room.
Local Open Scope nat_scope.
Local Opaque contactHeight altitude lin3e573_guard.nextHeight lin3e35_kap.P0K.
From L3 Require Import lin3e471_path lin3e472_room lin3e473_tower lin3e476_entries lin3e604_sum lin3e618_room.
Local Open Scope nat_scope.
Local Opaque jump_at.
Lemma length_intro m q total i :
 i=reserve_at true q -> contactHeight (level m)+3<=i ->
 q+16<=altitude (level m) 1 -> (Z.of_nat total<=p4 (q+12))%Z ->
 lengthFits m true q total.
Proof.
 intros -> H U B. split;[exact H|]. split;[lia|].
 eapply Z.le_trans;[exact B|apply compare_p4;lia].
Qed.
Lemma train_length total :
 sweep_credit (Z.of_nat total) -> lengthFits 3 true finalQ total.
Proof.
 intro D. refine (length_intro 3 finalQ total height7 (reserve_true _) (proj1 actual_short) _ (sweep_price _ D)).
 change (finalQ+16<=altitude 7 1).
 pose proof (proj2 (proj2 (proj2 reserve_seven))) as H. unfold finalQ. lia.
Qed.
