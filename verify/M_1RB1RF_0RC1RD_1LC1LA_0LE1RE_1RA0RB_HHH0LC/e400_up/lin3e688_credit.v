From L3 Require lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e41_tow lin3e42_fast lin3e476_step lin3e550_first lin3e584_plan lin3e584_row lin3e597_cut lin3e614_save lin3e618_range lin3e619_band lin3e619_guard lin3e621_exit lin3e686_room lin3e687_plan lin3e687_range lin3e688_leaf lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e476_step lin3e584_row lin3e584_plan lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left.
From L3 Require Import lin3e42_fast lin3e686_room lin3e550_first lin3e597_cut lin3e213_train lin3e214_end lin3e216_room lin3e614_save lin3e619_band lin3e619_guard lin3e621_exit lin3e618_range lin3e687_plan lin3e687_range lin3e688_leaf lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e687_row.dbAt.
Theorem paid_band k z bare q gd v :
 let P:=dP (profile k z) in
 7<=k -> z+7<=k -> fitsDepth k z bare q gd ->
 exitBand q (altitude k (S z)) v ->
 wideCredit P v /\ (Z.of_nat v<=p4 (Pnx (Pnx P)))%Z.
Proof.
 intros P K L (A & B & _) [Lo Hi].
 destruct (touch_prices k z) as [D E]. fold P in D,E.
 pose proof (proj2 (reserve_space k z K ltac:(lia))) as T. fold P in T.
 unfold reserve_at in A. unfold sizeLimit in B.
 split.
 - eapply Z.le_trans;[|exact Lo]. apply compare_p4. unfold Pnx,PEof. destruct bare;lia.
 - eapply Z.le_trans with (p4 (q+altitude k (S z)+5)).
   + rewrite p4plus. change (p4 5) with 1024%Z. pose proof (four_pos (q+altitude k (S z))). lia.
   + apply compare_p4. unfold PEof in T. unfold Pnx. destruct bare;lia.
Qed.
Theorem short_payment k z bare q gd v x y :
 7<=k -> z+7<=k -> firstPrice k x -> thirdLimit k x y ->
 fitsDepth k z bare q gd -> exitBand q (altitude k (S z)) v ->
 shortInterval (dP (profile k (S z))) (rowClock k z 0) (sendAt k z v).
Proof.
 intros K L X Y G V. destruct (paid_band _ _ _ _ _ _ K L G V) as [B T].
 destruct (caller_data k x y z K X Y L) as (_ & _ & _ & H).
 exact (transfer_short (profile k z) (amount k z) 0 v (profile k (S z))
    (regA_PL k (S (S (rowIndex z))) ltac:(lia)) B T (H 0 ltac:(lia)) (proj1 (profile_next k z))
    (regA_PL k (S (S (rowIndex (S z)))) ltac:(lia)) _ (child_admts k z K L)).
Qed.
