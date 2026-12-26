From L3 Require lin3e20_zone lin3e401_scale lin3e476_step lin3e514_deficit lin3e565_seed lin3e573_guard lin3e584_plan lin3e584_space lin3e596_reserve lin3e605_dispatch lin3e605_split lin3e618_range lin3e686_select lin3e687_plan lin3e687_row lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e476_step lin3e565_seed lin3e584_plan lin3e584_space lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left.
From L3 Require Import lin3e573_guard lin3e596_reserve lin3e687_row lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque dbAt lin3e546_gate.rootLimit lin3e606_gate.LevelInv.
From L3 Require Import lin3e605_dispatch lin3e605_split lin3e401_scale lin3e514_deficit lin3e618_range lin3e686_select lin3e687_plan lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 dbAt startDepth.
Definition fitsDepth k z bare q gd :=
 let e:=altitude k (S z) in
 dbAt k z+3<=reserve_at bare q /\ q<=sizeLimit bare e /\
 (Z.of_nat gd<=p4 (e-3))%Z.
Lemma old_range k bare q gd : fitsDepth k 0 bare q gd <-> inRange k bare q gd.
Proof. symmetry. exact (range_test k bare q gd). Qed.
Lemma depth_conditions k z bare q gd :
 fitsDepth k z bare q gd ->
 64<=q-2 /\ far_scale (altitude k (S z)) (farSize bare q).
Proof.
 intros (P & Q & _). destruct (touch_prices k z) as [D E].
 pose proof (altitude_mono k 0 z (Nat.le_0_l _)) as L.
 change (nextHeight k<=altitude k z) in L.
 destruct (reserve_prices k) as [A B]. unfold thirdSize,upstairs,Pnx in B.
 unfold reserve_at in P. unfold sizeLimit in Q. unfold far_scale,farSize.
 destruct bare;repeat split;lia.
Qed.
Lemma selects_depth k z bare q gd : z+6<=k ->
 fitsDepth k z bare q gd -> startDepth k (reserve_at bare q)=z.
Proof.
 intros K (P & Q & _). pose proof (proj1 (touch_prices k z)) as D.
 pose proof (altitude_mono k 0 z (Nat.le_0_l _)) as M.
 assert (H:altitude k 0+3<=reserve_at bare q) by lia.
 pose proof (depth_iff k _ z H) as A.
 pose proof (depth_iff k _ (S z) H) as B.
 unfold sizeLimit in Q. unfold reserve_at in *. destruct bare;lia.
Qed.
