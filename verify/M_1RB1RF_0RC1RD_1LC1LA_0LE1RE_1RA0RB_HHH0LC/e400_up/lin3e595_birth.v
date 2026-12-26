From L3 Require lin3e20_zone lin3e223_place lin3e224_cross lin3e230_fire lin3e233_train lin3e255_tick lin3e288_class lin3e288_reserve lin3e297_interval lin3e299_loose lin3e366_train lin3e371_drain lin3e371_end lin3e373_return lin3e38_fin lin3e38_sz lin3e391_range lin3e42_fast lin3e476_step lin3e505_pay lin3e507_seq lin3e508_dist lin3e512_range lin3e512_turn lin3e513_gap lin3e514_link lin3e514_place lin3e514_refresh lin3e515_fund lin3e525_plan lin3e525_tick lin3e546_gate lin3e557_band lin3e559_launch lin3e595_range lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e42_fast lin3e525_tick lin3e288_class.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e224_cross lin3e230_fire lin3e255_tick lin3e505_pay lin3e546_gate lin3e38_fin lin3e223_place lin3e525_plan lin3e20_zone lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token exitPay lin3e257_gate.outR.
From L3 Require Import lin3e299_loose lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e515_fund lin3e508_dist lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e476_step lin3e20_zone lin3e507_seq lin3e557_band lin3e366_train lin3e514_refresh lin3e514_link lin3e514_place lin3e512_turn lin3e513_gap lin3e508_dist lin3e230_fire lin3e525_plan lin3e559_launch lin3e373_return lin3e233_train lin3e224_cross lin3e371_drain lin3e371_end lin3e391_range lin3e297_interval lin3e38_sz lin3e595_range lin3e515_fund lin3e512_range lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma regular_load ka v : (6<=ka)%nat -> loaded ka v ->
 256*p4 (third ka)<=Z.of_nat v /\
 2*(2+3072*(p4 (upperP ka)*p4 (upperP ka)))<=Z.of_nat v.
Proof.
 intros K Low. unfold loaded in Low.
 assert (D:(third ka+4<=S (jump_at ka))%nat).
 { unfold jump_at,jumpSize,sizeD,z3,throughD,endHeight,third,qHigh,upperP,Pnx. lia. }
 pose proof (quad_le _ _ D) as B. rewrite quad_plus in B. change (p4 4) with 256 in B.
 assert (H:(upperP ka+upperP ka+7<=third ka)%nat) by (unfold third,Pnx;lia).
 pose proof (quad_le _ _ H) as X. rewrite !quad_plus in X. change (p4 7) with 16384 in X.
 pose proof (quad_pos (third ka)). split;lia.
Qed.
Local Opaque upperP.
Lemma priced_gaps ka d v :
 (7<=ka)%nat -> rootLimit ka (2*d+3) -> loaded ka v ->
 120*p4 (third ka)<=lin3e513_gap.rest ka d v.
Proof.
 intros K H L. assert (K6:(6<=ka)%nat) by lia.
 destruct (regular_load ka v K6 L) as [A B].
 pose proof (at_four ka d K6 H) as R.
 destruct (proj1 (regular_lands ka d K R)) as [Y [W _]].
 pose proof (bill_interval (upperP ka) (payout ka d) (fee ka d)
    (regA_PL ka 1 ltac:(lia)) Y W) as I.
 change (0<=lin3e513_gap.cost ka d<=8*p4 (third ka)) in I.
 destruct R as (C & _ & D & _).
 pose proof (max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M.
 change (4*M2K ka<=4^Z.of_nat (upperP ka)) in M.
 assert (X:Z.of_nat v<=2*lin3e513_gap.saved ka d v).
 { unfold lin3e513_gap.saved. rewrite lock_value.
   exact (lower_at (upperP ka) v (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)) (regA_PL ka 1 ltac:(lia)) B C ltac:(lia)). }
 unfold lin3e513_gap.rest. lia.
Qed.
Local Open Scope nat_scope.
Lemma priced_birth k d v :
 7<=k -> rootLimit k (2*d+3) -> loaded k v ->
 calls k (2*d) 4 (refreshed d v) [] (startRow (S (S d)) (refund k d)) [placed k d v].
Proof.
 intros K W V. apply top_four. rewrite last_shape. split.
 - assert (F:rich (upperP k) (N.of_nat (v-2))).
   { pose proof (proj2 (regular_load k v ltac:(lia) V)). unfold rich. lia. }
   destruct (regular_gate k d _ K (at_four k d ltac:(lia) W) F) as (_ & h & Pay).
   exists h,h,3. rewrite far_save. exact Pay.
 - pose proof (priced_gaps k d v K W V) as B.
   pose proof (lin3e508_dist.quad_pos (third k)) as U.
   pose proof (proj2 (proj2 (regA_PL k 1 ltac:(lia)))) as P.
   change (RegSz (Pnx (upperP k))) in P.
   pose proof (lin3e299_loose.toll_room _ P) as T. fold (third k) in T.
   change (Rise (Pnx (upperP k)) (lin3e513_gap.rest k d v) [] [placed k d v]).
   unfold placed,loose. apply RiseTop;[unfold Pnx;lia|lia|lia].
Qed.
