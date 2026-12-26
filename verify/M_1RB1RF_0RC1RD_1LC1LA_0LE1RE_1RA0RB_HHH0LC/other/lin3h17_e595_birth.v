From L3 Require lin3e20_zone lin3e223_place lin3e230_fire lin3e255_tick lin3e288_class lin3e288_reserve lin3e297_interval lin3e299_loose lin3e38_fin lin3e38_sz lin3e391_range lin3e42_fast lin3e508_dist lin3e512_turn lin3e514_refresh lin3e525_tick lin3e93_sweep lin3h15_base lin3h15_e505_pay lin3h15_e525_plan lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_range lin3h16_e512_turn lin3h16_e513_gap lin3h17_base lin3h17_e512_turn lin3h17_e513_gap lin3h17_e514_place lin3h17_e515_fund lin3h17_e546_gate lin3h17_e557_band lin3h17_e595_range lin3h17_top.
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
From L3 Require Import lin3e230_fire lin3e255_tick lin3e38_fin lin3e223_place lin3e20_zone lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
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
From L3 Require Import lin3e508_dist lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e20_zone lin3e514_refresh lin3e512_turn lin3e508_dist lin3e230_fire lin3e391_range lin3e297_interval lin3e38_sz lin3e93_sweep lin3h15_base lin3h15_e505_pay lin3h15_e525_plan lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_range lin3h16_e512_turn lin3h16_e513_gap lin3h17_base lin3h17_e546_gate lin3h17_e512_turn lin3h17_e513_gap lin3h17_e514_place lin3h17_e515_fund lin3h17_e557_band lin3h17_top lin3h17_e595_range.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque exitPay.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation lock_value := (@lin3h16_e513_gap.lock_value LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation top_four := (@lin3h17_top.top_four LINE_).
Local Notation regular_lands := (@lin3h17_e595_range.regular_lands LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Opaque upperP.
Lemma priced_gaps ka d v :
 (7<=ka)%nat -> (ka+7<=spanT d)%nat -> rootLimit ka (2*d+3) -> loadedW ka v ->
 120*p4 (third ka)<=rest ka d v.
Proof.
 intros K S0 H L. assert (K6:(6<=ka)%nat) by lia.
 destruct (wide_load ka v K6 L) as [A B].
 pose proof (at_four ka d K6 H) as R.
 destruct (proj1 (regular_lands ka d K S0 R)) as [Y [W _]].
 pose proof (bill_interval (upperP ka) (payout ka d) (fee ka d)
    (regA_PL ka 1 ltac:(lia)) Y W) as I.
 change (0<=cost ka d<=8*p4 (third ka)) in I.
 destruct R as (C & _ & D & _).
 pose proof (max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M.
 change (4*M2K ka<=4^Z.of_nat (upperP ka)) in M.
 assert (X:Z.of_nat v<=2*saved ka d v).
 { unfold saved. rewrite lock_value.
   exact (lower_at (upperP ka) v (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)) (regA_PL ka 1 ltac:(lia)) B C ltac:(lia)). }
 unfold rest. lia.
Qed.
Local Open Scope nat_scope.
Lemma priced_birth k d v :
 7<=k -> k+7<=spanT d -> rootLimit k (2*d+3) -> loadedW k v ->
 calls k (2*d) 4 (refreshed d v) [] (startRow (S (S d)) (refund k d)) [placed k d v].
Proof.
 intros K S0 W V. apply top_four. rewrite last_shape. split.
 - assert (F:rich (upperP k) (N.of_nat (v-2))).
   { pose proof (proj2 (wide_load k v ltac:(lia) V)). unfold rich. lia. }
   destruct (regular_gate k d _ K S0 (at_four k d ltac:(lia) W) F) as (_ & h & Pay).
   exists h,h,3. rewrite far_save. exact Pay.
 - pose proof (priced_gaps k d v K S0 W V) as B.
   pose proof (lin3e508_dist.quad_pos (third k)) as U.
   pose proof (proj2 (proj2 (regA_PL k 1 ltac:(lia)))) as P.
   change (RegSz (Pnx (upperP k))) in P.
   pose proof (lin3e299_loose.toll_room _ P) as T. fold (third k) in T.
   change (Rise (Pnx (upperP k)) (rest k d v) [] [placed k d v]).
   unfold placed,loose. apply RiseTop;[unfold Pnx;lia|lia|lia].
Qed.
End Line.
