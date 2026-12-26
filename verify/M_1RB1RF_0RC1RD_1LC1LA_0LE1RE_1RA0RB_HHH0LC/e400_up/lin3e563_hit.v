From L3 Require lin3e229_hit lin3e271_full lin3e38_lvl lin3e391_narrow lin3e40_l3 lin3e41_fin lin3e41_tow lin3e42_fast lin3e514_deficit lin3e534_size lin3e550_first lin3e555_order lin3e555_price lin3e562_history lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e229_hit lin3e271_full lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e550_first lin3e40_l3 lin3e41_fin lin3e514_deficit lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e555_order lin3e555_price lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e555_age.ageBase.
From L3 Require Import lin3e38_lvl lin3e514_deficit lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageBase.
From L3 Require Import lin3e562_history lin3e555_price lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e555_age.ageBase.
From L3 Require Import lin3e391_narrow lin3e534_size lin3e555_order lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Lemma last_band k x u : (60<=k)%nat -> firstPrice k x -> (u<x)%nat ->
 0<=lastAt k u<=M3K k.
Proof.
 intros K X H. destruct (proj2 (second_exact k u K) (proj2 (X u) H)) as [[_ B] _].
 destruct (proj1 (B (u/2)%nat (le_n _))) as [L U].
 unfold lastAt. split;[unfold lo3K in L;lia|exact U].
Qed.
Lemma last_order k u v : (60<=k)%nat -> (u<=v)%nat -> lastAt k u<=lastAt k v.
Proof.
 intros K H. unfold lastAt. apply upper_order;try assumption;try (apply Nat.div_le_mono;lia);
   [pose proof (Nat.Div0.mul_div_le u 2)|pose proof (Nat.Div0.mul_div_le v 2)];lia.
Qed.
Definition askingHit k u :=
 hitValue (upstairs k) (lastAt k (u+3)) (Z.of_N (askingFee k u)).
Lemma asking_bounds k x u :
 (60<=k)%nat -> firstPrice k x -> (u+3<x)%nat ->
 0<=askingHit k u /\ 4*askingHit k u<=p4 (extent k).
Proof.
 intros K X H.
 destruct (last_band k x (S u) K X ltac:(lia)) as [A _].
 destruct (last_band k x (S (S u)) K X ltac:(lia)) as [B C].
 destruct (last_band k x (u+3) K X H) as [_ D].
 exact (narrow_value (d3K k 0 0 0) (lastAt k (S u)) (lastAt k (S (S u))) (lastAt k (u+3))
     (lvg3_T k ltac:(lia)) (regA_PL k 2 ltac:(lia))
     (conj A (last_order k (S u) (u+3) K ltac:(lia))) B C D).
Qed.
Lemma asking_closed k x u :
 (60<=k)%nat -> firstPrice k x -> (u+3<x)%nat ->
 askingHit k u=hitY (upstairs k) (lastAt k (S u)) (lastAt k (S (S u))) (lastAt k (u+3)).
Proof.
 intros K X H.
 pose proof (lin3e271_full.train_price (d3K k 0 0 0) _ _ (lvg3_T k ltac:(lia))
   (proj1 (last_band k x (S u) K X ltac:(lia))) (proj1 (last_band k x (S (S u)) K X ltac:(lia)))) as E.
 change (dP (d3K k 0 0 0)) with (upstairs k) in E.
 unfold askingHit,askingFee. rewrite E. apply hit_closed. exact (regPL k 2 ltac:(lia)).
Qed.
