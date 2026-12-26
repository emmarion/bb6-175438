From L3 Require lin3e41_fin lin3e537_cross lin3e550_first lin3e554_actual lin3e555_age lin3e555_price.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e550_first lin3e537_cross lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e554_actual.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e555_price.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque ageBase.
From L3 Require Import lin3e537_cross.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope nat_scope.
Lemma first_admission k :
 60<=k -> loneAdmission (d3K k 0 0 0) (ageBase k 0).
Proof.
 intro K. destruct (first_price k ltac:(lia)) as (x & X & _).
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 assert (S:secondTests k 0) by (apply (proj2 (second_exact k 0 K)),(proj2 (X 0));lia).
 destruct (proj2 (bill_equiv k 0 (Some 0%N) ltac:(lia) eq_refl) S) as [B F].
 exact (conj (B 0 0 0) F).
Qed.
