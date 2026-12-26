From L3 Require lin3e550_first lin3e565_seed lin3e565_tail lin3e568_bound lin3e568_cut lin3e568_lead lin3e576_bound lin3e576_gain.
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
From L3 Require Import lin3e550_first.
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
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e555_age.ageBase.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageBase.
Local Open Scope nat_scope.
Local Transparent lin3e555_age.ageBase.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
From L3 Require Import lin3e565_seed.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
From L3 Require Import lin3e565_tail.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e565_tail lin3e568_lead lin3e568_cut lin3e568_bound.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e576_gain lin3e576_bound.
Local Open Scope nat_scope.
Theorem third_minimum k x y :
 60<=k -> firstPrice k x -> firstThird k x y -> x<=14+6*y.
Proof.
 intros K X (_ & H & F). apply Nat.le_ngt. intro L.
 pose proof (third_tail x ltac:(lia)) as T. unfold thirdDate in T.
 pose proof (Nat.Div0.mul_div_le y 2).
 apply (Nat.lt_irrefl y). apply (proj1 (F y H)). apply (proj2 (priced_marker k x y K X H)).
 exact (Z.le_trans _ _ _ (early_marker k x y (y/2) K X ltac:(lia) ltac:(lia))
    (early_value k x (y+y/2) K X ltac:(lia))).
Qed.
Theorem third_interval k x y :
 60<=k -> firstPrice k x -> firstThird k x y ->
 3332<=y /\ x<=14+6*y /\ (1201*Z.of_nat (y-1)<300*Z.of_nat x)%Z.
Proof.
 intros K X Y. pose proof (third_minimum k x y K X Y) as L.
 split;[pose proof (far_price k x K X);lia|].
 exact (conj L (lead_at_cut k x y K X Y)).
Qed.
