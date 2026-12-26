From L3 Require lin3e41_fin lin3e437_six lin3e550_first lin3e554_source lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e566_ready lin3e566_weight lin3e567_order lin3e568_cut lin3e568_lead lin3e569_paid lin3e570_row lin3e572_step.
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
From L3 Require Import lin3e550_first lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e437_six.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e554_source.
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
From L3 Require Import lin3e565_seed lin3e566_weight.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
From L3 Require Import lin3e566_core lin3e565_tail lin3e566_law lin3e566_ready.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e567_order lin3e565_tail lin3e568_lead lin3e568_cut lin3e566_core lin3e570_row.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e566_weight lin3e566_law lin3e572_step lin3e569_paid.
Local Open Scope nat_scope.
Lemma actual_third k x :
 60<=k -> firstPrice k x -> nextBase (secondD k) (initialUpper k)=thirdValue k 0.
Proof.
 intros K X. pose proof (far_price k x K X).
 pose proof (third_tail x ltac:(lia)) as T. unfold thirdDate in T.
 assert (J:0<thirdLength x) by lia.
 rewrite <-(third_formula k x 0 K X J),real_send.
 exact (eq_sym (start_payment _ _ (stream_ready k x 0 K X J))).
Qed.
Lemma actual_fund k x y u :
 60<=k -> firstPrice k x -> firstThird k x y -> u<=y ->
 (rowFund (d4K k 0 0 0) (thirdValue k 0) u <-> u<y).
Proof.
 intros K X Y U. pose proof (proj1 (proj2 Y)) as L.
 pose proof (third_scan k x y u K X Y ltac:(lia)) as H.
 rewrite (third_iter k x u K X ltac:(lia)) in H. exact H.
Qed.
