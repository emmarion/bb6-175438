From L3 Require lin3e39_inst lin3e41_fin lin3e41_tow lin3e42_fast lin3e437_six lin3e549_error lin3e549_fee lin3e550_first lin3e554_source lin3e563_hit lin3e565_lift lin3e565_seed lin3e565_tail lin3e566_core lin3e566_stream.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e549_fee lin3e549_error.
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
Local Opaque lam3 kap3K.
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
Local Opaque lam3 kap3K.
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
From L3 Require Import lin3e563_hit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
From L3 Require Import lin3e565_lift lin3e565_seed lin3e549_fee lin3e549_error lin3e566_stream.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
From L3 Require Import lin3e566_core lin3e565_tail.
Local Open Scope Z_scope.
Lemma local_paid k x h :
 (60<=k)%nat -> firstPrice k x -> (localDate h+3<x)%nat ->
 payable4 (secondD k) (coreAt k h).
Proof.
 intros K X H. destruct (pay_cycle k h) as (A & B & C & D).
 unfold payable4. cbv zeta. change (dlam (secondD k)) with (lamT 1).
 change (dkap (secondD k)) with (kapT k 1).
 rewrite <-lam3_T,<-kap3K_T,<-A,<-B,<-C,<-D.
 exact (conj (proj1 (last_band k x (localDate h) K X ltac:(lia)))
   (conj (last_band k x (S (localDate h)) K X ltac:(lia))
    (conj (proj1 (last_band k x (S (S (localDate h))) K X ltac:(lia)))
          (proj1 (last_band k x (localDate h+3) K X H))))).
Qed.
Theorem stream_ready k x h :
 (60<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 rowReady (secondD k) (initialUpper k) h.
Proof.
 intros K X H.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 pose proof (proj1 (third_tail x ltac:(lia))) as T.
 assert (A:(localDate (S h)+3<x)%nat) by (unfold localDate,thirdDate in *;lia).
 assert (B:(localDate h+3<x)%nat) by (unfold localDate in *;lia).
 assert (U:(localDate h mod 4=1)%nat) by
   (symmetry;apply (Nat.mod_unique _ _ (1+h));unfold localDate;lia).
 assert (D:LvD (secondD k)) by exact (lvg3_T k ltac:(lia)).
 unfold rowReady,cycleReady. split;[exact D|].
 split;[exact (regA_PL k 2 ltac:(lia))|]. split;[exact (local_paid k x h K X B)|].
 rewrite <-step_core by exact (proj1 (proj2 D)). rewrite <-gap_cycle.
 exact (conj (local_paid k x (S h) K X A) (next_rich k x (localDate h) K X U B)).
Qed.
