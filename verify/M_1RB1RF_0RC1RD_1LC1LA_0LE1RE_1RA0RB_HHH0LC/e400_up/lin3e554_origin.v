From L3 Require lin3e238_range lin3e27_geo lin3e39_inst lin3e504_age lin3e504_hist lin3e511_scale lin3e515_fund lin3e516_law lin3e516_origin lin3e547_product lin3e549_normal lin3e549_second lin3e553_scan lin3e554_factor lin3e554_source.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e504_hist lin3e547_product lin3e549_second lin3e549_normal.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e553_scan.
Local Open Scope Z_scope.
Local Opaque upperAmount nearEnd regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e554_source lin3e238_range lin3e516_law lin3e516_origin lin3e515_fund lin3e504_hist lin3e554_factor lin3e504_age lin3e511_scale.
Local Open Scope Z_scope.
Local Opaque lam2 lam3 kap3K lin3e38_k2.kap2K.
Lemma first_weight ka :
 (60<=ka)%nat -> vL lam3 (kap3K ka) (remainder ka 2)=basePrice ka.
Proof.
 intro K. rewrite (full_amount ka 2 K ltac:(lia) ltac:(unfold spanT;lia)).
 rewrite triple_factor by lia. unfold basePrice,startMass,anchor.
 rewrite factor3,aged_mass. pose proof (due_mass ka 2 0 ltac:(lia)) as D.
 rewrite Nat.add_0_r in D. rewrite D.
 change (Z.of_nat (2-1)) with 1. change (Z.of_nat 2) with 2. ring.
Qed.
Local Transparent regularPrice.
Theorem first_upper ka :
 (60<=ka)%nat -> initialUpper ka=remainder ka 2.
Proof.
 intro K. unfold initialUpper. apply recover_price.
 rewrite first_weight by exact K. unfold regularPrice. change (Z.of_nat 0) with 0. ring.
Qed.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
