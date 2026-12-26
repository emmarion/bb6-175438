From L3 Require lin3e257_gate lin3e41_fin lin3e534_size lin3e550_first lin3e555_age lin3e562_fields lin3e562_history lin3e563_gate lin3e563_hit lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay outR.
From L3 Require Import lin3e550_first lin3e41_fin lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad outR.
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
From L3 Require Import lin3e555_age lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue ageValue.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque ageBase.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue ageBase.
From L3 Require Import lin3e562_history lin3e562_fields lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent ageBase.
From L3 Require Import lin3e563_gate lin3e534_size lin3e555_age lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue ageValue.
From L3 Require Import lin3e563_hit lin3e93_sweep.
Local Open Scope Z_scope.
Lemma asking_ages k u : (u mod 4=1)%nat ->
 let j:=(S u/2)%nat in let a:=(S u-j)%nat in
 (j<=2+2*a)%nat /\ lastAt k (S u)=ageValue k a j /\
 lastAt k (S (S u))=ageValue k (S a) j.
Proof.
 intros U j a. destruct (slot_offsets u U) as [A [B _]].
 pose proof (Nat.Div0.mul_div_le (S u) 2). unfold lastAt,a,j. split;[lia|].
 rewrite <-B,A. rewrite !age_at by lia.
 replace (S (S u)-S u/2)%nat with (S (S u-S u/2)) by lia. auto.
Qed.
Theorem asking_lands k x u :
 (60<=k)%nat -> firstPrice k x -> (u+3<x)%nat -> (u mod 4=1)%nat ->
 exists h, lands (d3K k h h 0) (lastAt k (u+3)) (askingFee k u).
Proof.
 intros K X H U.
 destruct (asking_bounds k x u K X H) as [L B].
 destruct (asking_ages k u U) as [J [A C]].
 assert (E:=asking_closed k x u K X H). rewrite A,C in E.
 rewrite E in L.
 destruct (history_gate k _ _ _ K J L) as [h W].
 rewrite <-E in L,W. exists h. split;[exact L|]. split;[|exact W].
 change (2*askingHit k u<=5*4^Z.of_nat (extent k)). rewrite p4_eq in B. lia.
Qed.
