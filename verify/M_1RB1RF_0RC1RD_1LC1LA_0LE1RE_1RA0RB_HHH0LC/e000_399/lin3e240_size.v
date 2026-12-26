From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e224_cross lin3e230_fire lin3e236_deposit lin3e98_frz0.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e213_train lin3e240_guard lin3e238_cross lin3e221_loop lin3e225_path lin3e225_short lin3e226_space lin3e226_train lin3e233_pass lin3e233_train lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fourth_scale n : scales4 (even4 (level n)) (depositSize n).
Proof.
 pose proof (proj1 (deposit_scale n)) as A.
 pose proof (far_scales n) as F. pose proof (proj1 (exit_scale n)).
 unfold scales4,even4,depositSize,z3,third,span3,exitSize,trainExit,childP,front3,qHigh,Pnx in *.
 lia.
Qed.
Lemma rear_cost p : 10<=p ->
 (Z.of_nat (Nfz p)<=16*p4 p)%Z.
Proof.
 intro P. pose proof (frz_room0 p).
 pose proof (p4_Lp p) as L. rewrite fourS in L.
 pose proof (p4_lin p ltac:(lia)) as R. rewrite <-p4_eq in R. lia.
Qed.
