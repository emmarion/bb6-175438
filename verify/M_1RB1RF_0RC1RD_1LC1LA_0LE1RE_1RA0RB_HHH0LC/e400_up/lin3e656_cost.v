From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e15_ucls lin3e15_inst lin3e39_ncfz lin3e40_x.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e15_psi.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition next_cost c := exists v,
 okG v /\ length v=length (uvi c) /\ idx v+1=idx (uvi c) /\
 2<=idx (uvi c) /\ (Ev (uvi c)-Ev v=4)%Z.
Lemma cz_cost : next_cost (ucz3 lin3k_phi.pA).
Proof. exists [lin3k_phi.pA;pD;pD;pDp]. vm_compute. repeat split;try reflexivity;discriminate. Qed.
Lemma cb_cost : next_cost ucb3.
Proof. exists [pBp]. vm_compute. repeat split;try reflexivity;discriminate. Qed.
Lemma cf_cost : next_cost ucf3A.
Proof. exists [pB;lin3k_phi.pA;pBp]. vm_compute. repeat split;try reflexivity;discriminate. Qed.
