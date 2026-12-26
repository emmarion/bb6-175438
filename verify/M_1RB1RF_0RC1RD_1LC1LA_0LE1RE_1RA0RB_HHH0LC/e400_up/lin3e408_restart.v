From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e368_opening lin3e376_scalar lin3e377_prices lin3e377_step.
Import ListNotations.
From L3 Require Import lin3e214_end lin3e359_return lin3e105_skel.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma remaining_mod q p d g :
 let b:=Z.to_nat (remainingFar false q p d g) in
 0<b -> (Z.of_nat b mod 4=Z.of_nat g mod 4)%Z.
Proof.
 unfold remainingFar. cbv zeta. unfold debtR,dvValue. rewrite p4S'. lia.
Qed.
Lemma restart_mod n y g : branch n=false ->
 let '(_,b):=restartMap n y g in 0<b ->
 (Z.of_nat b mod 4=Z.of_nat g mod 4)%Z.
Proof.
 intro Br. unfold restartMap,contactMap. cbv zeta.
 replace (remainingFar (branch n)) with (remainingFar false) by (rewrite Br;reflexivity).
 apply remaining_mod.
Qed.
