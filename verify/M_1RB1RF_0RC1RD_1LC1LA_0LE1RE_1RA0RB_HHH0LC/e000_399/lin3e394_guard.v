From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e366_train lin3e366_drop lin3e136_gap lin3e233_mark lin3e233_train lin3e203_ret lin3e38_lvk.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma linear_room q e h :
 scales3 q (e-2) -> (power e<=Z.of_nat h)%Z ->
 chargeD q (e-2)+12*sizeD q (e-2)<=h.
Proof.
 intros [H J] B. unfold chargeD,sizeD,z3. unfold power in B.
 replace (e+3) with (S (e+2)) in B by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in B by lia.
 pose proof (lin3e38_lvk.p4_lin (e+2) ltac:(lia)). lia.
Qed.
Theorem drop_guard q e h g V :
 let p:=e-2 in let z:=sizeD q p in
 scales3 q p -> (power e<=Z.of_nat h)%Z ->
 h-chargeD q p<=g ->
 (Z.of_nat (chargeD q p)+12*Z.of_nat z<=V)%Z ->
 12*z<=g /\ (12*Z.of_nat z<=V-Z.of_nat h+Z.of_nat g)%Z /\
 ((0<=gdead z (V-Z.of_nat h))%Z <-> (billD z V<=Z.of_nat h)%Z).
Proof.
 intros p z S0 B G L. pose proof (linear_room _ _ _ S0 B) as U. fold p z in U.
 unfold gdead,billD. lia.
Qed.
