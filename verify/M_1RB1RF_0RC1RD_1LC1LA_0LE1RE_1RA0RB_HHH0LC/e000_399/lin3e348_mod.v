From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_law.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e213_train lin3e39_sz lin3e42_fast lin3e237_value lin3e257_div lin3e274_return lin3e292_choose lin3e292_price lin3e292_send.
Import ListNotations.
From L3 Require Import lin3e238_poly lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma price_four P x g : price3 P x g=15*(price3 P x g / 15) /\ (price3 P x g/15) mod 4=3.
Proof.
 destruct (divisors P) as (b & c & E & _).
 assert (D:price3 P x g=15*(price3 P x g / 15)).
 { unfold price3. rewrite E. lia. }
 split;[exact D|].
 unfold price3 in *. unfold CD in *. fold (pc3 P) in *. rewrite !third_ff in *.
 rewrite Z.pow_2_r in D |- *. clear E. lia.
Qed.
Lemma bill_four P x g : RegA P -> (bill P x g/15) mod 4=0.
Proof.
 intros [R [_ D]].
 assert (E:phi3 P 0= -(28*Z.of_nat P+77)) by exact (psiO0_R P R D).
 assert (F:final3 P=4) by exact (uEcQ_R P R D).
 destruct (price_four P x g).
 unfold bill. lia.
Qed.
Lemma read_four P x g G :
 Z.of_N G mod 4=0 -> reading P x g G mod 4=0 /\ choice P x g G=false.
Proof.
 intro H.
 assert (E:reading P x g G mod 4=0).
 { unfold reading. rewrite fourS. pose proof (proj2 (price_four P x g)). lia. }
 split;[exact E|]. unfold choice,parity,bres.
 replace ((-reading P x g G) mod 4) with 0 by lia. reflexivity.
Qed.
Lemma weight_four P x g G :
 RegA P -> 0<=x -> Z.of_N G mod 4=0 -> token P x g mod 4=1 ->
 Z.of_nat (weight P x g G) mod 4=1.
Proof.
 intros R X M T.
 pose proof (yield_floor P x g R X).
 pose proof (proj1 (exact_fees P x g)).
 destruct (price_four P x g). unfold weight. lia.
Qed.
