From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e82_word lin3e136_gap lin3e213_train lin3e214_end.
Import ListNotations.
From L3 Require Import lin3e93_frz lin3e692_band lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 Lp bres.
Definition wakeDebit e := 4*(mf e+1)+12*e+12.
Definition released e J := (-2*J-4+8*p4 e)%Z.
Definition afterDebit e p J := (released e J-Z.of_nat (6*Lp p))%Z.
Definition awakeDrive e p J : sst := (KE,[],S e,afterDebit e p J).
Definition frozenScale e p := 10<=p /\ p+4<=e<=3*p+3.
Lemma debit_bound e p :
 frozenScale e p -> (Z.of_nat (wakeDebit e)+16<=p4 p /\ 256*p4 p<=p4 e)%Z.
Proof.
 intros [P H]. split.
 - pose proof (scale_square p P). unfold wakeDebit,mf. nia.
 - pose proof (compare_p4 (S (S (S (S p)))) e ltac:(lia)). rewrite !fourS in H0. lia.
Qed.
Lemma wake_fits e p J :
 frozenScale e p -> driveBand e J ->
 wakeDebit e<=6*Lp p /\ (8<=lval [0%nat] e J /\
 2*lval [0%nat] e J+Z.of_nat (wakeDebit e)+4<=8*p4 e)%Z.
Proof.
 intros F [A B]. destruct (debit_bound _ _ F).
 pose proof (p4_Lp p) as Q. rewrite fourS in Q.
 pose proof (four_pos p).
 destruct (bres_spec J) as (? & _ & M).
 unfold lval. change (hv [0%nat]) with 0%Z. lia.
Qed.
Lemma release_bounds e p J :
 frozenScale e p -> driveBand e J ->
 (248*p4 p<=afterDebit e p J /\ afterDebit e p J<=8*p4 e)%Z /\
 bres (afterDebit e p J)<3.
Proof.
 intros F [A B]. destruct (debit_bound _ _ F).
 pose proof (p4_Lp p) as Q. rewrite fourS in Q.
 pose proof (four_pos p).
 destruct (bres_spec (afterDebit e p J)) as (a & L & M).
 unfold afterDebit,released in *. lia.
Qed.
