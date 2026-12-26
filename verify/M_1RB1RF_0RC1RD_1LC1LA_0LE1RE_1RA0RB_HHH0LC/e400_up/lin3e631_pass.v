From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3d25_train lin3e213_contact lin3e213_train lin3e216_room lin3e38_lvk lin3e51_wake lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma run_markers q p d B l s :
 10<=p -> p+3<=q<=2*p ->
 (p4 q<=2*d /\ 2*d<3*p4 q)%Z -> ready q d B ->
 exists last,point q d B l (trainR (dts p) s) -[tm]->* last /\
    tailState q p d B l s last.
Proof.
 intros P Q (L & U) Ready.
 assert (A:10<=p /\ p<=q<=2*p) by lia.
 pose proof (base_range q).
 assert (D:(2*value q d<3*p4 q)%Z) by (unfold value;lia).
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as Scale. rewrite !fourS in Scale.
 assert (ScaleR:reserve q p d /\ 28*q+36<=lin3e213_train.gap (p-1)).
 { pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as T. rewrite <-p4_eq in T.
   pose proof (gapZ (p-1)) as Y. replace (S (p-1)) with p in Y by lia.
   unfold reserve,value. lia. }
destruct p as [|p];[lia|]. replace (S p-1) with p in ScaleR by lia.
   destruct (across_train q p d B l s _ (conj (proj1 ScaleR) (conj Ready eq_refl)) (proj2 ScaleR))
    as (mid & last & Run & _ & Step & Tail).
   exists last. exact (conj (evstep_trans _ _ _ _ Run Step) Tail).
Qed.
