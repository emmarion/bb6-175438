From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e201_law lin3e203_ret lin3e203_parent lin3e213_train lin3e216_room lin3e218_space lin3e532_budget lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma ample_room t z g : 20<=t -> sizeV t<=z -> lin3e218_space.ample z g ->
 needed t<=g /\ roomV t g.
Proof.
 intros P Z0 G.
 pose proof (frozen_bound _ P) as F.
 pose proof (compare_p4 (front t) z ltac:(unfold front,sizeV in *;lia)).
 pose proof (compare_p4 (sizeV t) z Z0).
 pose proof (four_pos z). pose proof (four_pos (sizeV t)).
 unfold lin3e218_space.ample in G. unfold frozenLen in F.
 assert (E:power (sizeV t)=(64*p4 (sizeV t))%Z).
 { unfold power. rewrite p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia. change (4^Z.of_nat 3)%Z with 64%Z. lia. }
 unfold roomV. rewrite E. lia.
Qed.
Lemma credit_reserve res e E f : e+2<=E -> E+2<=res -> creditAt res e f -> (38*p4 E<=Z.of_nat f)%Z.
Proof.
 intros A B C. unfold creditAt,power in C.
 replace (4^Z.of_nat (e+3))%Z with (64*p4 e)%Z in C
   by (rewrite p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia;change (4^Z.of_nat 3)%Z with 64%Z;lia).
 pose proof (compare_p4 (S (S e)) E ltac:(lia)) as H1. pose proof (compare_p4 (S (S E)) res ltac:(lia)) as H2.
 rewrite !fourS in H1,H2. pose proof (four_pos e). lia.
Qed.
