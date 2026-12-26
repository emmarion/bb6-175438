From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e233_mark lin3e233_train lin3e366_train lin3e401_scale lin3e605_rear lin3e605_split lin3e476_step lin3e472_return lin3e611_train lin3e611_tail lin3e613_one lin3e613_two lin3e610_bound lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem large_leaf u q e b c l a dst :
 let p:=u-2 in let z:=sizeD q (e-2) in
 64<=p -> scales3 q (e-2) -> far_scale z (farSize true u) ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> b mod 4=1 ->
 keptLeaf true u q e b c l a dst ->
 exists v,(p4 (S (S (p+z)))<=Z.of_nat v)%Z /\ c -[tm]->+ behindV (endSize z p) l v.
Proof.
 intros p z P Scale Size Top Case (j & Mid & (W & n & g & R & Eq & _) & _).
 assert (D:farSize true u=S p) by (unfold farSize,p in *;lia).
 rewrite D in Size.
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E.
 destruct (large_token z p _ W _ l n P Size E (cross_top _ _ _ b Scale Mid) (eq_trans (crossed_residue _ _ _) Case) R)
   as (v & B & Run).
 rewrite Nat2N.id in Run. exists v. split;[exact B|].
 rewrite Eq. unfold right_at,frozen_tail. replace (u-1) with (S p) by exact (eq_sym D). exact Run.
Qed.
Definition paySize u rho := if Nat.eqb rho 1 then u-2 else u-1.
Theorem positive_leaf u q e b c l a dst :
 let p:=paySize u (b mod 4) in let z:=sizeD q (e-2) in
 64<=u-2 -> scales3 q (e-2) -> far_scale z (farSize true u) ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> b mod 4<>0 -> c -[tm]->* dst ->
 keptLeaf true u q e b c l a dst ->
 exists v,(p4 (S (S (p+z)))<=Z.of_nat v)%Z /\ c -[tm]->+ behindV (endSize z p) l v.
Proof.
 intros p z P Scale Size Top Case Run K. unfold p,paySize.
 destruct (Nat.eqb_spec (b mod 4) 1) as [B|B].
 - exact (large_leaf u q e b c l a dst P Scale Size Top B K).
 - destruct (large_two_three u q e b c l a dst Scale Size ltac:(lia) K)
     as (v & H & V).
   exists v. exact (conj H (evstep_progress_trans _ _ _ _ Run V)).
Qed.
