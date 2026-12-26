From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e220_merge lin3e222_guard lin3e28_cert lin3e222_child lin3e19_cert lin3e28_carry lin3e36_deb lin3m3_child lin3e213_pair lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem window_child ka i j w rho m k0 u k :
 (3<=ka)%nat -> (4100<=w)%nat -> paidM ka i j rho m -> let y:=childTest ka i j w in
 0<y -> 2*y<=5*p4 (sizeM ka) ->
 winC (2*S (PK ka)+2) k0 u k (Z.to_N y mod 4^N.of_nat (S u))=true ->
 let P:=childWidth ka in
 exists ct s inc,
 childChk P rho (N.of_nat (w-4)) ct = Some ((2*P+3)%nat,s,4%nat,inc,debc P) /\
 (s<=2*LpN (2*P+3))%N.
Proof.
 intros K W H y A B V P. unfold y in *. pose proof (input_value _ _ _ _ _ H) as U.
 destruct H as (I & _). destruct (width_eq ka) as (X & Y).
 apply (certC_dec _ _ _ k0 u k (debB_cK ka K)).
 apply (certC_intro _ (sizeM ka) _ _ (childTest ka i j w)).
 - exact X.
 - unfold PK. lia.
 - exact I.
 - lia.
 - unfold evenF in U. rewrite U,Y. unfold childTest,psiIn. lia.
 - lia.
 - rewrite <-p4_eq. exact B.
 - rewrite Y. exact V.
Qed.
