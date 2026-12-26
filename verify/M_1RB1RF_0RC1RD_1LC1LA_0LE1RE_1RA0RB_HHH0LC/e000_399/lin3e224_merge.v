From BusyCoq Require Individual62 TM.
From L3 Require lin3b1_jump lin3d31_orbit lin3e0_fastphi lin3e17_valb lin3e190_merge lin3e212_merge lin3e213_contact lin3e222_child lin3e223_cycle lin3e223_eight lin3e223_lower lin3e223_place lin3e224_class lin3e224_cross lin3e224_guard lin3e224_margin lin3e224_rear lin3e92_inv lin3e9_inv lin3e9_unit lin3k_phi lin3r_round lin3r_rules.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e212_merge lin3e92_inv lin3e9_unit lin3e9_inv lin3e222_child lin3e223_place lin3e223_lower lin3e223_cycle lin3e223_eight.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e224_rear lin3e224_class lin3e224_margin lin3e224_guard lin3e17_valb lin3e224_cross.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition highState ka l Xs X y r rho m :=
 scene (evenF (qHigh ka)) rho (ls (ls l (btoks Xs)) (btoks [X])) (N.to_nat m) (y-4) r.
Theorem upper_merge ka l Xs s n g y r :
 3<=ka -> (s<=2*LpN (above ka))%N -> 4100<=y ->
 let d:=(Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s))%Z in
 upperOK ka d ->
 exists rho m, highPaid ka d rho m /\
 ascent ka l Xs s n g (nextRear ka y r) -[tm]->+
 highState ka l Xs (bigToken s n) y r rho m.
Proof.
 intros K T Y d A. unfold d in A |- *. rewrite upperSize in T,A |- *.
 set (G:=N.of_nat (afterChild ka g)).
 replace (Z.of_nat (afterChild ka g)) with (Z.of_N G) in A |- * by (unfold G;lia).
 destruct (upper_cross ka s n G K T A) as (s1 & n1 & rho & m & (_ & _ & X) & M & H).
 exists rho,m. split;[exact H|].
 set (L:=ls l (btoks Xs)).
 specialize (X L (trainS (upperP ka) (N.of_nat y) r)).
 destruct (lin3e17_valb.mergeB_ok _ _ _ _ _ _ _ _ (N.of_nat y)
    (ls L (btoks [bigToken s n])) r M ltac:(clear - Y;lia)) as (_ & _ & Run).
 replace (N.to_nat (N.of_nat y-4)) with (y-4) in Run by lia.
 assert (E:N.to_nat (bigSix ka)=6*Lp (upperP ka)).
 { unfold bigSix. rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia. }
 cbn [trailR] in X. rewrite E in X.
 unfold G in X. rewrite Nat2N.id,lin3d31_orbit.phiO_N in X.
 unfold ascent,nextRear. rewrite upperSize.
 exact (evstep_progress_trans _ _ _ _ X Run).
Qed.
Local Opaque lin3e224_balance.upperBalance newGap afterChild bOf remT lin3e33_lean.T4.
Theorem second_merge ka i t s m u v l Xs y r :
 3<=ka -> gates ka i t -> gates ka (i+8) (S (S t)) ->
 margin ka i t -> largeExp ka i t ->
 carryData ka i t s m -> carryData ka (i+8) (S (S t)) u v -> 4100<=y ->
 let d:=balanced ka (remT ka i (2+t)) in let g:=newGap ka (i+8) (S (S t)) s m in
 upperOK ka d /\
 exists rho a, highPaid ka d rho a /\
 ascent ka l Xs u v g (nextRear ka y r) -[tm]->+
 highState ka l Xs (bigToken u v) y r rho a.
Proof.
 intros K H J B L C D Y d g.
 pose proof (countdown_balance _ _ _ _ _ _ _ _ _ K H J C D) as E.
 rewrite (cycle_shift ka i t K H) in E. change (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) u)=d)%Z in E.
 pose proof (upper_guard ka i t K H B L) as A.
 split;[exact A|]. rewrite <-E.
 exact (upper_merge ka l Xs u v g y r K (proj1 D) Y
  (eq_ind_r (upperOK ka) A E)).
Qed.
