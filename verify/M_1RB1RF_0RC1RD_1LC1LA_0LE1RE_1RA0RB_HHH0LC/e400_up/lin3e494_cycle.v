From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e35_cst.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_pair lin3e92_inv lin3e220_merge lin3e220_choice lin3e221_place lin3e493_land lin3e494_front lin3e486_front lin3e221_full lin3e494_place lin3e494_step lin3e222_guard lin3e222_child lin3e222_pair lin3e222_five lin3e38_cyc lin3e223_cycle lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma placed_gap ka i t :
 6<=ka -> 2*(2+S t)+5<=i+2 -> i+4<=12*ka ->
 Z.of_nat (produced ka i t)=cycleGap ka i (2+t).
Proof.
 intros H I J. assert (K:3<=ka) by lia.
 destruct (early_data ka (i+2) (S (2+t)) H ltac:(lia) ltac:(lia)) as (_ & [A _] & _).
 assert (Y:(0<=remT ka (i+2) (S (2+t)))%Z) by lia.
 pose proof (carry_funds _ _ _ K Y) as F.
 destruct (early_data ka (i+4) (2+S t) H ltac:(lia) ltac:(lia)) as (_ & [B _] & _).
 destruct (can_place ka (i+4) (S t) _ F ltac:(lia)) as (_ & E).
 unfold produced,cycleGap. rewrite (UK_K ka K).
 unfold sufficient,countM in F. unfold countM,expense,fixedCost in E. unfold countM.
 replace (2+S t) with (S (2+t)) in E by lia.
 unfold gainM in F,E |- *. lia.
Qed.
Theorem early_cycle ka i t W l r z :
 6<=ka -> 2*(2+S t)+5<=i+2 -> i+6<=12*ka -> 2+S (S t)<=9 ->
 S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 let g:=cycleRear ka i t W in let w:=produced ka i t in
 let L:=two_in ka i (two_in ka (i+2) (two_in ka (i+4) l)) in
 (4100<=w /\ Z.of_nat w=cycleGap ka i (2+t)) /\
 (ccUK ka<=Z.of_nat g /\ p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 exists rho m, paidM ka (i+6) (S (S (2+t))) rho m /\
 placed ka i (S t) L W r -[tm]->+
 mergedM ka l (stripe ka (i+6) (S (S t))) w (olderGap ka g r) rho m.
Proof.
 intros H I J B U V g w L.
 destruct (stripe_return ka i (S t) W (two_in ka (i+2) (two_in ka (i+4) l)) r z
   H ltac:(lia) ltac:(lia) ltac:(lia) V) as (G & F & P).
 replace (2+S t) with (S (2+t)) in F,P,G by lia.
 destruct (pay_bound ka z g ltac:(lia) U G) as (D & R).
 destruct (early_placement ka (i+2) (S t) _ (two_in ka (i+4) l) (frozenM ka (i+2) (S t) W r) H
   ltac:(lia) ltac:(lia) F) as (A & _ & Q).
 replace (i+2+2) with (i+4) in A,Q by lia. fold w in A,Q.
 destruct (stripe_merge ka (i+4) (S (S t)) w l (olderGap ka g r) H
   ltac:(lia) B A) as (rho & m & M & X).
 replace (i+4+2) with (i+6) in M,X by lia.
 replace (2+S (S t)) with (S (S (2+t))) in M by lia.
 split;[exact (conj A (placed_gap ka i t H I ltac:(lia)))|].
 split;[exact (conj D R)|]. exists rho,m. split;[exact M|].
 eapply progress_trans;[exact P|]. eapply progress_trans;[exact Q|exact X].
Qed.
