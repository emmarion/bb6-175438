From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e549_gate lin3e549_second lin3e549_normal lin3e547_unit lin3e302_positive.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma price_before l B X u :
 2<=l -> 0<X ->
 priceTest l B (l^Z.of_nat (S u)*X) (S u/2) ->
 priceTest l B (l^Z.of_nat u*X) (u/2).
Proof.
 intros L P. unfold priceTest.
 assert (E:(S u/2=u/2 \/ S u/2=S (u/2))%nat).
 { pose proof (Nat.div_mod u 2 ltac:(lia)). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
   pose proof (Nat.div_mod (S u) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)). lia. }
 assert (M:2<=muL l) by (unfold muL;lia).
 assert (A:0<muL l^Z.of_nat (u/2)*(l^Z.of_nat u*X))
   by (repeat apply Z.mul_pos_pos;try apply Z.pow_pos_nonneg;lia).
 set (v:=muL l^Z.of_nat (u/2)*(l^Z.of_nat u*X)) in *.
 destruct E as [E|E];rewrite E,!Nat2Z.inj_succ,!Z.pow_succ_r by lia.
 - replace (muL l^Z.of_nat (u/2)*(l*l^Z.of_nat u*X)) with (l*v) by (unfold v;ring). nia.
 - replace (muL l*muL l^Z.of_nat (u/2)*(l*l^Z.of_nat u*X)) with (l*(muL l*v)) by (unfold v;ring).
   rewrite <-Z.mul_assoc,<-Z.mul_lt_mono_pos_l by lia. nia.
Qed.
Lemma base_positive ka : (6<=ka)%nat -> 0<basePrice ka.
Proof.
 intro K. unfold basePrice.
 pose proof (proj1 (proj2 (proj2 (initial_ratio ka K)))) as B.
 apply Z.mul_pos_pos;[apply factor_pos;unfold lam2;lia|].
 apply Z.mul_pos_pos;[unfold muL,lam2;lia|]. apply Z.mul_pos_pos;[unfold lam2;lia|exact B].
Qed.
Local Opaque basePrice lam3.
Theorem earlier_accepts ka u v :
 (6<=ka)%nat -> (u<=v)%nat -> accepts ka v -> accepts ka u.
Proof.
 intros K B. induction B as [|v B IH];[auto|].
 intro H. apply IH. exact (price_before lam3 _ _ v
    (lamNext_ge lam2 ltac:(unfold lam2;lia)) (base_positive ka K) H).
Qed.
