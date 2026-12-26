From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e302_test lin3e27_geo.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition drift l C V N t :=
 muL l^Z.of_nat N * lamNext l^Z.of_nat t * V < l^Z.of_nat (S N) * C.
Lemma four_turns l C V N t :
 2<=l -> (0<t)%nat ->
 (fits_weight l C V (N+2*t) (4*t-1) <-> drift l C V N t).
Proof.
 intros L P. unfold fits_weight,drift,lamNext.
 assert (H:0<l^Z.of_nat (2*t-1)) by (apply Z.pow_pos_nonneg;lia).
 assert (X:l^Z.of_nat (4*t-1)=l^Z.of_nat (2*t-1)*l^Z.of_nat (2*t)).
 { rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (Y:l^Z.of_nat (N+2*t)=l^Z.of_nat (2*t-1)*l^Z.of_nat (S N)).
 { rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 rewrite X,Y,Nat2Z.inj_add,Z.pow_add_r by lia.
 rewrite <-Z.pow_mul_r by lia. rewrite Z.pow_mul_l by lia.
 replace (2*Z.of_nat t) with (Z.of_nat (2*t)) by lia.
 symmetry. transitivity (l^Z.of_nat (2*t-1)*(muL l^Z.of_nat N*(l^Z.of_nat (2*t)*muL l^Z.of_nat (2*t))*V) < l^Z.of_nat (2*t-1)*(l^Z.of_nat (S N)*C)).
 - apply Z.mul_lt_mono_pos_l. exact H.
 - match goal with |- (?a < ?b <-> ?c < ?d) =>
   replace a with c by ring; replace b with d by ring end. reflexivity.
Qed.
