From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e116_abs.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e38_lvk lin3e213_train lin3e212_short lin3e213_pair lin3e212_edge lin3e214_end lin3e216_five lin3e218_limit lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma wide_train q p I :
 (5<=p /\ p+3<=q)%nat -> p4 q-3*p4 (S p)-5*Z.of_nat q<=I ->
 p4 (p+q) <= 3*trv p I.
Proof.
 intros (P & Q) H. rewrite fourS in H.
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as D.
 rewrite !fourS in D.
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as U. rewrite <-p4_eq in U.
 pose proof (four_pos p) as X.
 assert (A:p4 q + 4*p4 p <= 2*I) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) A).
 pose proof (trv_formula p I). rewrite p4plus. nia.
Qed.
Theorem first_train_floor ka a v rho k :
 (3<=ka)%nat -> shortfall ka a v rho k ->
 p4 (height ka)<=3*trainOut (sizeM ka) (countT ka) (margin ka a v).
Proof.
 intros K (_ & E & _ & G & L & _).
 destruct (ranges ka K) as (_ & P & Q).
 apply wide_train;[lia|].
 pose proof (base_range (sizeM ka)) as H.
 unfold value,margin. rewrite <-E.
 unfold countT,sizeM in *. rewrite p4_eq. lia.
Qed.
Lemma gain t z V g :
 p4 z<=3*V ->
 4*p4 (t+S z)<=credit (t+S z) (trv t (nextV z V g)).
Proof.
 intro H. set (I:=nextV z V g).
 assert (A:2*(I+2)<=7*p4 (S z)).
 { unfold I,nextV,dvValue. rewrite fourS. pose proof (four_pos z). lia. }
 pose proof (four_pos t).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 t) ltac:(lia) A).
 pose proof (trv_formula t I).
 unfold credit. rewrite p4plus. nia.
Qed.
Lemma strong_credit ka a v rho k t g :
 (3<=ka)%nat -> shortfall ka a v rho k ->
 let q:=sizeM ka in let p:=countT ka in
 4*p4 (t+S (height ka))<=credit (t+S (height ka))
   (trv t (oddValue (S (p+q)) (newDebt q p (margin ka a v) g))).
Proof.
 intros K J q p. rewrite reset_value.
 apply gain. exact (first_train_floor _ _ _ _ _ K J).
Qed.
