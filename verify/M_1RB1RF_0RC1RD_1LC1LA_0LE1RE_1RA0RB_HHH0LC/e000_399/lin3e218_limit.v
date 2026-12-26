From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e116_abs.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e194_cut.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e214_end lin3e215_cut lin3e216_five lin3e126_foldz lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fee z := 4*(mdeZ (Z.of_nat z)+1)+12*Z.of_nat z+24.
Definition credit z V := 32*p4 z-8*(V+2).
Definition bill z := fee z+12*Z.of_nat (S (S z))+16.
Lemma bill_bound p q : (10<=p)%nat -> (q<=2*p+4)%nat ->
 bill (p+q)<=p4 p.
Proof.
 intros P Q. pose proof (scale_square _ P).
 unfold bill,fee,mdeZ. rewrite !Nat2Z.inj_succ,!Nat2Z.inj_add. nia.
Qed.
Lemma discount p q I :
 I+2<=4*p4 q-1 ->
 8*p4 p<=credit (p+q) (trv p I).
Proof.
 intro H. pose proof (four_pos p).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) H).
 pose proof (trv_formula p I).
 unfold credit. rewrite p4plus. nia.
Qed.
Lemma reset_value q p d g :
 oddValue (S (p+q)) (newDebt q p d g) =
 nextV (p+q) (trainOut q p d) g.
Proof. unfold oddValue,oddU,newDebt,deficit,familyO,posO. ring. Qed.
Theorem second_credit q p d g t :
 (10<=t)%nat -> (S (p+q)<=2*t+4)%nat ->
 0<=trainOut q p d ->
 let z:=(t+S (p+q))%nat in
 let I:=oddValue (S (p+q)) (newDebt q p d g) in
 bill z<=credit z (trv t I).
Proof.
 intros T Q H z I. pose proof (bill_bound _ _ T Q) as A.
 pose proof (four_pos t). unfold z,I. rewrite reset_value.
 eapply Z.le_trans;[|apply discount].
 - lia.
 - unfold nextV,dvValue. rewrite fourS. lia.
Qed.
Lemma fee_nonneg z : 0<=fee z.
Proof. unfold fee,mdeZ. nia. Qed.
Lemma select0 z V :
 bres V=2%nat -> 2<=V -> bill z<=credit z V ->
 let k:=Z.to_nat (fee z) in
 Z.of_nat k=fee z /\
 vendV (KE,[0%nat],z,V) (N.of_nat k) =
 Some (KE,[],S (S z),credit z V-Z.of_nat k).
Proof.
 intros R H P k. pose proof (fee_nonneg z).
 assert (E:Z.of_nat k=fee z) by (unfold k;lia).
 split;[exact E|].
 unfold vendV,lval. rewrite R,nat_N_Z. change (hv [0%nat]) with 0.
 unfold bill,credit in P. unfold fee in P,E.
 change (Z.of_nat 0) with 0. change (Z.of_nat 2) with 2.
 destruct (bres_spec V) as (u & D & B).
 repeat match goal with |- context[(?a <=? ?b)%Z] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
 cbn [andb]. unfold credit. f_equal. f_equal. ring.
Qed.
