From Coq Require Import Arith ZArith NArith Lia List Bool.
From L3 Require Import lin3e83_law lin3e134_fast.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition price c a := 7395*c*1021^Z.of_nat a.
Definition limit x a := 2^(x+8*Z.of_nat a).
Definition bracket c x a :=
 0<=x /\ price c a<limit x a /\ 256*limit x a<=1021*price c a.
Lemma lift_price c a i : price c (a+i)=1021^Z.of_nat i*price c a.
Proof.
 unfold price. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. ring.
Qed.
Lemma lift_limit x a i : 0<=x ->
 limit x (a+i)=256^Z.of_nat i*limit x a.
Proof.
 intro H. unfold limit. rewrite Nat2Z.inj_add.
 replace (x+8*(Z.of_nat a+Z.of_nat i)) with (x+8*Z.of_nat a+8*Z.of_nat i) by ring.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. rewrite Z.mul_comm. reflexivity.
Qed.
Lemma tick_limit x a : 0<=x -> limit (x+8) a=256*limit x a.
Proof.
 intro H. unfold limit.
 replace (x+8+8*Z.of_nat a) with (8+(x+8*Z.of_nat a)) by ring.
 rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Definition stride c x a :=
 if 1021^5*price c a <? 256^6*limit x a then 5%nat else 4%nat.
Theorem next_bracket c x a :
 bracket c x a -> bracket c (x+8) (a+stride c x a).
Proof.
 intros (X & A & B).
 assert (L:0<limit x a) by (unfold limit;apply Z.pow_pos_nonneg;lia).
 unfold bracket. rewrite tick_limit,lift_limit,lift_price by lia.
 unfold stride. destruct (1021^5*price c a <? 256^6*limit x a) eqn:E.
 - apply Z.ltb_lt in E.
   change (1021^Z.of_nat 5) with (1021^5). change (256^Z.of_nat 5) with (256^5). lia.
 - apply Z.ltb_ge in E.
   change (1021^Z.of_nat 4) with (1021^4). change (256^Z.of_nat 4) with (256^4). lia.
Qed.
Lemma prior_price c x a : 0<=x ->
 price c (S a)<limit x (S a) -> price c a<limit x a.
Proof.
 intro X. replace (S a) with (a+1)%nat by lia.
 rewrite lift_limit,lift_price by lia.
 change (1021^Z.of_nat 1) with 1021. change (256^Z.of_nat 1) with 256.
 assert (L:0<limit x a) by (unfold limit;apply Z.pow_pos_nonneg;lia). lia.
Qed.
Lemma below_price c x a j : 0<=x -> (a<=j)%nat ->
 price c j<limit x j -> price c a<limit x a.
Proof.
 intros X H. induction H;intro B;[exact B|exact (IHle (prior_price _ _ _ X B))].
Qed.
Lemma up_test c x a : 0<=x ->
 (7395*c*(1021*1021^Z.of_nat a) <? p2 (x+8*Z.of_nat (S a))) =
 (price c (S a) <? limit x (S a)).
Proof.
 intro H. rewrite p2_pow. unfold limit,price. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 reflexivity.
Qed.
Theorem choose c x j : bracket c x j ->
 forall f a, (a<=j<a+f)%nat ->
 upF c x f a (1021^Z.of_nat a)=(j,1021^Z.of_nat j).
Proof.
 intros (X & H & B) f. induction f as [|f IH];intros a A;[lia|].
 cbn [upF]. rewrite up_test by lia.
 destruct (Nat.eq_dec a j) as [->|D].
 - assert (E:(price c (S j) <? limit x (S j))=false) by (apply Z.ltb_ge;replace (S j) with (j+1)%nat by lia;
     rewrite lift_price,lift_limit by lia;
     change (1021^Z.of_nat 1) with 1021;change (256^Z.of_nat 1) with 256;lia).
   rewrite E. reflexivity.
 - assert (E:(price c (S a) <? limit x (S a))=true) by
    (apply Z.ltb_lt;exact (below_price c x (S a) j X ltac:(lia) H)).
   rewrite E. rewrite <-Z.pow_succ_r,<-Nat2Z.inj_succ by lia. apply IH. lia.
Qed.
