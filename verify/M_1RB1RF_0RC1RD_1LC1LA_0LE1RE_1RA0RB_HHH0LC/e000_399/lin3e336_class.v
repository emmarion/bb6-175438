From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e322_limits lin3e227_upper lin3e9_unit.
From Coq Require Import List.
Import ListNotations.
From L3 Require Import lin3e38_sz lin3e123_tg lin3e105_skel.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma range_class z x a : x>0 -> z mod 4=3 -> x=2^a -> x<=z<2*x ->
 inGZ (Z.to_N z) (3%nat,2^a,2^(a+1)).
Proof.
 intros P M Eq B. assert (A:0<=a) by (destruct (Z_lt_ge_dec a 0); [rewrite Z.pow_neg_r in Eq by lia|];lia).
 unfold inGZ,rN. rewrite Z.pow_add_r by lia. change (2^1) with 2. split;lia.
Qed.
Lemma sized4 P a : 0<=a ->
 2^a * 4^Z.of_nat P = 2^(2*Z.of_nat P+a).
Proof. intro H. rewrite Z.pow_add_r,Z.pow_mul_r by lia. rewrite Z.mul_comm. reflexivity. Qed.
Lemma row_mark P y : RegSz P -> Z.of_nat P mod 4=0 ->
 y mod 4=3 -> 0<=y<=5*4^Z.of_nat P ->
 inGZ (Z.to_N (KR P+4-3*y))
   (3%nat,2^(2*Z.of_nat P+4),2^(2*Z.of_nat P+5)).
Proof.
 intros R B M H. rewrite (KR_R P R).
 pose proof (proj1 R). pose proof (L_A P R). pose proof (p4_large P ltac:(lia)).
 replace (2*Z.of_nat P+5) with (2*Z.of_nat P+4+1) by lia.
 eapply range_class with (x:=16*4^Z.of_nat P); [lia|lia|exact (sized4 P 4 ltac:(lia))|lia].
Qed.
Lemma row_end P y : RegSz P -> Z.of_nat P mod 4=0 ->
 y mod 4=3 -> 4*4^Z.of_nat P<=y-tollL P<8*4^Z.of_nat P ->
 inGZ (Z.to_N (y-tollL P)) (3%nat,2^(2*Z.of_nat P+2),2^(2*Z.of_nat P+3)).
Proof.
 intros R B M H. unfold tollL in *. rewrite (UK_R P R) in *.
 replace (2*Z.of_nat P+3) with (2*Z.of_nat P+2+1) by lia.
 eapply range_class with (x:=4*4^Z.of_nat P); [lia|lia|exact (sized4 P 2 ltac:(lia))|lia].
Qed.
