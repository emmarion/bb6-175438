From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e227_upper.
From Coq Require Import List.
Import ListNotations.
From L3 Require Import lin3e38_sz lin3e123_tg lin3e336_class.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma wide_end P y : RegSz P -> Z.of_nat P mod 4=0 ->
 y mod 4=3 -> 8*4^Z.of_nat P<=y-tollL P<16*4^Z.of_nat P ->
 inGZ (Z.to_N (y-tollL P)) (3%nat,2^(2*Z.of_nat P+3),2^(2*Z.of_nat P+4)).
Proof.
 intros R B M H. unfold tollL in *. rewrite (UK_R P R) in *.
 replace (2*Z.of_nat P+4) with (2*Z.of_nat P+3+1) by lia.
 eapply range_class with (x:=8*4^Z.of_nat P); [lia|lia|exact (sized4 P 3 ltac:(lia))|lia].
Qed.
