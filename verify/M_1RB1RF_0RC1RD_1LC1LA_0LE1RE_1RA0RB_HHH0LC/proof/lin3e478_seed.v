From L3 Require lin3e134_pat lin3e134_tok.
From L3 Require Import e134_to_i06_rear e83_to_e105_model.
From Coq Require Import Arith ZArith NArith Lia List Bool.
Import lin3e134_tok lin3e134_pat lin3e83_law lin3e478_ratio.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition start_at ka y := 2*Z.of_nat ka+y.
Lemma seed_bracket ka y a : (3<=ka)%nat ->
 ((y=21 /\ a=1%nat) \/ (y=23 /\ a=2%nat) \/ (y=25 /\ a=3%nat) \/ (y=27 /\ a=4%nat)) ->
 bracket (cqK ka) (start_at ka y) a.
Proof.
 intros K C.
 assert (U:64<=uK ka) by (change (4^3<=4^Z.of_nat ka);apply Z.pow_le_mono_r;lia).
 assert (T:limit (start_at ka y) a=uK ka*2^(y+8*Z.of_nat a)).
 { unfold limit,start_at. rewrite <-Z.add_assoc,Z.pow_add_r,Z.pow_mul_r
    by (destruct C as [[-> _]|[[-> _]|[[-> _]|[-> _]]]];lia).
   reflexivity. }
 unfold bracket. rewrite T. unfold price,cqK,start_at.
 destruct C as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];lia.
Qed.
(* A crossing is allowed exactly while the price is below the limit. *)
Lemma token_price ka i x a : (3<=ka)%nat -> x+8=pK ka+6-4*Z.of_nat i ->
  0<=expZ (i+2) (a+2) ->
  (5*Yq ka (i+2) (a+2) < 2^pK ka <-> price (cqK ka) a < limit x a).
Proof.
  intros K X E.
  pose proof (scaled_lt ka K (i+2) (a+2) 5 0 E ltac:(lia) ltac:(lia)) as T.
  unfold xiZ in T. rewrite !Z.add_0_r in T.
  replace (a+2-2)%nat with a in T by lia.
  replace (pK ka+6-4*Z.of_nat (i+2)) with x in T by lia. exact T.
Qed.
