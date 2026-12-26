From Coq Require Import Arith ZArith NArith Lia List Bool.
From L3 Require Import lin3e83_law lin3e134_fast.
Import ListNotations.
From L3 Require Import lin3e478_ratio lin3e478_gen.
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
Lemma seed_one c p x a :
 (1<=a)%nat -> bracket c x a ->
 known c p x a [entry c p x a].
Proof.
 intros A B. split;[exact A|]. split;[exact B|]. split;[exists [];reflexivity|].
 intros n N. unfold entry. cbn [chkW]. replace (x+8-8) with x by lia.
 rewrite bracket_ent by exact B. unfold roomb.
 repeat rewrite andb_true_iff. repeat split;try (apply Nat.leb_le;lia);try (apply Nat.ltb_lt;lia).
 - apply orb_true_iff. left. apply Nat.ltb_lt. lia.
 - apply Z.eqb_refl.
Qed.
Theorem all_schedules ka y a k :
 (1<=a<8)%nat -> bracket (cqK ka) (start_at ka y) a ->
 let x:=start_at ka y in let p:=2*pK ka+2 in
 known (cqK ka) p (x+8*Z.of_nat k) (final_count (cqK ka) x a k)
   (endW ka y (S k)).
Proof.
 intros A B x p. unfold endW. cbn [genR]. fold x p.
 pose proof (choose _ _ _ B 8 0 ltac:(lia)) as T.
 change (1021^Z.of_nat 0) with 1 in T. unfold start_at in T. rewrite T.
 exact (generate _ p k _ _ _ (seed_one _ _ _ _ (proj1 A) B)).
Qed.
Theorem arbitrary_chk ka y a k n :
 (1<=a<8)%nat -> bracket (cqK ka) (start_at ka y) a ->
 (final_count (cqK ka) (start_at ka y) a k+2<=n)%nat ->
 chkW (cqK ka) (2*pK ka+2) (start_at ka y+8*Z.of_nat (S k)) n (endW ka y (S k))=true.
Proof.
 intros A B N. destruct (all_schedules ka y a k A B) as (_ & _ & _ & C).
 replace (start_at ka y+8*Z.of_nat (S k)) with (start_at ka y+8*Z.of_nat k+8) by lia.
 exact (C _ N).
Qed.
