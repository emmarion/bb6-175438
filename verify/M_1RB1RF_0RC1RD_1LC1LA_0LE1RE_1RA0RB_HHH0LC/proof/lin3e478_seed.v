From L3 Require Import e134_to_i06_rear e478_to_e478_gen e83_to_e105_model.
From Coq Require Import Arith ZArith NArith Lia List Bool.
Import lin3e83_law lin3e134_fast lin3e478_ratio lin3e478_gen.
Import ListNotations.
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
Definition initial ka y := fst (upF (cqK ka) (start_at ka y) 8 0 1).
Theorem all_schedules ka y a k :
 (1<=a<8)%nat -> bracket (cqK ka) (start_at ka y) a ->
 let x:=start_at ka y in let m:=final_count (cqK ka) x a k in
 (1<=m)%nat /\ bracket (cqK ka) (x+8*Z.of_nat k) m /\ initial ka y=a.
Proof.
 intros A B x. induction k as [|k IH].
 - cbv zeta. replace (x+8*Z.of_nat 0) with x by lia.
   split; [exact (proj1 A)|]. split; [exact B|].
   unfold initial. pose proof (choose _ _ _ B 8 0 ltac:(lia)) as T.
   change (1021^Z.of_nat 0) with 1 in T. rewrite T. reflexivity.
 - destruct IH as (P & J & I). cbv zeta.
   split; [pose proof (count_step (cqK ka) x a k); lia|]. split; [|exact I].
   replace (x+8*Z.of_nat (S k)) with (x+8*Z.of_nat k+8) by lia.
   exact (next_bracket _ _ _ J).
Qed.
