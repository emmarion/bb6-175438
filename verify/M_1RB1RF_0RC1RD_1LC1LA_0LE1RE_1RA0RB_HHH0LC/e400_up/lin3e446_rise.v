From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e83_law lin3e224_class lin3e434_base lin3e438_band lin3e308_gate lin3e308_factor lin3e374_dates lin3e390_span.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition level_meter ka irr A Q := amount ka (indexB irr A Q) (waitB irr A Q).
Definition level_weight ka irr A Q := input_weight ka (indexB irr A Q) (waitB irr A Q).
Definition exp_at ka irr A Q := largeExp ka (indexB irr A Q) (waitB irr A Q).
Lemma exp_later ka irr A Q i : (2<=A)%nat -> exp_at ka irr A Q ->
 exp_at ka irr A (Q+i).
Proof.
 intros B H. destruct (advance_indices irr A Q i B) as [U D].
 unfold exp_at,largeExp in *. rewrite U,D. lia.
Qed.
Lemma meter_later ka irr A Q :
 (3<=ka)%nat -> (2<=A)%nat -> exp_at ka irr A Q ->
 level_meter ka irr A (Q+1)=lam2*level_meter ka irr A Q.
Proof.
 intros K B E. destruct (advance_indices irr A Q 1 B) as [U D].
 unfold level_meter. rewrite U,D.
 replace (waitB irr A Q+2*1)%nat with (S (S (waitB irr A Q))) by lia.
 exact (proj2 (proj2 (proj2 (four_amounts _ _ _ K E)))).
Qed.
Local Opaque input_weight.
Theorem weight_later ka irr A Q i :
 (3<=ka)%nat -> (2<=A)%nat -> exp_at ka irr A Q ->
 level_weight ka irr A (Q+i)=lam2^Z.of_nat i*level_weight ka irr A Q.
Proof.
 intros K B E. induction i as [|i IH].
 - rewrite Nat.add_0_r,Nat2Z.inj_0,Z.pow_0_r,Z.mul_1_l. reflexivity.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite <-Z.mul_assoc,<-IH.
   unfold level_weight. rewrite !weight_formula by (try exact K;apply exp_later;assumption).
   change (magnify ka*(17*level_meter ka irr A (Q+S i)*(5*Bq ka-1))=
     lam2*(magnify ka*(17*level_meter ka irr A (Q+i)*(5*Bq ka-1)))).
   replace (Q+S i)%nat with (Q+i+1)%nat by lia. rewrite meter_later by
     (try assumption;apply exp_later;assumption).
   generalize (magnify ka),(level_meter ka irr A (Q+i)),(Bq ka),lam2. intros. ring.
Qed.
