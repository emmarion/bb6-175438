From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e35_cst lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e196_born lin3e205_four lin3e205_arrival lin3e89_arr lin3e89_pop lin3e212_bill lin3e197_turn lin3e213_train lin3e356_width lin3e115_entry lin3e89_climb lin3e92_inv lin3e360_pair lin3e360_head lin3e360_gap lin3e360_lower lin3e354_birth lin3e38_lvk lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma birth_upper ka i c a :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 creditA ka i a c<= (32*KzK ka a+400)*p4 (P0K ka).
Proof.
 intros H J B. pose proof (PZ ka H). pose proof (lZ ka H).
 set (u:=Z.to_nat (startCost ka)).
 assert (A:Z.of_nat u=startCost ka).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (U:p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka))).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 destruct (lin3e212_bill.metered ka i u H J U) as (b & X & n & F & _ & L & E & N & Run).
 replace c with b by (rewrite (birth_round (P0K ka) _ ltac:(lia) B),(birth_round (P0K ka) _ ltac:(lia) F);reflexivity).
 pose proof (arrival_width _ _ _ _ _ _ Run) as W.
 destruct (start4 ka i H J) as (_ & _ & (V & _) & _).
 pose proof (lin3e38_lvk.p4_lin (P0K ka) ltac:(lia)) as R. rewrite <-p4_eq in R.
 rewrite cl_P in W by (discriminate || reflexivity). cbn [hc kT tlen tc length] in W.
 pose proof (lin3e35_cst.cellsW_le X).
 pose proof (value_identity ka i) as D. cbv zeta in D.
 pose proof (Z.mul_nonneg_nonneg (p4 (P0K ka)) (atV ka i) ltac:(lia) ltac:(lia)) as T.
 assert (Y:fZ ka=16*p4 (P0K ka)).
 { rewrite fZ_pow by exact H. replace (P0K ka+2)%nat with (S (S (P0K ka))) by lia.
   rewrite <-p4_eq,!fourS. ring. }
 assert (M:15*(arriveV ka i+p4 (S (baseE ka)))-bA15 ka a<=480*KzK ka a*p4 (P0K ka)).
 { unfold bA15. rewrite Y,D. clear - T. unfold pZ.
   replace (22*(16*p4 (P0K ka)*(16*p4 (P0K ka)))-480*p4 (P0K ka)*atV ka i-112-
     (22*(16*p4 (P0K ka)*(16*p4 (P0K ka)))-30*(16*p4 (P0K ka)*KzK ka a)+90*Z.of_nat (P0K ka)+98))
    with (480*KzK ka a*p4 (P0K ka)-480*(p4 (P0K ka)*atV ka i)-90*Z.of_nat (P0K ka)-210) by ring.
   lia. }
 unfold creditA,sentE,offsetE,roomK,pZ,gZ. fold u. rewrite fourS in N.
 replace ((32*KzK ka a+400)*p4 (P0K ka)) with
 (32*(KzK ka a*p4 (P0K ka))+400*p4 (P0K ka)) by ring.
 replace (480*KzK ka a*p4 (P0K ka)) with (480*(KzK ka a*p4 (P0K ka))) in M by ring.
 clear D T. lia.
Qed.
Definition exceeds ka a :=
 let q:=PK ka in
 (32*KzK ka a+400)*p4 (P0K ka)+10*Z.of_nat q+100<=remT ka (i8K ka a) 3.
Lemma exceeds_six : exceeds 6 1.
Proof.
 unfold exceeds,remT. rewrite (KR_val 6 ltac:(lia)). apply Z.leb_le. vm_compute. reflexivity.
Qed.
