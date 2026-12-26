From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e35_cst lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e196_born lin3e38_lvk lin3e205_four lin3e205_arrival lin3e36_resK lin3e89_arr lin3e89_pop lin3e212_bill lin3e197_turn lin3e216_room lin3e213_train lin3e356_width lin3e214_end lin3e360_gap lin3e360_pair lin3e360_lower lin3e360_head lin3e354_birth lin3e361_price lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma lead_cap ka i : (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 15*(arriveV ka i+p4 (S (baseE ka)))<=88*p4 (baseE ka).
Proof.
 intros H J. pose proof (value_identity ka i) as V. cbv zeta in V.
 destruct (start4 ka i H J) as (_ & _ & (A & _) & _).
 assert (K:p4 (baseE ka)=64*p4 (P0K ka)*p4 (P0K ka)).
 { replace (baseE ka) with (3+(P0K ka+P0K ka))%nat by (unfold baseE;lia).
   rewrite !p4plus. change (p4 3) with 64. ring. }
 pose proof (four_pos (P0K ka)).
 pose proof (Z.mul_nonneg_nonneg (p4 (P0K ka)) (atV ka i) ltac:(lia) ltac:(lia)).
 rewrite V,K. ring_simplify. lia.
Qed.
Lemma token_cap ka i c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 sentE ka i c<=6*p4 (baseE ka).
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
 pose proof (lead_cap ka i H J).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (compare_p4 (S (S (S (S (S (S (P0K ka))))))) (baseE ka) ltac:(unfold baseE;lia)) as K.
 rewrite !base_scale in K.
 rewrite cl_P in W by (discriminate || reflexivity). cbn [hc kT tlen tc length] in W.
 pose proof (lin3e35_cst.cellsW_le X).
 unfold sentE,offsetE. fold u. unfold baseE in *. lia.
Qed.
Theorem credit_bound ka nn i a c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 fitsK ka nn -> (a+4<=nn)%nat ->
 4*creditA ka i a c<=p4 (S (PK ka)).
Proof.
 intros H J B F A. pose proof (head_price _ _ _ H F A).
 pose proof (token_cap ka i c H J B).
 replace (S (PK ka)) with (baseE ka) by (unfold PK,baseE;lia).
 unfold creditA,baseE,roomK,gZ,pZ in *. lia.
Qed.
