From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e35_cst lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e196_born lin3e17_val lin3e38_lvk lin3e205_four lin3e205_arrival lin3e212_bill lin3e197_turn lin3e91_irr lin3e216_room lin3e213_train lin3e356_width lin3e360_gap lin3e360_pair lin3e354_birth lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma entry_upper ka i : (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 arriveV ka i <= 2*p4 (baseE ka).
Proof.
 intros H J.
 destruct (start4 ka i H J) as (_ & _ & (V & _) & _).
 set (p:=P0K ka) in *.
 assert (A:p4 (baseE ka)=64*p4 p*p4 p).
 { replace (baseE ka) with (3+(p+p))%nat by (unfold baseE,p;lia).
   rewrite !p4plus. change (p4 3) with 64. ring. }
 rewrite A. unfold arriveV,delta. fold p. rewrite absI_aff,dtsN_length.
 pose proof (absI_dts p) as D.
 replace (16^Z.of_nat p) with (4^Z.of_nat p * 4^Z.of_nat p) in D
  by (rewrite <-Z.pow_mul_l;reflexivity).
 rewrite <-!p4_eq in D |- *. rewrite fourS.
 pose proof (four_pos p). pose proof (Z.mul_nonneg_nonneg (p4 p) (atV ka i) ltac:(lia) ltac:(lia)).
 ring_simplify in D. ring_simplify. nia.
Qed.
Lemma small_token ka i c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 4*sentE ka i c<=25*p4 (baseE ka).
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
 pose proof (entry_upper ka i H J).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (compare_p4 (S (S (S (S (S (S (P0K ka))))))) (baseE ka) ltac:(unfold baseE;lia)) as K.
 rewrite !base_scale in K.
 rewrite cl_P in W by (discriminate || reflexivity). cbn [hc kT tlen tc length] in W.
 pose proof (lin3e35_cst.cellsW_le X).
 unfold sentE,offsetE. fold u. rewrite fourS. unfold baseE in *. lia.
Qed.
