From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3e35_kap lin3e36_res lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e38_lvk lin3e208_value lin3e212_bill lin3e197_turn lin3e216_room lin3e213_train lin3e356_width lin3e360_gap lin3e360_pair lin3e354_birth lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma early_bounds ka i c :
 3<=ka -> S i<=i0K ka -> birth_cost (P0K ka) c ->
 let e:=baseE ka in
 (p4 (S e)<=sentE ka i c<=9*p4 e)%Z.
Proof.
 intros H J B e.
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=P0K ka) by lia.
 set (u:=Z.to_nat (startCost ka)).
 assert (A:(Z.of_nat u=startCost ka)%Z).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (U:(p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 destruct (lin3e212_bill.metered ka i u H J U) as (b & X & n & F & _ & L & E & N & Run).
 replace c with b by (rewrite (birth_round (P0K ka) _ ltac:(lia) B),(birth_round (P0K ka) _ ltac:(lia) F);reflexivity).
 pose proof (arrival_width _ _ _ _ _ _ Run) as W.
 pose proof (Ew_ub X) as T. rewrite L,E,<-p4_eq in T.
 pose proof (high_value ka i H J).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (compare_p4 (S (S (S (S (S (P0K ka)))))) e ltac:(unfold e,baseE;lia)) as K.
 rewrite !base_scale in K.
 rewrite cl_P in W by (discriminate || reflexivity). cbn [hc kT tlen tc length] in W.
 pose proof (lin3e35_cst.cellsW_le X).
 unfold sentE,offsetE. fold u e. unfold e,baseE in *. rewrite fourS in T |- *. lia.
Qed.
