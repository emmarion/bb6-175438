From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e208_gaps lin3e212_bill lin3e197_turn lin3e197_dash lin3e209_supply lin3e216_room lin3e213_train lin3e356_width lin3e214_end lin3e359_end lin3e360_gap lin3e35_cst lin3e359_train lin3e359_cross lin3e359_turn lin3e359_walk lin3e225_return lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma early_width ka i : (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 Z.of_nat (pair_width ka i)<=5000*p4 (S (P0K ka)).
Proof.
 intros H J. pose proof (PZ ka H). pose proof (lZ ka H).
 set (u:=Z.to_nat (startCost ka)).
 assert (A:Z.of_nat u=startCost ka).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (U:p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka))).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 destruct (lin3e212_bill.metered ka i u H J U) as (c & X & n & _ & C & L & _ & N & Run).
 pose proof (arrival_width _ _ _ _ _ _ Run) as W.
 pose proof (before_train ka i u c H J C U).
 rewrite cl_P in W by (discriminate||reflexivity). cbn [hc kT tlen tc length] in W.
 pose proof (lin3e35_cst.cellsW_le X).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as T. rewrite <-p4_eq in T. lia.
Qed.
Lemma returned_bound p J : (10<=p)%nat -> windowV p J -> returnV p J<=p4 (S (next_size p)).
Proof.
 intros H A. destruct (regular_train p J H A) as (_ & B & F).
 exact (proj2 (proj2 (regular_end _ _ H B F))).
Qed.
Lemma initial_budget p u w z :
 (10<=p)%nat -> Z.of_nat u<=60*p4 (S p) ->
 Z.of_nat w<=5000*p4 (S p) -> Z.of_nat z<=3*p4 (S (wide p)) ->
 Z.of_nat (u+w+first_cost p z+fee p)<=p4 (S (next_size p)).
Proof.
 intros H U W Z.
 pose proof (train_limit (S (S p)) (wide p) ltac:(unfold wide;lia) ltac:(unfold wide;lia)) as F.
 pose proof (train_limit (2*p) (wide p) ltac:(unfold wide;lia) ltac:(unfold wide;lia)) as T.
 pose proof (p4_Lp (wide p-1)) as L.
 replace (S (wide p-1)) with (wide p) in L by (unfold wide;lia).
 pose proof (compare_p4 (S p) (wide p) ltac:(unfold wide;lia)).
 pose proof (compare_p4 (7+wide p) (S (next_size p)) ltac:(unfold next_size,end_size,tsize,wide;lia)) as A.
 rewrite p4plus in A. change (p4 7) with 16384 in A. rewrite fourS in Z.
 unfold trainMass in *. unfold first_cost,fee. pose proof (four_pos (wide p)). lia.
Qed.
