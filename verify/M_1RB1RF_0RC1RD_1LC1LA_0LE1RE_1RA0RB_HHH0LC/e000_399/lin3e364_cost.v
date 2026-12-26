From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res lin3e196_balance lin3e17_any lin3b1_jump lin3r20_round lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_spill lin3e196_born lin3s7_blk lin3e136_d1 lin3e89_arr lin3e9_inv lin3e354_birth lin3e106_kc lin3e108_end lin3e35_cst lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma initial_charge ka c : (3<=ka)%nat -> birth_cost (P0K ka) c -> c=4%nat.
Proof.
 intros H B. pose proof (PZ ka H). pose proof (lZ ka H).
 rewrite (birth_round (P0K ka) c ltac:(lia) B).
 pose proof (cQ_gen (P0K ka) ltac:(lia)) as K.
 rewrite (kap3_P0K ka H),(kap2_P0 ka H) in K. lia.
Qed.
Lemma initial_cost ka i : (3<=ka)%nat ->
 costE (PbK ka) (strength ka i)=strength ka i+3*pZ ka+7.
Proof.
 intro H. unfold costE,PbK,pZ. rewrite (cOv_K ka H).
 unfold lin3r20_round.gB. rewrite lin3r20_round.blkS_0.
 cbn [cellsW ccl]. pose proof (kap1_P0K ka H) as K. unfold kapG in K. rewrite K. lia.
Qed.
Lemma old_word q : (1<=q)%nat ->
 Ew (W0 q)=p4 (S q)-2*Z.of_nat q-10-Z.of_N (kap q) /\ cellsW (W0 q)=kap q.
Proof.
 intro H. destruct (W0_facts q H) as (_ & _ & _ & _ & _ & E).
 pose proof (UKg_W0 q H). pose proof (UKg_gen q H) as G. rewrite LpN_eq in G. lia.
Qed.
