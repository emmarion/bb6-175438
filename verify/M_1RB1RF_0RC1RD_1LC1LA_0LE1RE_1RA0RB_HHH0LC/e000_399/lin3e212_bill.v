From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3d31_child lin3e13_turn lin3e35_kap lin3e36_res lin3e196_entry lin3e196_balance lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word lin3e136_gap lin3m2_ahalf.
Import ListNotations.
From L3 Require Import lin3e196_spill lin3e196_short lin3e196_born lin3e107_cons lin3c3_marker lin3t_lang lin3e51_wake lin3e197_turn lin3e197_bounds lin3e93_sweep lin3e205_turn lin3e205_collision lin3e204_marker lin3e205_fall lin3e205_four lin3e205_arrival lin3e205_pair.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma bill ka i u c X n :
 3<=ka -> S i<=i0K ka ->
 (Z.of_nat u<=60*lin3e93_sweep.p4 (S (P0K ka)))%Z ->
 (forall l r, facing ka i u l r -[tm]->* arrival4 ka i u c X n l r) ->
 (Z.of_nat n <= 65*lin3e93_sweep.p4 (S (P0K ka)))%Z.
Proof.
 intros H J U R.
 set (Y:=fresh ka (S i)).
 set (q:=PbK ka).
 assert (D:forall l r, cfgR l (3+token ka (S i)) (chX Y)
    (([S0]^^(Z.to_nat (bridgeGap ka i)) ++ WOv q ++
      [S0]^^(Z.to_nat (slack ka i u)) ++ mk6) *> r) -[tm]->*
    cfgR l n (regP [0] X) ((tc t1 ++ [S0]^^(gap4 ka i u c) ++ mk6) *> r)).
 { intros l r. rewrite !Str_app_assoc. exact (R l r). }
 apply conserve_R in D. rewrite !length_app,!len_p1 in D.
 unfold WOv,chX in D.
 change (2::dg Y++[0]) with ([2]++dg Y++[0]) in D.
 rewrite length_app,flat_len,!enc_app,!rl_app,!rl_dg,blk_len in D.
 change (rl (lin3k_phi.enc [2])) with 5 in D.
 change (rl (lin3k_phi.enc [0])) with 3 in D.
 change (length [S1;S1;S1;S1;S1;S1;S1]) with 7 in D.
 destruct (fresh_E ka (S i) H J) as [L E]. fold Y q in L.
 pose proof (lin3e35_cst.cellsW_le Y).
 pose proof (lin3e35_cst.cellsW_le (blk q (Lp q-1))) as B. rewrite blk_len in B.
 pose proof (token_bound ka (S i) H J).
 pose proof (first_room ka (S i) H J). pose proof (first_room ka i H ltac:(lia)).
 pose proof (gap_range ka i H J). unfold slack,costE,q,PbK in *. lia.
Qed.
From L3 Require Import lin3c2_coll lin3c2_phi lin3e93_sweep.
Local Open Scope nat_scope.
Lemma collision_from ka i u :
 3<=ka -> S i<=i0K ka -> (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists X n h b K c, opening_data ka i X n h b K c /\
  (9*p4 (S (P0K ka))<=Z.of_nat (g3 ka i u c))%Z /\
  forall l r, facing ka i u l r -[tm]->*
   launch (P0K ka) (below l n h b K) (g3 ka i u c) (mk6 *> r).
Proof.
 intros H I U.
 destruct (contact_any _ _ H I) as (X & n & h & A & F).
 destruct (spawn ka i X n h H I A) as (b & K & c & C & B & M & T & _).
 exists X,n,h,b,K,c. split;[exact (conj A (conj C (conj B (conj M T))))|].
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) U)) as L.
 pose proof (p4_Lp (P0K ka)). pose proof (Lp_pos (P0K ka)).
 split;[unfold g3;lia|].
 intros l r. apply progress_evstep.
 eapply evstep_progress_trans;[apply F|].
 assert (P:1<=P0K ka) by (unfold P0K;lia).
 unfold birth_cost in C. rewrite (Vpl_head _ P) in C.
 pose proof (lin3c2_coll7 (keyE h) l n _ _ _ _ _ _ _ _
    ([S0]^^(g3 ka i u c) *> mk6 *> r) M C) as Y.
 destruct A as (_ & _ & _ & _ & _ & Z).
 rewrite frozen_ls',keyE_T,keyE_g in Y by lia.
 unfold suffix. rewrite WOv_D7. unfold PbK. rewrite (Vpl_head _ P).
 replace (Z.to_nat (slack ka i u)) with (c+g3 ka i u c) by (unfold g3;lia).
 rewrite zeros_split. exact Y.
Qed.
Theorem metered ka i u : 3<=ka -> S i<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 exists c X n, birth_cost (P0K ka) c /\ c<=4 /\
 length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
 (Z.of_nat n<=65*p4 (S (P0K ka)))%Z /\
 forall l r, input ka i u l r -[tm]->+ arrival4 ka i u c X n l r.
Proof.
 intros H J [U B].
 destruct (collision_from ka i u H J U) as (Y & j & a & b & K & c & O & G & C).
 pose proof O as (_ & Cost & Small & _).
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=P0K ka) by lia.
 destruct (fall _ _ P G) as (_ & _ & R).
 destruct (wake4 _ _ _ _ _ _ _ _ H J O) as (W & g & k & M & _ & _ & A).
 destruct (arrive _ _ _ _ H J M) as (X & t & L & V & T).
 exists c,X,(3*t+(3*k+(3+j))). split;[exact Cost|]. split;[exact Small|].
 split; [exact L|]. split;[exact V|].
 assert (D:forall l r, facing ka i u l r -[tm]->* arrival4 ka i u c X (3*t+(3*k+(3+j))) l r).
 { intros l r. eapply evstep_trans;[apply C|]. eapply evstep_trans;[apply R|].
 eapply evstep_trans;[apply A|].
 specialize (T l (3*k+(3+j)) ([S0]^^(gap4 ka i u c) *> mk6 *> r)).
 unfold restE. replace (dts (P0K ka)) with (6*Lp (P0K ka-1)::dts (P0K ka-1)) in T.
 - exact T.
 - destruct (P0K ka);[lia|]. cbn [Nat.sub]. rewrite Nat.sub_0_r. reflexivity. }
 split;[exact (bill _ _ _ _ _ _ H J B D)|].
 intros l r. eapply progress_evstep_trans;[exact (proj1 (turn ka i u l r H ltac:(lia) U))|apply D].
Qed.
