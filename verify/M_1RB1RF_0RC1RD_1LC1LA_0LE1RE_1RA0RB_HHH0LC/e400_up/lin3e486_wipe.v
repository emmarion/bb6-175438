From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3w_wipe lin3w_episodes lin3d31_child lin3e13_turn lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_entry lin3e196_balance lin3e17_any lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_spill lin3e196_born lin3c3_marker lin3t_lang lin3e51_wake lin3e197_turn lin3e204_marker lin3e205_fall lin3e205_four lin3e205_arrival lin3c2_coll lin3c2_phi lin3e205_turn lin3e205_collision lin3e205_pair lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wipe_to ka i u l r dst :=
 forall Ktop W0 r0, Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0=true ->
 rs (tl0 (lin3w_episodes.fw Ktop W0)) r0=[S0]^^(u-2) *> mk6 *> r ->
 lin3w_wipe.CHr (resN l [lin3e78_old.chk ka i;lin3e78_old.chk ka (S i)]) Ktop W0 r0 -[tm]->+ dst.
Theorem turn_wipe ka i u l r :
 3<=ka -> i<=i0K ka -> (lin3e93_sweep.p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 wipe_to ka i u l r (facing ka i u l r).
Proof.
 intros H I D.
 pose proof (p4_Lp (P0K ka)) as P. pose proof (far_room ka i H I) as F.
 unfold PbK in D. rewrite !base_scale in D.
 assert (U:6<=u) by lia.
 destruct (fresh_E ka i H I) as [L E].
 destruct (fresh_bounds ka i H I) as [A B].
 destruct (spill (PbK ka) (fresh ka i) (u-6) (base l (token ka (S i))) (chK (snd (lin3e78_old.chk ka (S i))))
   (3+token ka i) (mk6 *> r) L ltac:(unfold PbK;lia) ltac:(lia) ltac:(lia))
   as (v & g & V & G & R).
 rewrite E in V,G.
 assert (J:1<=v) by (unfold sent in V;lia).
 intros Ktop W0 r0 HK HW HR.
 eapply evstep_progress_trans;[apply (chunk_walk (resL l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))))
   (token ka i) (snd (lin3e78_old.chk ka i)) Ktop W0 r0 HK HW)|].
 rewrite HR. replace (u-2) with (4+(u-6)) by lia. rewrite zeros_split.
 eapply progress_trans; [apply thaw;apply birth|].
 eapply progress_trans;[exact R|].
 eapply evstep_progress_trans; [apply (chunk_walk l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))) [] (repeat Tp (S (3+v))) _
      (Forall_nil _) eq_refl)|].
 change (lin3w_episodes.fw [] ?w) with w. rewrite rs_tl0_rep.
 replace (3+v) with (4+Z.to_nat (bridgeGap ka i)) by (unfold bridgeGap;lia).
 rewrite zeros_split. unfold facing,suffix.
 replace (Z.to_nat (slack ka i u)) with g by (unfold slack;lia).
 apply thaw. apply birth.
Qed.
Theorem collision_wipe ka i u :
 3<=ka -> S i<=i0K ka -> (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists X n h b K c, opening_data ka i X n h b K c /\
  (9*p4 (S (P0K ka))<=Z.of_nat (g3 ka i u c))%Z /\
  forall l r, wipe_to ka i u l r
   (launch (P0K ka) (below l n h b K) (g3 ka i u c) (mk6 *> r)).
Proof.
 intros H I U.
 destruct (contact_any _ _ H I) as (X & n & h & A & F).
 destruct (spawn ka i X n h H I A) as (b & K & c & C & B & M & T & _).
 exists X,n,h,b,K,c. split;[exact (conj A (conj C (conj B (conj M T))))|].
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) U)) as L.
 pose proof (p4_Lp (P0K ka)). pose proof (Lp_pos (P0K ka)).
 split;[unfold g3;lia|].
 intros l r Xs W0 r0 HK HW HR. eapply progress_trans;[exact (turn_wipe ka i u l r H ltac:(lia) U Xs W0 r0 HK HW HR)|].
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
Theorem pair_wipe ka i u : 3<=ka -> S i<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists c X n, birth_cost (P0K ka) c /\ c<=4 /\
 length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
 forall l r, wipe_to ka i u l r (arrival4 ka i u c X n l r).
Proof.
 intros H J U.
 destruct (collision_wipe ka i u H J U) as (Y & j & a & b & K & c & O & G & C).
 pose proof O as (_ & Cost & Small & _).
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=P0K ka) by lia.
 destruct (fall _ _ P G) as (_ & _ & R).
 destruct (wake4 _ _ _ _ _ _ _ _ H J O) as (W & g & k & M & _ & _ & A).
 destruct (arrive _ _ _ _ H J M) as (X & t & L & V & T).
 exists c,X,(3*t+(3*k+(3+j))). split;[exact Cost|]. split;[exact Small|].
 split; [exact L|]. split;[exact V|].
 intros l r Xs W0 r0 HK HW HR. eapply progress_evstep_trans;[exact (C _ r Xs W0 r0 HK HW HR)|]. eapply evstep_trans;[apply R|].
 eapply evstep_trans;[apply A|].
 specialize (T l (3*k+(3+j)) ([S0]^^(gap4 ka i u c) *> mk6 *> r)).
 unfold restE. replace (dts (P0K ka)) with (6*Lp (P0K ka-1)::dts (P0K ka-1)) in T.
 - exact T.
 - destruct (P0K ka);[lia|]. cbn [Nat.sub]. rewrite Nat.sub_0_r. reflexivity.
Qed.
