From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3d31_child lin3e13_turn lin3e35_kap lin3e36_res lin3e196_entry lin3e196_balance lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_spill lin3e196_short lin3c2_coll lin3c2_phi lin3c9_glue lin3c3_marker lin3t_lang lin3e190_merge lin3e196_born lin3e197_turn lin3e205_turn lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma contact_any ka i :
 3<=ka -> S i<=i0K ka ->
 exists X n h, stopped (PbK ka) (atV ka i) (atB ka i) X n h /\
 forall u l r, facing ka i u l r -[tm]->* packet KE [] X l n h (suffix ka i u r).
Proof.
  intros H I. destruct (fresh_E ka (S i) H I) as [L E].
  destruct (gap_range ka i H I) as [A C].
  assert (D : data KE [] (PbK ka) (atV ka i) (atB ka i) (fresh ka (S i))
          (3+token ka (S i)) (Z.to_nat (bridgeGap ka i))).
  { split; [intro J; rewrite J in L; cbn in L; unfold PbK in L; lia|].
    split; [reflexivity|]. split; [exact L|]. split; [unfold room; lia|].
    split; [unfold atV; lia|reflexivity]. }
  destruct (stop_at _ _ _ _ _ _ D ltac:(unfold atV; lia)) as (X & n & h & Sx & R).
  exists X,n,h. split; [exact Sx|].
  intros. exact (R l (suffix ka i u r)).
Qed.
Definition g3 ka i u c := Z.to_nat (slack ka i u)-c.
Definition below l n h b K := ls l (c7toks (keyE h) b ++ K ++ [0;3+n]).
Theorem collision ka i u :
 3<=ka -> S i<=i0K ka -> (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists X n h b K c, opening_data ka i X n h b K c /\
  (9*p4 (S (P0K ka))<=Z.of_nat (g3 ka i u c))%Z /\
  forall l r, input ka i u l r -[tm]->+
   launch (P0K ka) (below l n h b K) (g3 ka i u c) (mk6 *> r).
Proof.
 intros H I U.
 destruct (contact_any _ _ H I) as (X & n & h & A & F).
 destruct (spawn ka i X n h H I A) as (b & K & c & C & B & M & T & _).
 exists X,n,h,b,K,c. split;[exact (conj A (conj C (conj B (conj M T))))|].
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) U)) as L.
 pose proof (p4_Lp (P0K ka)). pose proof (Lp_pos (P0K ka)).
 split;[unfold g3;lia|].
 intros l r. eapply progress_trans;[exact (proj1 (turn ka i u l r H ltac:(lia) U))|].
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
