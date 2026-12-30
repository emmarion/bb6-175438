(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import r_to_t_count s_frame_to_shed.
From L3 Require lin3k_phi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3c2_coll.
Import lin3r_rules lin3r_round lin3t_round.
Definition D7 (V : list rt) (r : side) : side := [1;1;1;1;1;1;1] *> rs V r.
Theorem dsweep_sound V Td Y T' c l R : dsweep V Td = Some (Y, T', c) ->
  CBr l [] V (tc Td *> [0]^^c *> R) -[tm]->* CHr l [] Y (tc T' *> R) /\ sPO Y.
Proof.
  exact (rest_sound [] V Td Y T' c l R).
Qed.
Theorem child_birth l0 n V Td Y T' c R : dsweep V Td = Some (Y, T', c) ->
  base l0 n {{B}}> rs V (tc Td *> [0]^^c *> R) -[tm]->* cfgR l0 n Y (tc T' *> R).
Proof. intro H. exact (proj1 (dsweep_sound V Td Y T' c (base l0 n) R H)). Qed.
Inductive c7 := c7_e0 | c7_e1 | c7_e2 | c7_e3 | c7_1_1 | c7_1_3 | c7_11_2 | c7_11_3
              | c7_011_2 | c7_011_3 | c7_0011_2 | c7_0011_3.
Definition c7T (k : c7) : tailT :=
  match k with c7_e0 | c7_e1 | c7_e2 | c7_e3 => tE | c7_1_1 | c7_1_3 => t1 | c7_11_2 | c7_11_3 => t11
             | c7_011_2 | c7_011_3 => t011 | c7_0011_2 | c7_0011_3 => t0011 end.
Definition c7g (k : c7) : nat :=
  match k with c7_e0 => 0%nat | c7_e1 | c7_1_1 => 1%nat | c7_e2 | c7_11_2 | c7_011_2 | c7_0011_2 => 2%nat | _ => 3%nat end.
Definition c7P (k : c7) : list Sym :=
  match k with
  | c7_e0 => [0;1;1;0;1;1;0]
  | c7_e1 => [0;1;1;0;1;1;1;0]
  | c7_e2 => [1;0;1;1;1;0;1;1;0]
  | c7_e3 => [1;0;1;1;1;0;1;1;1;0]
  | c7_1_1 => [0;1;1;0;0;1;1;1;0]
  | c7_1_3 => [1;0;1;1;1;0;0;1;1;1;0]
  | c7_11_2 => [0;1;1;0;1;1;1;1;1;1;0]
  | c7_11_3 => [0;1;1;0;1;1;1;1;1;1;1;0]
  | c7_011_2 => [0;1;1;0;1;1;1;1;1;1;1;0]
  | c7_011_3 => [0;1;1;0;1;1;1;1;1;1;1;1;0]
  | c7_0011_2 => [1;0;1;1;1;0;1;1;1;1;1;1;0]
  | c7_0011_3 => [1;0;1;1;1;0;1;1;1;1;1;1;1;0]
  end.
Lemma j1_c7 k : forall l r,
  l <* <[0;1;1;0] {{B}}> tc (c7T k) *> [0]^^(c7g k) *> [1;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->*
  base (l <* rev (c7P k)) 2 {{B}}> [0;1;1;1] *> r.
Proof.
  intros l r. destruct k; cbv [tc c7T c7g c7P base rev app lpow Str_app]; es' & l r.
Qed.
Theorem coll7_gen k l V1 Td Y T' c R : dsweep (T1 :: V1) Td = Some (Y, T', c) ->
  l <* <[0;1;1;0] {{B}}> tc (c7T k) *> [0]^^(c7g k) *> D7 (T1 :: V1) (tc Td *> [0]^^c *> R) -[tm]->*
  cfgR (l <* rev (c7P k)) 2 Y (tc T' *> R).
Proof.
  intro H. eapply evstep_trans.
  - exact (j1_c7 k l (rs V1 (tc Td *> [0]^^c *> R))).
  - exact (child_birth (l <* rev (c7P k)) 2 (T1 :: V1) Td Y T' c R H).
Qed.
Definition parentL (l0 : side) (n s : nat) (K : list nat) : side := ls (base l0 (3 + n)) K <* [1]^^s.
Lemma arrive' l0 n W s K R : lin3s_frame.psweep [3] W = Some (2 :: s :: K) ->
  cfgR l0 n (Tp :: T1 :: W) R -[tm]->+ parentL l0 n s K <* <[0;1;1;0] {{B}}> R.
Proof.
  intro H. eapply progress_evstep_trans; [apply st_gadgetr|].
  exact (sweepE_end _ _ _ _ _ (lin3s_frame.psweep_end W _ _ H)).
Qed.
Theorem lin3c2_coll7 k l0 n W s K V1 Td Y T' c R : lin3s_frame.psweep [3] W = Some (2 :: s :: K) ->
  dsweep (T1 :: V1) Td = Some (Y, T', c) ->
  cfgR l0 n (Tp :: T1 :: W) (tc (c7T k) *> [0]^^(c7g k) *> D7 (T1 :: V1) (tc Td *> [0]^^c *> R)) -[tm]->+
  cfgR (parentL l0 n s K <* rev (c7P k)) 2 Y (tc T' *> R).
Proof.
  intros H1 H2. eapply progress_evstep_trans; [apply (arrive' _ _ _ _ _ _ H1)|]. apply coll7_gen. exact H2.
Qed.
End lin3c2_coll.

Module lin3c2_phi.
Import lin3r_round lin3t_round lin3k_phi.
Local Open Scope nat_scope.
Lemma Lp_ge5 P : 1 <= P -> 5 <= Lp P.
Proof. intro HP. destruct P as [|P]; [lia|]. cbn [Lp]. pose proof (Lp_pos P). lia. Qed.
Lemma WP_split P : 1 <= P -> blk (S P) (Lp (S P) - 1) = pA :: blk P (Lp P - 2).
Proof.
  intro HP. pose proof (Lp_ge5 P HP). change (Lp (S P)) with (4 * Lp P + 1).
  rewrite blkS_A by lia. f_equal. f_equal. lia.
Qed.
Definition WP (P : nat) : list ps := blk P (Lp P - 1).
Definition Vpl (P : nat) : list rt := enc (dg (WP P) ++ [0]).
Definition V2pl (P : nat) : list rt := enc (dg (blk P (Lp P - 2)) ++ [0]).
Lemma Vpl_head P : 1 <= P -> Vpl (S P) = T1 :: T0 :: V2pl P.
Proof. intro HP. unfold Vpl, WP. rewrite (WP_split P HP). reflexivity. Qed.
Theorem child7_plain P T : 1 <= P -> T = tE \/ T = t1 ->
  exists c, dsweep (Vpl (S P)) T = Some (enc (phiO P (2 * Lp P - 2)), T, c).
Proof.
  intros HP HT. pose proof (Lp_ge5 P HP) as HL.
  unfold Vpl, WP. rewrite (WP_split P HP). cbn [dg pdig app].
  change (1 :: 0 :: dg (blk P (Lp P - 2)) ++ [0]) with ([1;0] ++ dg (blk P (Lp P - 2)) ++ [0]).
  rewrite (dsweep_dig [1;0] _ T ltac:(discriminate) ltac:(repeat constructor) HT).
  destruct (rnd_blk P (Lp P - 2) ltac:(lia)) as [e He]. rewrite He. unfold predw.
  replace (Lp P - 2 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  eexists. f_equal. f_equal. f_equal. unfold phiO.
  replace (2 * Lp P - 2 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp P - 2 <=? Lp P) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp P - 2 - Lp P - 1) with (Lp P - 2 - 1) by lia. reflexivity.
Qed.
End lin3c2_phi.

Module lin3c9_glue.
Import lin3r_round lin3c2_coll.
Local Open Scope nat_scope.
Lemma ls_app l A B : ls l (A ++ B) = ls (ls l B) A.
Proof. induction A as [|t A IH]; cbn [app ls]; [reflexivity | rewrite IH; reflexivity]. Qed.
Lemma base_ls l n : base l n = ls l [0; n].
Proof. reflexivity. Qed.
Definition c7toks (k : c7) (s : nat) : list nat :=
  match k with
  | c7_e0 => [2;2;s] | c7_e1 => [3;2;s] | c7_e2 => [2;3;S s] | c7_e3 => [3;3;S s]
  | c7_1_1 => [3;0;2;s] | c7_1_3 => [3;0;3;S s]
  | c7_11_2 => [6;2;s] | c7_11_3 => [7;2;s] | c7_011_2 => [7;2;s] | c7_011_3 => [8;2;s]
  | c7_0011_2 => [6;3;S s] | c7_0011_3 => [7;3;S s]
  end.
Lemma c7P_ls k L s : L <* [S1]^^s <* rev (c7P k) = ls L (c7toks k s).
Proof. destruct k; reflexivity. Qed.
End lin3c9_glue.
