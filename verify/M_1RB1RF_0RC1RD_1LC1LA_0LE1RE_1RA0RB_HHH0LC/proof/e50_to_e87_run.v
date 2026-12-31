(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk e22_to_e57_ev r2_to_r6_sym r_to_t_count.
From L3 Require lin3e35_kap.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e52_even.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d24_leftend lin3d38_level0 lin3e23_body.
Definition fzVw (P : nat) : list rt := enc (fst (regD None [] (blk P (Lp P - 1)))).
Definition fzV (P : nat) (r : side) : side := [1;1;1;1;1;1;1] *> rs (fzVw P) (tc (vtail (blk P (Lp P - 1))) *> r).
Lemma walk_outX (A B : list nat) W X : Forall (le 2) (A ++ B) -> lin3w_wipe.startsPO' W = true ->
  lin3t_round.CHr (ls 0inf (B ++ KA)) A W X -[tm]->+ Barr0 (retS (A ++ B) (rs (tl0 W) X)).
Proof.
  intros H1 H2. unfold lin3t_round.CHr. rewrite <- lin3w_wipe.ls_append, app_assoc.
  exact (lin3d38_level0.leftend_ret_frame (A ++ B) W X H1 H2).
Qed.
Local Open Scope N_scope.
End lin3e52_even.

Module lin3e53_q3.
Import lin3b1_jump lin3e25_body lin3e52_even.
Local Open Scope N_scope.
Lemma Fin_fzV P : Fin (fzV P 0inf).
Proof.
  unfold fzV. apply (Fin_app [S1;S1;S1;S1;S1;S1;S1]). rewrite rs_flat. apply Fin_app. apply Fin_app. exact (Fin_den []).
Qed.
End lin3e53_q3.

Module lin3e106_kc.
Import lin3e35_kap.
Local Open Scope Z_scope.
Section KapQ.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let k := (ka - 1)%nat.
Let P0 := P0K ka.
Let q := (2 * P0 + 5)%nat.
Local Open Scope N_scope.
Theorem kap2_P0 : kapG 2 P0 = N.of_nat P0.
  rewrite (proj1 (near_B k 2 P0 2 ltac:(unfold k;lia) ltac:(lia) ltac:(lia)
    ltac:(unfold P0,P0K,lK,k; lia))). lia.
Qed.
Theorem kap1_Sq : kapG 1 (S q) = N.of_nat q + 1.
  rewrite (near_P k 1 (S q) 1) by (unfold q,P0,P0K,lK,k;lia). lia.
Qed.
End KapQ.
End lin3e106_kc.

Module lin3h84_ice.
Import lin3r_rules lin3r_round lin3c3_marker.
Local Open Scope nat_scope.
Lemma ice_walk X B w T :
 2<=X -> Forall (le 2) B ->
 ls (ls 0inf (B++lin3d24_leftend.KA)) [2;X] {{C}}> [S1;S0] *> [S0] *> [S0]^^w *> T -[tm]->+
 lin3d38_level0.Barr0 (lin3e23_body.retS B ([S0]^^(X-2) *> mk6 *> [S0]^^w *> T)).
Proof.
 intros HX HB.
 pose proof (lin3e52_even.walk_outX [2;X] B (repeat Tp (S w)) T
   ltac:(constructor;[lia|constructor;[lia|exact HB]]) eq_refl) as Wk.
 unfold lin3t_round.CHr in Wk. rewrite lin3w_episodes.rs_rep_nil in Wk.
 rewrite lin3s3_ret.returned_app in Wk. cbn [lin3e23_body.retS repeat tl0] in Wk.
 rewrite lin3w_episodes.rs_rep_nil in Wk. exact Wk.
Qed.
End lin3h84_ice.
