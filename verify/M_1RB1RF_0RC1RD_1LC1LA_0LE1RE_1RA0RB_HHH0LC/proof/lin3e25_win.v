From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure d28_to_d44_partial d40_to_r20_jumpc.
From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_round lin3k_phi lin3b1_jump lin3b2_sim lin3d38_level0.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3d24_leftend lin3d38_level0 lin3s2_level0 lin3s3_ret.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Lemma barr0_den V : Barr0 (den V 0inf) = denote (C, LL0, S1, preB ++ V).
Proof. rewrite Barr0_eq, denote_eq, !den_app, den_preB, den_app. reflexivity. Qed.
Lemma ge2_ok Tk : forallb (N.leb 2) Tk = true -> Forall (le 2) (map N.to_nat Tk).
Proof.
  induction Tk as [|t Tk IH]; cbn [forallb map]; intro H; [constructor|].
  apply andb_prop in H as [H1 H2]. apply N.leb_le in H1. constructor; [lia|exact (IH H2)].
Qed.
Lemma member_cfg LL RR Tk Dg P R' : left_split LL = Some (2%N, stackN Tk ++ KAR) ->
  lin3s2_train.memOK P Dg = true -> strip (rle_cells (S0 :: flat (enc Dg) ++ tc t1)) RR = Some R' ->
  denote (C, LL, S1, RR) =
  cfgR (ls 0inf (map N.to_nat Tk ++ KA)) 2 (enc (phiO P (lin3d44_partial.fresh P))) (tc t1 *> den R' 0inf).
Proof.
  intros H1 H2 H3. rewrite (lm_in LL RR 2 _ (enc Dg) t1 R' H1 H3).
  destruct (lin3s2_train.memOK_eq _ _ H2) as [_ ->].
  rewrite stackN_den, KAR_den, ls_app3. reflexivity.
Qed.
