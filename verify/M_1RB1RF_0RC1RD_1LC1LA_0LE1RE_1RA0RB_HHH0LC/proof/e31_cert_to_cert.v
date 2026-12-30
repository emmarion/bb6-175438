(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c2_to_c9_glue d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e19_to_e29_pass e1b_to_e1b_sim8 e28_to_xs8_can e9_to_e16_pi
 r_to_t_count s_frame_to_shed.
From L3 Require lin3e19_cert.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e31_child.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d31_child lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_round
 lin3r20_jumpc lin3e0_fastphi lin3e15_psi lin3e16_child lin3e19_land lin3e19_head lin3e19_step lin3e19_chain lin3e19_can lin3e28_head lin3xs8_can List Arith
 Lia NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Lemma psweepF v : NF v ->
  lin3s_frame.psweep [3] (enc (dg (v ++ [pA; pDp]) ++ [0%nat])) = Some (2 :: 2 :: 3 :: 3 :: 3 :: stk (dg v) ++ [3]).
Proof.
  intro Hn. rewrite dg_app. cbn [dg pdig app]. rewrite <- app_assoc. cbn [app].
  rewrite enc_app, (psweep_01app _ _ _ (dg_le1 v Hn)). reflexivity.
Qed.
Lemma resume2F v : lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE 2) 2 ++ 3 :: 3 :: 3 :: stk (dg v) ++ [3]) [Tp] =
  enc (2 :: dg v ++ [1; 1; 1; 1; 1; 0]%nat).
Proof.
  cbn [keyE lin3c9_glue.c7toks app].
  rewrite <- wfold_stk. f_equal. unfold stk. cbn [map rev]. rewrite map_app, rev_app_distr. reflexivity.
Qed.
Lemma dg_rpu v : forall b, NF v -> b <= 1 -> b :: dg v = dg (rpu b v) ++ [lastb b v].
Proof.
  induction v as [|y v IH]; intros b Hn Hb; [reflexivity|].
  inversion Hn as [|? ? Hy Hv]; subst.
  cbn [rpu dg lastb]. rewrite (pdig_mk b (phi_ y) Hb (phi_le1 y)), (pdig_hl' y Hy).
  cbn [app]. rewrite (IH (plo y) Hv (plo_le1 y Hy)). reflexivity.
Qed.
Definition Rof (x : ps) (v' : list ps) : list ps := rpu (plo x) (v' ++ [pB; pB]) ++ [pB].
Lemma head2F x v' : NF (x :: v') ->
  enc (2 :: dg (x :: v') ++ [1; 1; 1; 1; 1; 0]%nat) = enc ((2 :: [phi_ x]) ++ dg (Rof x v') ++ [0%nat]).
Proof.
  intro Hn. inversion Hn as [|? ? Hx Hv]; subst. f_equal. unfold Rof.
  assert (HV : NF (v' ++ [pB; pB])) by (apply NF_app; split; [exact Hv | repeat constructor]).
  pose proof (dg_rpu (v' ++ [pB; pB]) (plo x) HV (plo_le1 x Hx)) as E.
  replace (v' ++ [pB; pB]) with ((v' ++ [pB]) ++ [pB]) in E at 3 by (rewrite <- app_assoc; reflexivity).
  rewrite lin3e19_cert.lastb_snoc in E. cbn [plo] in E.
  cbn [dg app]. rewrite (pdig_hl' x Hx). cbn [app]. do 2 f_equal.
  rewrite (dg_app (rpu _ _) [pB]). cbn [dg pdig app]. rewrite <- app_assoc. cbn [app].
  assert (E2 : dg v' ++ [1; 1; 1; 1; 1; 0]%nat = dg (v' ++ [pB; pB]) ++ [1; 0]%nat).
  { rewrite dg_app. cbn [dg pdig app]. rewrite <- app_assoc. reflexivity. }
  rewrite E2.
  change (plo x :: dg (v' ++ [pB; pB]) ++ [1; 0]%nat) with ((plo x :: dg (v' ++ [pB; pB])) ++ [1; 0]%nat).
  rewrite E, <- app_assoc. reflexivity.
Qed.
Local Open Scope N_scope.
Lemma GSt_blk P h r : (h = 0 \/ h = 1) -> 1 <= r -> r < LpN P -> GSt P h (blkN P r) (r + offO P h).
Proof.
  intros Hh H1 Hr. unfold GSt. rewrite (idx_blkN P r Hr).
  split; [exact Hh|]. split; [apply blk_okG; exact Hr|]. split; [apply blkN_length|]. split; [exact H1 | reflexivity].
Qed.
Theorem stepb_exK P s h wb G H h' X s' k2 W1 u s2 : OSt P h wb s -> GSt P h' X s' -> 3 <= G ->
  (Ev X + Z.of_N (hvO P h') + Z.of_N G = Z.of_N (Tv wb) - 4 * Z.of_N (nfrz wb) + Z.of_N (hvO P h) + 2)%Z ->
  rndK k2 (X ++ [pDp]) = Some (W1, u) -> OSt (S P) h' W1 s2 -> N.of_nat u <= H ->
  stepb P s G H (s - s', 2%nat, k2, S P, s2) = Some (H - N.of_nat u).
Proof.
  intros HS HG HG3 E HR HS2 Hu.
  refine (stepb_at P s h wb G H h' X s' 2%nat k2 _ _ _ HS HG ltac:(lia) E _ HS2 Hu).
  assert (HH : Forall (fun x => (x <= 1)%nat) [N.to_nat h']).
  { constructor; [destruct HG as [[->| ->] _]; cbn; lia|constructor]. }
  rewrite snoc_word. exact (rndK_iterC [N.to_nat h'] HH k2 _ _ _ HR).
Qed.
End lin3e31_child.

Module lin3e31_cert.
Import lin3t_round lin3k_phi lin3b1_jump lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e0_fastphi lin3e15_psi lin3e19_land lin3e19_can
 lin3e19_cert lin3e28_head lin3e31_child.
Local Open Scope N_scope.
(* Both callers enter at the same potential. Only the child execution
   and the bound on its output are needed to resume the parent. *)
Definition child_at (P : nat) (Yg : N) : Prop :=
  forall rho gbc, debB P = true -> rho <= LpN (S P) - 1 -> 3 <= gbc ->
  (Z.of_N Yg = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8) + 2)%Z ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, debc P) /\
    sf <= 2 * LpN (2 * P + 3).
End lin3e31_cert.
