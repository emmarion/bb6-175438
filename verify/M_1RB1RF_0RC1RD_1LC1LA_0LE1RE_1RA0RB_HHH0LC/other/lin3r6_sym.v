From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d38_level0 lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3s3_ret lin3s3_walk lin3r2_halt.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Record env := mkEnv { ex : nat -> N; eG : nat -> list N; eT : nat -> list N }.
Definition trainToks (G : list N) : list N := flat_map (fun g => [2%N; g]) G.
Definition img1 (t : nat) (r : side) : side := [0]^^(t - 2) *> [1;1;1] *> r.
Fixpoint imgS (K : list nat) (r : side) : side :=
  match K with [] => r | t :: K' => imgS K' (img1 t r) end.
Fixpoint imgR (H : list N) (d : N) (r : side) : side :=
  match H with [] => r | h :: H' => [0]^^(N.to_nat (h - 2 - d)) *> [1]^^6 *> imgR H' 0 r end.
Record bnds := mkB { bx : list (nat * N); bg : list (nat * N); bt : list nat }.
Definition wfE (Bd : bnds) (e : env) : Prop :=
  Forall (fun p => (snd p <= ex e (fst p))%N) (bx Bd) /\
  Forall (fun p => eG e (fst p) <> [] /\ Forall (fun g => (snd p <= g)%N) (eG e (fst p))) (bg Bd) /\
  Forall (fun v => Forall (fun t => (2 <= t)%N) (eT e v)) (bt Bd).
Fixpoint lookupB (LI : list (nat * N)) (v : nat) : option N :=
  match LI with [] => None | (w, b) :: LI' => if Nat.eqb w v then Some b else lookupB LI' v end.
Lemma lookupB_In LI v b : lookupB LI v = Some b -> In (v, b) LI.
Proof.
  induction LI as [|[w c] LI IH]; cbn [lookupB]; [discriminate|].
  destruct (Nat.eqb_spec w v) as [->|]; intro H; [injection H as ->; left; reflexivity|right; auto].
Qed.
Lemma wf_x Bd e v b : wfE Bd e -> lookupB (bx Bd) v = Some b -> (b <= ex e v)%N.
Proof.
  intros [H _] Hl. apply lookupB_In in Hl. rewrite Forall_forall in H. exact (H _ Hl).
Qed.
Lemma wf_g Bd e v b : wfE Bd e -> lookupB (bg Bd) v = Some b -> eG e v <> [] /\ Forall (fun g => (b <= g)%N) (eG e v).
Proof.
  intros [_ [H _]] Hl. apply lookupB_In in Hl. rewrite Forall_forall in H. exact (H _ Hl).
Qed.
Lemma wf_t Bd e v : wfE Bd e -> existsb (Nat.eqb v) (bt Bd) = true -> Forall (fun t => (2 <= t)%N) (eT e v).
Proof.
  intros [_ [_ H]] Hl. apply existsb_exists in Hl. destruct Hl as [w [Hw Ew]].
  apply Nat.eqb_eq in Ew. subst w. rewrite Forall_forall in H. exact (H _ Hw).
Qed.
Lemma lpow2 (b : Sym) n (r : side) : 2 <= n -> [b]^^n *> r = [b; b] *> [b]^^(n - 2) *> r.
Proof. intro H. replace n with (S (S (n - 2))) at 1 by lia. reflexivity. Qed.
Lemma imgR_peek H d r lb : H <> [] -> Forall (fun g => (lb <= g)%N) H -> (d + 7 <= lb)%N ->
  imgR H d r = [S0; S0] *> imgR H (d + 2) r.
Proof.
  intros HH HF Hd. destruct H as [|h H']; [congruence|]. inversion HF; subst. cbn [imgR].
  rewrite (lpow2 S0 (N.to_nat (h - 2 - d))) by lia.
  replace (N.to_nat (h - 2 - d) - 2) with (N.to_nat (h - 2 - (d + 2))) by lia. reflexivity.
Qed.
Lemma imgS_app Ai Bd r : imgS (Ai ++ Bd) r = imgS Bd (imgS Ai r).
Proof. revert r. induction Ai as [|t Ai IH]; intro r; [reflexivity|]. cbn [app imgS]. apply IH. Qed.
Lemma rs_tl0_fw K : forall W r, Forall (le 2) K -> lin3w_wipe.startsPO' W = true ->
  rs (tl0 (lin3w_episodes.fw K W)) r = imgS K (rs (tl0 W) r).
Proof.
  induction K as [|t K IH]; intros W r HF HW; [reflexivity|].
  inversion HF as [|x y Ht HF']; subst.
  change (lin3w_episodes.fw (t :: K) W) with (lin3w_episodes.fw K (lin3r_round.wstep t W)).
  rewrite IH; [|exact HF'|unfold lin3r_round.wstep; destruct (t - 2); reflexivity].
  cbn [imgS]. f_equal. rewrite rs_tl0_wstep by assumption. reflexivity.
Qed.
Lemma walk_sym K l r : Forall (le 2) K ->
  (C, (ls l K, S1, S0 >> S0 >> r)) -[tm]->* (C, (l, S1, S0 >> S0 >> imgS K r)).
Proof.
  intro HF.
  pose proof (lin3w_wipe.walk2_sound K [Tp] l r eq_refl) as H.
  rewrite walk2_all in H by exact HF. cbn [fst snd] in H.
  unfold lin3w_wipe.CHr in H. cbn [ls rs rc Str_app] in H.
  rewrite (lin3w_wipe.rs_tl0r _ r (lin3d38_level0.startsPO'_fw K [Tp] eq_refl)) in H.
  rewrite (rs_tl0_fw K [Tp] r HF eq_refl) in H. cbn [tl0 rs] in H. exact H.
Qed.
Lemma ls_cons1 l t K : ls l (t :: K) = [S0] *> [S1]^^t *> ls l K.
Proof.
  pose proof (stackN_den [N.of_nat t] [] (ls l K)) as H. cbn [stackN app den map] in H.
  rewrite Nat2N.id in H. cbn [ls] in H |- *. rewrite <- H. reflexivity.
Qed.
Lemma ls_app6 l Ai Bd : ls l (Ai ++ Bd) = ls (ls l Bd) Ai.
Proof. induction Ai as [|t Ai IH]; cbn [ls app]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma imgS_train G r : imgS (map N.to_nat (trainToks G)) r = imgR (rev G) 0 r.
Proof.
  induction G as [|g G IH] using rev_ind; [reflexivity|].
  unfold trainToks. rewrite flat_map_app, map_app, imgS_app. fold (trainToks G). rewrite IH.
  rewrite rev_app_distr. cbn [rev app flat_map map imgS imgR img1].
  replace (N.to_nat (g - 2 - 0)) with (N.to_nat g - 2) by lia.
  reflexivity.
Qed.
Lemma run_noDpat c n c' c'' : c -[tm]->> n / c' -> c' -[tm]->> 4 / c'' ->
  forall i ci, i <= n -> c -[tm]->> i / ci -> ~ Dpat ci.
Proof.
  intros Hn H4 i ci Hi Hci HD.
  assert (Hall : c -[tm]->> (n + 4) / c'') by (eapply multistep_trans; eassumption).
  destruct (rewind_split' i (n + 4 - i) tm (n + 4) c c'' Hall ltac:(lia)) as [cm [Hm1 Hm2]].
  pose proof (multistep_deterministic tm i c ci cm Hci Hm1) as <-.
  destruct HD as [l [r ->]]. pose proof (Dpat_halts l r) as [ch [Hh Hhalt]].
  destruct (rewind_split' 3 (n + 4 - i - 3) tm (n + 4 - i) _ c'' Hm2 ltac:(lia)) as [cm3 [Ha Hb]].
  pose proof (multistep_deterministic tm 3 _ ch cm3 Hh Ha) as <-.
  exact (halted_no_multistep tm ch c'' (n + 4 - i - 3) ltac:(lia) Hhalt Hb).
Qed.
