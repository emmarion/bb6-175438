From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_episodes.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b2_rle lin3b2_sim lin3b2_walk lin3c0_closure lin3c7_ovf lin3d1_sim6.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
Definition KA_N : list N := [2;580281974;2;539584118;2;537040502;2;536881526;2;536871590;2;516174180]%N.
Definition TB_N : list N := [2;526018166;2;536192630;2;536828534;2;536868278;2;536870762;2;516174117]%N.
Definition tA : N := 516174117%N.
Definition tB : N := 516174180%N.
Fixpoint stack_runsN (K : list N) : list run :=
  match K with [] => [] | t :: K' => (S0, 1%N) :: (S1, t) :: stack_runsN K' end.
Lemma stack_runsN_den K L : den (stack_runsN K ++ L) 0inf = ls (den L 0inf) (map N.to_nat K).
Proof. induction K as [|t K IH]; [reflexivity|]. cbn [stack_runsN app den ls map]. rewrite IH. reflexivity. Qed.
Fixpoint trB (B : list N) : list run :=
  match B with
  | [] => []
  | t :: B' => if N.eqb t 2 then (S1, 3%N) :: trB B' else (S0, (t - 2)%N) :: (S1, 3%N) :: trB B'
  end.
Lemma map_snoc_N (K : list N) t : map N.to_nat (K ++ [t]) = map N.to_nat K ++ [N.to_nat t].
Proof. rewrite map_app. reflexivity. Qed.
Lemma tl0_fw_trB (KN : list N) : Forall (fun t => (2 <= t)%N) KN -> forall W r,
  rs (tl0 (lin3w_episodes.fw (map N.to_nat KN) W)) r = den (trB (rev KN)) (rs (tl0 W) r).
Proof.
  induction KN as [|t KN IH] using rev_ind; intros HF W r; [reflexivity|].
  apply Forall_app in HF. destruct HF as [HF Ht]. inversion Ht as [|? ? Ht2 _]; subst.
  rewrite map_snoc_N, lin3w_episodes.fw_snoc, rev_app_distr. cbn [rev app trB].
  unfold wstep. destruct (N.eqb_spec t 2) as [->|Hne].
  - change (N.to_nat 2 - 2) with O. change (N.to_nat 3) with 3.
    cbn [repeat app tl0 rs rc]. rewrite IH by exact HF. reflexivity.
  - destruct (N.to_nat t - 2) as [|m] eqn:Em; [lia|].
    cbn [repeat app tl0]. rewrite rs_repP. cbn [rs rc]. rewrite IH by exact HF. cbn [den].
    replace (N.to_nat (t - 2)) with (S m) by lia. change (N.to_nat 3) with 3.
    cbn [Str_app lpow app]. rewrite lin3w_episodes.zeros_snoc'. reflexivity.
Qed.
Lemma fwp_app (A B : list nat) : fwp (A ++ B) = lin3w_episodes.fw B (fwp A).
Proof. unfold fwp, lin3w_episodes.fw. rewrite fold_left_app. reflexivity. Qed.
Lemma Forall_le2_N (KN : list N) : Forall (fun t => (2 <= t)%N) KN -> Forall (le 2) (map N.to_nat KN).
Proof. intro H. induction H as [|t KN Ht _ IH]; constructor; [lia | exact IH]. Qed.
Lemma KA_ge2 : Forall (fun t => (2 <= t)%N) KA_N.   Proof. repeat constructor; lia. Qed.
Lemma KA_rl_ge2 : Forall (fun t => (2 <= t)%N) (@removelast N KA_N).   Proof. repeat constructor; lia. Qed.
Definition RR0B : list run := [(S0, (tB - 220)%N); (S1, 3%N)] ++ trB (rev (@removelast N KA_N)).
Definition RR0A : list run := [(S0, (tA - 220)%N); (S1, 3%N)] ++ trB (rev (@removelast N TB_N)).
Definition LBin (W : N) : rcfg := lm_out [] 156 XP t1 (RR0B ++ [(S0, W)]).
Lemma map_removelast (KN : list N) : map N.to_nat (removelast KN) = removelast (map N.to_nat KN).
Proof.
  induction KN as [|a [|b KN] IH]; [reflexivity|reflexivity|].
  change (removelast (a :: b :: KN)) with (a :: removelast (b :: KN)).
  change (map N.to_nat (a :: b :: KN)) with (N.to_nat a :: map N.to_nat (b :: KN)).
  cbn [map]. rewrite IH. reflexivity.
Qed.
Lemma arrival_eq (KN : list N) (t : N) RR0 Atop os :
  Forall (fun t => (2 <= t)%N) (removelast KN) -> (220 <= t)%N ->
  RR0 = [(S0, (t - 220)%N); (S1, 3%N)] ++ trB (rev (removelast KN)) ->
  LEst ((N.to_nat t - 220, Obj 3 (tl0 (fwp (Atop ++ map N.to_nat (removelast KN)))) tE) :: os)
  = denoteF (lm_out [] 156 XP t1 RR0) (rs (tl0 (fwp Atop)) (objR os)).
Proof.
  intros HF Ht ->. rewrite lm_out_denF. unfold LEst, Mst. cbn [objR tc app Str_app].
  rewrite fwp_app, (tl0_fw_trB _ HF). cbn [den].
  rewrite N2Nat.inj_sub. change (N.to_nat 220) with 220. change (N.to_nat 3) with 3. change (N.to_nat 156) with 156.
  reflexivity.
Qed.
Lemma last_app' {A} (l l' : list A) d : l' <> [] -> last (l ++ l') d = last l' d.
Proof.
  intro H. induction l as [|a l IH]; [reflexivity|].
  cbn [app]. rewrite <- IH. destruct (l ++ l') eqn:E; [|reflexivity].
  apply app_eq_nil in E. tauto.
Qed.
Lemma last_KA : last (map N.to_nat KA_N) O = N.to_nat tB.  Proof. reflexivity. Qed.
Theorem arrive_KA Atop os : Forall (le 2) Atop ->
  WS (Atop ++ map N.to_nat KA_N) os -[tm]->+ denoteF (lm_out [] 156 XP t1 RR0B) (rs (tl0 (fwp Atop)) (objR os)).
Proof.
  intro HA. pose proof (WS_train (Atop ++ map N.to_nat KA_N) os) as H.
  rewrite last_app' in H by discriminate. rewrite removelast_app in H by discriminate.
  rewrite last_KA, <- map_removelast in H.
  rewrite <- (arrival_eq KA_N tB RR0B Atop os KA_rl_ge2 ltac:(unfold tB; lia) eq_refl).
  apply H.
  - intro E. apply app_eq_nil in E. destruct E as [_ E]. discriminate.
  - apply Forall_app. split; [exact HA|]. apply Forall_le2_N, KA_ge2.
  - unfold LEMIN, tB. lia.
Qed.
Lemma sim6_plus p c c' n : sim6 p c = (c', n) -> (1 <= n)%N -> forall r, denoteF c r -[tm]->+ denoteF c' r.
Proof.
  intros H Hn r. destruct (sim6_sound p c c' n H r) as (t & Ht & H1).
  destruct t as [|t]; [lia|]. eapply multistep_progress. exact H1.
Qed.
Lemma den_W (RR : list run) (W : N) r : den (RR ++ [(S0, W)]) r = den RR ([0]^^(N.to_nat W) *> r).
Proof. rewrite den_app. reflexivity. Qed.
Fixpoint run_eqb (a b : list run) : bool :=
  match a, b with
  | [], [] => true
  | (x, n) :: a', (y, m) :: b' => sym_eqb x y && N.eqb n m && run_eqb a' b'
  | _, _ => false
  end.
Lemma run_eqb_eq a : forall b, run_eqb a b = true -> a = b.
Proof.
  induction a as [|[x n] a IH]; intros [|[y m] b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply sym_eqb_true in H1. apply N.eqb_eq in H2. subst. f_equal. apply IH. exact H3.
Qed.
Lemma norm_den A B r : run_eqb (napp A []) (napp B []) = true -> den A r = den B r.
Proof.
  intro H. apply run_eqb_eq in H.
  rewrite <- (app_nil_r A), <- (app_nil_r B), <- !napp_den, H. reflexivity.
Qed.
Definition RRtr : list run := [(S0, 363226740); (S1, 6); (S0, 134217726); (S1, 6); (S0, 33554430); (S1, 6);
  (S0, 8388606); (S1, 6); (S0, 2097150); (S1, 6); (S0, 524286); (S1, 6); (S0, 131070); (S1, 6); (S0, 32766); (S1, 6);
  (S0, 8190); (S1, 6); (S0, 2046); (S1, 6); (S0, 510); (S1, 6); (S0, 126); (S1, 6); (S0, 30); (S1, 6); (S0, 6);
  (S1, 12); (S0, 1); (S1, 2)]%N.
Definition RRAf : list run := [(S0, 516173897); (S1, 6); (S0, 536870760); (S1, 6); (S0, 536868276); (S1, 6);
  (S0, 536828532); (S1, 6); (S0, 536192628); (S1, 6); (S0, 526018164); (S1, 6)]%N ++ RRtr.
Definition XA : list rt := enc ([2; 1; 1; 1; 1; 0; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1;
  0; 1; 0; 1; 0; 0; 0; 1; 0; 0; 0; 1; 0; 0; 0; 1; 0; 0; 0; 1; 0; 1; 2; 1; 0; 1; 2; 1; 0; 0; 0; 2; 0]%nat).
Definition nA : N := 484302200%N.
Lemma RRAf_norm : run_eqb (napp (RR0A ++ RRtr) []) (napp RRAf []) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cycBfull_sim : sim6 5654 (LBin 484302324) = (lm_out [] 156 XP t1 RRAf, 12437127550%N).
Proof. vm_compute. reflexivity. Qed.
Definition LAfull (W : N) : rcfg := lm_out [] 156 XP t1 (RR0A ++ RRtr ++ [(S0, W)]).
Definition EAout (W : N) : rcfg := lm_out (stack_runsN KA_N) nA XA tE [(S0, W)].
Lemma cycAfull_sim : sim6 6067 (LAfull 10) = (EAout 6, 1243718341%N).
Proof. vm_compute. reflexivity. Qed.
Theorem cycB_full r :
  denoteF (lm_out [] 156 XP t1 RR0B) ([0]^^(N.to_nat 484302324) *> r) -[tm]->+
  denoteF (lm_out [] 156 XP t1 RR0A) (den RRtr r).
Proof.
  pose proof (sim6_plus _ _ _ _ cycBfull_sim ltac:(lia) r) as H.
  unfold LBin in H. rewrite !lm_out_denF in H. rewrite !lm_out_denF. rewrite den_W in H.
  rewrite <- den_app, (norm_den (RR0A ++ RRtr) RRAf r RRAf_norm). exact H.
Qed.
Theorem cycA_full r :
  denoteF (lm_out [] 156 XP t1 RR0A) (den RRtr ([0]^^10 *> r)) -[tm]->+
  cfgR (ls 0inf (map N.to_nat KA_N)) (N.to_nat nA) XA (tc tE *> [0]^^6 *> r).
Proof.
  pose proof (sim6_plus _ _ _ _ cycAfull_sim ltac:(lia) r) as H.
  unfold LAfull, EAout in H. rewrite !lm_out_denF in H. rewrite lm_out_denF.
  rewrite !den_app in H. cbn [den] in H.
  rewrite <- (app_nil_r (stack_runsN KA_N)), stack_runsN_den in H. exact H.
Qed.
