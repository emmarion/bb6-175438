From BusyCoq Require BB62.
From L3 Require lin3s2_ax lin3s2_f1 lin3s2_frame lin3s2_level0 lin3s4_ident lin3s4_ret2 lin3s5_child.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3b2_sim lin3s4_sim lin3s10_lm lin3s11_tape lin3s11_frame lin3s12_sweep lin3s13_konst lin3s13_reent lin3s13_fdacc lin3s13_ms48 lin3e4_loc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition locTab : list (nat * mac) :=
  [ (0%nat, lin3s4_ret2.try_ret2); (2%nat, lin3s4_ret2.try_walkN2);
    (3%nat, gV (try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG);
    (4%nat, gV try_bcovf_v bcovfG); (5%nat, gV try_reent_v13 reentG); (6%nat, gV try_beven_v13 bevenG);
    (8%nat, gV try_death3_v deathG); (9%nat, gV try_aend4_vF13 aendG);
    (10%nat, orM lin3s2_level0.try_L0B lin3s2_level0.try_L0A); (11%nat, lin3s2_ax.try_AX);
    (12%nat, lin3s2_frame.try_frame lin3s2_f1.tbl1); (13%nat, gV try_train_v13 trainG);
    (15%nat, gV try_fdesc12_vA fdescG); (18%nat, gV try_iterV_v iterG);
    (19%nat, ifM identG lin3s4_ident.try_ident); (20%nat, ifM sweepG try_sweep3F);
    (26%nat, gV try_win_v winG); (27%nat, ifM locG locCore);
    (99%nat, gV (fun v _ => try_jump9_v v) jumpG) ].
Fixpoint lookM (j : nat) (t : list (nat * mac)) : mac :=
  match t with
  | [] => fun _ => None
  | (i, m) :: t' => if Nat.eqb i j then m else lookM j t'
  end.
Lemma lookM_wloc j t : Forall (fun p => WLoc (snd p)) t -> WLoc (lookM j t).
Proof.
  induction 1 as [|[i m] t Hm _ IH]; [intros c c' k H; discriminate|].
  cbn [lookM]. destruct (Nat.eqb i j); [exact Hm|exact IH].
Qed.
Theorem locTab_ok : Forall (fun p => WLoc (snd p)) locTab.
Proof.
  repeat constructor; cbn [snd].
  - exact ret2_wloc.
  - exact walkN2_wloc.
  - exact child_wloc.
  - exact bcovf_wloc.
  - exact reent_wloc.
  - exact beven_wloc.
  - exact death_wloc.
  - exact aend_wloc.
  - exact L0_wloc.
  - exact AX_wloc.
  - exact (frame_wloc _ lin3s2_f1.tbl1_ok).
  - exact train_wloc.
  - exact fdesc_wloc.
  - exact iter_wloc.
  - exact ident_wloc.
  - exact sweep_wloc.
  - exact win_wloc.
  - exact loc_wloc.
  - exact jump_wloc.
Qed.
Definition wstep (g : lmv -> bool) (c : rcfg) : option (rcfg * N) :=
  match moveG4 g c with Some (j, _) => lookM j locTab c | None => None end.
Theorem wstep_wloc g : WLoc (wstep g).
Proof.
  intros c c' k H. unfold wstep in H. destruct (moveG4 g c) as [[j r]|]; [|discriminate].
  exact (lookM_wloc j _ locTab_ok _ _ _ H).
Qed.
From L3 Require Import lin3e3_memo.
Definition MemoOK (e : ecert) : Prop :=
  forall X, LB (denote (eq_ e, eL e, es e, eW e ++ (S0, eg e) :: X)) (denote (eq' e, eL' e, es' e, eW' e ++ (S0, eg' e) :: X)) (ek e).
Fixpoint dropZ (R : list run) : list run :=
  match R with
  | (S0, n) :: R' => if N.eqb n 0 then dropZ R' else R
  | _ => R
  end.
Lemma dropZ_spec R : exists m, R = repeat (S0, 0%N) m ++ dropZ R.
Proof.
  induction R as [|[[] n] R [m IH]].
  - exists O. reflexivity.
  - cbn [dropZ]. destruct (N.eqb_spec n 0) as [->|]; [|exists O; reflexivity].
    exists (S m). cbn [repeat app]. rewrite <- IH. reflexivity.
  - exists O. reflexivity.
Qed.
Lemma den_zeros m Y r : den (repeat (S0, 0%N) m ++ Y) r = den Y r.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [repeat app den]. rewrite IH. reflexivity. Qed.
Definition splitGap (R : list run) : option (list run * N) :=
  match dropZ (rev R) with (S0, g) :: rW => Some (rev rW, g) | _ => None end.
Lemma splitGap_spec R W g : splitGap R = Some (W, g) -> forall Y, den (R ++ Y) 0inf = den (W ++ (S0, g) :: Y) 0inf.
Proof.
  unfold splitGap. destruct (dropZ_spec (rev R)) as [m Hm].
  destruct (dropZ (rev R)) as [|[[] g'] rW] eqn:E; try discriminate.
  intro H. injection H as <- <-. intro Y.
  rewrite <- (rev_involutive R), Hm, rev_app_distr. cbn [rev].
  rewrite rev_repeat, <- !app_assoc, den_app, den_app. cbn [app]. rewrite den_zeros, den_app. reflexivity.
Qed.
Theorem memo_wloc e : MemoOK e -> WLoc (try_memoE e).
Proof.
  intros He [[[q LL] s] RR] c' k H Y. unfold try_memoE in H.
  destruct (q_eqb q (eq_ e) && sym_eqb s (es e) && runs_eqb LL (eL e))%bool eqn:E1; [|discriminate].
  apply andb_prop in E1 as [E1 E3]. apply andb_prop in E1 as [E1 E2].
  apply q_eqb_true in E1. apply sym_eqb_true in E2. apply runs_eqb_true in E3.
  destruct (stripW (eW e) RR) as [[G rest]|] eqn:E4; [|discriminate].
  destruct (N.leb_spec (eg e) G) as [E5|]; [|discriminate].
  injection H as <- <-. apply stripW_spec in E4. subst q s LL RR.
  pose proof (He ((S0, (G - eg e)%N) :: rest ++ Y)) as HX.
  cbn [appR]. rewrite <- !app_assoc. cbn [app].
  rewrite !denote_eq in HX |- *. rewrite !den_split in HX.
  replace (eg e + (G - eg e))%N with G in HX by lia. exact HX.
Qed.
Theorem memoL_wloc tbl : Forall MemoOK tbl -> WLoc (memoL tbl).
Proof.
  induction 1 as [|e tbl He _ IH]; intros c c' k H; cbn [memoL] in H; [discriminate|].
  destruct (try_memoE e c) as [[c1 k1]|] eqn:Em.
  - injection H as <- <-. exact (memo_wloc e He _ _ _ Em).
  - exact (IH _ _ _ H).
Qed.
