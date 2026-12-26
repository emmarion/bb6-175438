From BusyCoq Require BB62 Helper TM.
From L3 Require lin3b2_rle lin3e0_fastphi lin3r3_win lin3r6_desc lin3s3_vdesc lin3s_frame lin3w_episodes lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc lin3d24_leftend lin3d38_level0 lin3e23_body lin3e50_sweep lin3e51_blife lin3e52_odd.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition fzVw (P : nat) : list rt := enc (dg (removelast (blk P (Lp P - 1))) ++ [phi_ (last (blk P (Lp P - 1)) pA)]).
Definition fzV (P : nat) (r : side) : side := [1;1;1;1;1;1;1] *> rs (fzVw P) (tc (vtail (blk P (Lp P - 1))) *> r).
Lemma lifeE P s l0 n : 1 <= P -> s <= Lp P - 1 ->
  cfgR l0 n (enc (fst (phiF (FVE P) s))) (tc (snd (phiF (FVE P) s)) *> 0inf) -[tm]->*
  cfgR l0 (3 * S s + n) (Tp :: Tp :: T1 :: fzVw P) (tc (vtail (blk P (Lp P - 1))) *> 0inf).
Proof.
  intros HP Hs.
  destruct (phi_life_end (FVE P) s 0 l0 n 0inf HP Hs) as (t & _ & H).
  rewrite lin3b2_rle.zeros_inf in H. cbn [lpow Str_app app] in H.
  apply without_counter in H. cbn [endF fst snd] in H. exact H.
Qed.
Lemma freezeE P s l K n : 1 <= P -> s <= Lp P - 1 ->
  cfgR (ls l K) n (enc (fst (phiF (FVE P) s))) (tc (snd (phiF (FVE P) s)) *> 0inf) -[tm]->+
  lin3w_wipe.CHr l K (repeat Tp (S (3 * S s + n))) (fzV P 0inf).
Proof.
  intros HP Hs. eapply evstep_progress_trans; [apply lifeE; assumption|].
  exact (lin3w_episodes.ovf_pp_wipe l K (3 * S s + n) (fzVw P) (tc (vtail (blk P (Lp P - 1))) *> 0inf)).
Qed.
Definition fwK (Kp : list nat) : list rt := fold_left (fun W t => wstep t W) Kp [Tp].
Lemma tl0_app W X : W <> [] -> tl0 (W ++ X) = tl0 W ++ X.
Proof. destruct W as [|[] W]; [congruence| | |]; intros _; reflexivity. Qed.
Lemma fw_tail K : forall W X, W <> [] ->
  fold_left (fun W t => wstep t W) K (W ++ X) = fold_left (fun W t => wstep t W) K W ++ X.
Proof.
  induction K as [|t K IH]; intros W X HW; [reflexivity|]. cbn [fold_left].
  assert (E : wstep t (W ++ X) = wstep t W ++ X).
  { unfold wstep. rewrite tl0_app by exact HW. rewrite <- app_assoc. reflexivity. }
  rewrite E. apply IH. unfold wstep. destruct (repeat Tp (t - 2)); discriminate.
Qed.
Lemma resumeE lb np Kp m r : Forall (le 2) Kp ->
  lin3w_wipe.CHr lb (Kp ++ [O; np]) (repeat Tp (S m)) r -[tm]->* cfgR lb np (fwK Kp) ([S0]^^m *> r).
Proof.
  intro HK.
  pose proof (lin3w_wipe.resume_parent lb np Kp [] (repeat Tp (S m)) r (Forall_nil _) HK eq_refl) as R.
  cbn [app] in R. eapply evstep_trans; [exact R|].
  change (repeat Tp (S m)) with ([Tp] ++ repeat Tp m). rewrite fw_tail by discriminate. fold (fwK Kp).
  unfold lin3w_wipe.cfgr, cfgR, lin3w_wipe.CHr, lin3s_frame.CHr. rewrite rs_app, lin3w_episodes.rs_rep_nil.
  apply evstep_refl.
Qed.
Lemma lwin_T1 : lin3r3_win.lwin [S0;S1;S1;S1] 2 = Some ([S1;S1;S1], 16%N).
Proof. vm_compute. reflexivity. Qed.
Lemma last_round U l0 n r : Forall (fun x => x <= 1) U ->
  cfgR l0 n (enc (2%nat :: U ++ [1%nat])) ([S0;S0] *> r) -[tm]->* cfgR l0 (3 + n) (enc (2%nat :: U ++ [0%nat])) r.
Proof.
  intro HU.
  destruct (lin3r3_win.win_round U _ _ _ _ l0 n r HU lwin_T1) as (t & _ & Ht).
  change (2%nat :: U ++ [1%nat]) with ((2%nat :: U) ++ [1%nat]). change (2%nat :: U ++ [0%nat]) with ((2%nat :: U) ++ [0%nat]).
  rewrite !enc_app. unfold cfgR, CHr in *. rewrite !rs_app.
  apply multistep_evstep_iff. exists t. exact Ht.
Qed.
Lemma dstk_ge2 q : Forall (le 2) (dstk q).
Proof.
  induction q as [|q IH]; cbn [dstk]; [repeat constructor; lia|].
  apply Forall_app. split; [exact IH|]. constructor; [lia|]. constructor; [unfold lin3r6_desc.gtok; lia|constructor].
Qed.
Lemma parent_life q s n l0 G g r : 2 <= q -> s <= 2 * Lp q ->
  G + clO q s = 3 * s + 21 + 8 * Lp (q - 1) + 4 * (q - 1) + g ->
  cfgR l0 n (enc (phiO q s)) (tc tE *> [S0]^^G *> r) -[tm]->*
  lin3s_frame.CHr (ls l0 [2; 6 + 3 * s + n]) (dstk (q - 1)) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  intros Hq Hs HG.
  set (p := q - 1) in *. assert (Eq : q = S p) by (unfold p; lia). assert (Hp : 1 <= p) by lia.
  pose proof (Lp_pos p) as HLp. pose proof (Lp_pos q) as HLq.
  destruct (conjO p (2 * Lp p - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  pose proof (level_cost q c Hq) as LC. fold p in LC. specialize (LC Hc).
  assert (HF : famOK (FO q tE)) by (left; reflexivity).
  pose proof (usedF_eq (FO q tE) s s HF ltac:(cbn [maxS]; lia) (le_n _)) as U1.
  pose proof (usedF_eq (FO q tE) (2 * Lp q - 2) (2 * Lp q - 2) HF ltac:(cbn [maxS]; lia) (le_n _)) as U2.
  rewrite Nat.sub_diag in U1, U2. unfold cellsF, encF in U1, U2. cbn [phiF fst snd tlen tc length] in U1, U2.
  fold (clO q s) in U1. fold (clO q (2 * Lp q - 2)) in U2.
  pose proof (clO_le p (2 * Lp p - 2)) as BD. pose proof (Lp_ge p) as HGp.
  set (b := usedF (FO q tE) s s + usedEnd (FO q tE) + c) in *.
  set (D := 8 * Lp p + 4 * p + 9 - clO p (2 * Lp p - 2)).
  assert (EG : G = b + (D + g)).
  { unfold b, D. unfold b in LC. lia. }
  destruct (fstep q tE s n G l0 r _ _ c (or_introl eq_refl) Hq Hs Hc ltac:(fold b; lia)) as (_ & _ & R1).
  fold b in R1. fold p in R1.
  eapply evstep_trans; [exact R1|].
  replace (G - b) with (D + g) by lia.
  exact (Bdesc p Hp (ls l0 [2; 6 + 3 * s + n]) D g r ltac:(unfold D; lia)).
Qed.
Lemma walk_outX (A B : list nat) W X : Forall (le 2) (A ++ B) -> lin3w_wipe.startsPO' W = true ->
  lin3w_wipe.CHr (ls 0inf (B ++ KA)) A W X -[tm]->+ Barr0 (retS (A ++ B) (rs (tl0 W) X)).
Proof.
  intros H1 H2. unfold lin3w_wipe.CHr. rewrite <- lin3s3_vdesc.ls_app4, app_assoc.
  exact (ret_run (A ++ B) W X H1 H2).
Qed.
Lemma chainE P s n Kp q sp np U KK G g : 1 <= P -> s <= Lp P - 1 -> Forall (le 2) Kp -> 2 <= q -> sp <= 2 * Lp q ->
  Forall (fun x => x <= 1) U -> fwK Kp = enc (2%nat :: U ++ [1%nat]) -> phiO q sp = 2%nat :: U ++ [0%nat] -> Forall (le 2) KK ->
  3 * S s + n = 2 + G -> G + clO q sp = 3 * sp + 21 + 8 * Lp (q - 1) + 4 * (q - 1) + g ->
  cfgR (ls (ls 0inf (KK ++ KA)) (Kp ++ [O; np])) n (enc (fst (phiF (FVE P) s))) (tc (snd (phiF (FVE P) s)) *> 0inf) -[tm]->+
  Barr0 (retS (dstk (q - 1) ++ [2; 6 + 3 * sp + (3 + np)] ++ KK) (rs [T0] ([S1] *> [S0]^^g *> fzV P 0inf))).
Proof.
  intros HP Hs HKp Hq Hsp HU EX EPh HKK EGn HG.
  eapply progress_evstep_trans; [apply freezeE; assumption|].
  rewrite EGn.
  eapply evstep_trans; [apply resumeE; exact HKp|].
  rewrite EX.
  replace ([S0]^^(2 + G) *> fzV P 0inf) with ([S0;S0] *> [S0]^^G *> fzV P 0inf) by reflexivity.
  eapply evstep_trans; [exact (last_round U _ np _ HU)|].
  rewrite <- EPh.
  eapply evstep_trans; [exact (parent_life q sp (3 + np) _ G g (fzV P 0inf) Hq Hsp HG)|].
  apply progress_evstep.
  set (m := 6 + 3 * sp + (3 + np)).
  change (lin3s_frame.CHr (ls (ls 0inf (KK ++ KA)) [2; m]) (dstk (q - 1)) [T1] ([S1] *> [S0]^^g *> fzV P 0inf))
    with (lin3w_wipe.CHr (ls (ls 0inf (KK ++ KA)) [2; m]) (dstk (q - 1)) [T1] ([S1] *> [S0]^^g *> fzV P 0inf)).
  unfold lin3w_wipe.CHr. rewrite <- !lin3s3_vdesc.ls_app4.
  replace ((dstk (q - 1) ++ [2; m]) ++ KK ++ KA) with ([] ++ ((dstk (q - 1) ++ [2; m]) ++ KK) ++ KA)
    by (cbn [app]; rewrite <- !app_assoc; reflexivity).
  replace (dstk (q - 1) ++ [2; m] ++ KK) with ([] ++ (dstk (q - 1) ++ [2; m]) ++ KK)
    by (cbn [app]; rewrite <- !app_assoc; reflexivity).
  rewrite lin3s3_vdesc.ls_app4.
  apply (walk_outX [] ((dstk (q - 1) ++ [2; m]) ++ KK) [T1]); [|reflexivity].
  cbn [app]. rewrite <- app_assoc. apply Forall_app. split; [apply dstk_ge2|]. constructor; [lia|].
  constructor; [unfold m; lia|exact HKK].
Qed.
Local Open Scope N_scope.
Definition nfr (s n : N) : N := 3 * (s + 1) + n.
Definition needP (q : nat) (sp : N) (cl : nat) : N :=
  3 * sp + 21 + 8 * lin3e0_fastphi.LpF (q - 1) + 4 * N.of_nat (q - 1) - N.of_nat cl.
Definition lastOK (D : list nat) (W : list rt) : bool :=
  match D with
  | 2%nat :: U0 =>
    (Nat.eqb (last U0 9%nat) 0 && forallb (fun x => Nat.leb x 1) U0 && rts_eqb W (enc (2%nat :: removelast U0 ++ [1%nat])))%bool
  | _ => false
  end.
Lemma lastOK_ok D W : lastOK D W = true ->
  exists U, Forall (fun x => (x <= 1)%nat) U /\ D = 2%nat :: U ++ [0%nat] /\ W = enc (2%nat :: U ++ [1%nat]).
Proof.
  destruct D as [|[|[|[|d]]] U0]; cbn [lastOK]; try discriminate.
  intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.eqb_eq in H1. apply rts_eqb_eq in H3.
  assert (HU0 : U0 <> []) by (intro E; subst U0; cbn in H1; discriminate).
  pose proof (app_removelast_last 9%nat HU0) as EU.
  exists (removelast U0). split; [|split].
  - rewrite forallb_forall in H2. apply Forall_forall. intros x Hx. apply Nat.leb_le. apply H2.
    rewrite EU. apply in_or_app. left. exact Hx.
  - f_equal. rewrite <- H1. exact EU.
  - exact H3.
Qed.
Definition freeE (st : rst) (Kp : list nat) (q : nat) (sp np : N) (K : list N) : option (nat * N * N * N) :=
  match st with
  | (FVE P, s, n) =>
    let Dp := phiOF q sp in
    let nf := nfr s n in
    let nd := needP q sp (lin3b1_jump.rl (enc Dp)) in
    if (Nat.leb 1 P && (s <? lin3e0_fastphi.LpF P) && forallb (Nat.leb 2) Kp && Nat.leb 2 q && (1 <=? sp) &&
        (sp <=? 2 * lin3e0_fastphi.LpF q) && lastOK Dp (fwK Kp) && (nd + 2 <=? nf) && forallb (N.leb 2) K)%bool
    then Some (P, nf, tok sp (np + 3), nf - 2 - nd) else None
  | _ => None
  end.
Lemma forallb_le2n K : forallb (Nat.leb 2) K = true -> Forall (le 2) K.
Proof.
  induction K as [|t K IH]; intro H; [constructor|]. cbn [forallb] in H. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. constructor; [exact H1|exact (IH H2)].
Qed.
