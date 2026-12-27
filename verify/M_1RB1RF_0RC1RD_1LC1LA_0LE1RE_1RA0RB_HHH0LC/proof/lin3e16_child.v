From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c2_to_c9_glue c6_to_m1_ucert d31_to_e16_pi d40_to_r20_jumpc r13_to_r13_tlaw s_collision_to_shed.
From L3 Require lin3s7_blk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_round lin3k_phi lin3b1_jump.
Import lin3r_round lin3r_count lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c3_marker lin3d31_child lin3m1_ucert lin3m3_child lin3r13_psi
 lin3e16_pi.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition eqv (A B : list rt) : Prop := pw A = pw B /\ rl A = rl B /\ dig A = dig B.
Lemma eqv_refl A : eqv A A. Proof. repeat split. Qed.
Lemma eqv_sym A B : eqv A B -> eqv B A. Proof. intros (H1 & H2 & H3). repeat split; congruence. Qed.
Lemma eqv_trans A B C : eqv A B -> eqv B C -> eqv A C.
Proof. intros (H1 & H2 & H3) (H4 & H5 & H6). repeat split; congruence. Qed.
Lemma eqv_ctx C A B R : eqv A B -> eqv (C ++ A ++ R) (C ++ B ++ R).
Proof.
  intros (H1 & H2 & H3). unfold eqv. rewrite !pw_app, !rl_app', !dig_app, H1, H2, H3. repeat split.
Qed.
Lemma eqv_pre C A B : eqv A B -> eqv (C ++ A) (C ++ B).
Proof. intro H. pose proof (eqv_ctx C A B [] H) as E. rewrite !app_nil_r in E. exact E. Qed.
Lemma Dt_3k k : Dt (3 + k) = repeat Tp k ++ [T1].
Proof. unfold Dt. cbn [Nat.add Nat.eqb]. replace (S (S (S k)) - 3)%nat with k by lia. reflexivity. Qed.
Lemma Dt_4k k : Dt (S (3 + k)) = repeat Tp (S k) ++ [T1].
Proof. change (S (3 + k)) with (3 + S k)%nat. apply Dt_3k. Qed.
Lemma e_PZ : eqv [T1] [Tp; T0]. Proof. repeat split. Qed.
Ltac eqv_k := unfold eqv; rewrite ?Dt_4k, ?Dt_3k, <- ?app_assoc, ?pw_repTp, ?rl_app', ?rl_repTp, ?dig_app, ?dig_repTp;
  cbn [app pw fst snd rl rtl dig]; rewrite ?Nat2Z.inj_succ; repeat split; try (f_equal; ring); try lia.
Lemma e_merge s : (2 <= s)%nat -> eqv (Dt (S s) ++ [T1; T0]) (Dt s ++ [T0; Tp; T1]).
Proof. intro H. destruct (scases s H) as [-> | [k ->]]; [repeat split | eqv_k]. Qed.
Lemma e_mergep s : (2 <= s)%nat -> eqv (Dt (S s) ++ [T1]) (Dt s ++ [T0; Tp; Tp]).
Proof. intro H. destruct (scases s H) as [-> | [k ->]]; [repeat split | eqv_k]. Qed.
Lemma psweep_eqv n : forall R, (length R <= n)%nat -> forall L L', Forall (le 2) L -> lin3s_frame.psweep L R = Some L' ->
  Forall (le 2) L' /\ eqv (dec L ++ R) (dec L').
Proof.
  induction n as [|n IH]; intros R Hlen L L' HL H.
  - destruct R; [|cbn in Hlen; lia]. cbn in H. inversion H; subst. rewrite app_nil_r. split; [exact HL | apply eqv_refl].
  - destruct R as [|x R]; [cbn in H; inversion H; subst; rewrite app_nil_r; split; [exact HL | apply eqv_refl]|].
    cbn [length] in Hlen. destruct x.
    +  destruct R as [|y R]; [discriminate|]. cbn [length] in Hlen. destruct y.
      *  cbn [lin3s_frame.psweep] in H. destruct L as [|[|[|[|t]]] L]; try discriminate.
        destruct L as [|s L]; [discriminate|]. destruct R as [|z R]; [discriminate|].
        inversion HL as [|a b _ HL1]; subst. inversion HL1 as [|a b Hs HL2]; subst.
        destruct (IH (z :: R) ltac:(cbn [length] in *; lia) (3 :: S s :: L) L' ltac:(constructor; [lia | constructor; [lia | exact HL2]]) H)
          as [HF HE].
        split; [exact HF|]. eapply eqv_trans; [|exact HE].
        cbn [dec]. change (Dt 2) with [T0]. change (Dt 3) with [T1].
        replace (((dec L ++ Dt s) ++ [T0]) ++ Tp :: Tp :: z :: R) with (dec L ++ (Dt s ++ [T0; Tp; Tp]) ++ z :: R)
          by (rewrite <- !app_assoc; reflexivity).
        replace (((dec L ++ Dt (S s)) ++ [T1]) ++ z :: R) with (dec L ++ (Dt (S s) ++ [T1]) ++ z :: R)
          by (rewrite <- !app_assoc; reflexivity).
        apply eqv_ctx, eqv_sym, e_mergep. exact Hs.
      *  cbn [lin3s_frame.psweep] in H.
        destruct (IH R ltac:(lia) (3 :: L) L' ltac:(constructor; [lia | exact HL]) H) as [HF HE].
        split; [exact HF|]. eapply eqv_trans; [|exact HE].
        cbn [dec]. change (Dt 3) with [T1].
        replace ((dec L ++ [T1]) ++ R) with (dec L ++ [T1] ++ R) by (rewrite <- !app_assoc; reflexivity).
        change (dec L ++ Tp :: T0 :: R) with (dec L ++ [Tp; T0] ++ R).
        apply eqv_ctx, eqv_sym, e_PZ.
      *  cbn [lin3s_frame.psweep] in H. destruct L as [|[|[|[|t]]] L]; try discriminate.
        destruct L as [|s L]; [discriminate|].
        inversion HL as [|a b _ HL1]; subst. inversion HL1 as [|a b Hs HL2]; subst.
        destruct (IH R ltac:(lia) (2 :: 3 :: S s :: L) L' ltac:(constructor; [lia | constructor; [lia | constructor; [lia | exact HL2]]]) H)
          as [HF HE].
        split; [exact HF|]. eapply eqv_trans; [|exact HE].
        cbn [dec]. change (Dt 2) with [T0]. change (Dt 3) with [T1].
        replace (((dec L ++ Dt s) ++ [T0]) ++ Tp :: T1 :: R) with (dec L ++ (Dt s ++ [T0; Tp; T1]) ++ R)
          by (rewrite <- !app_assoc; reflexivity).
        replace ((((dec L ++ Dt (S s)) ++ [T1]) ++ [T0]) ++ R) with (dec L ++ (Dt (S s) ++ [T1; T0]) ++ R)
          by (rewrite <- !app_assoc; reflexivity).
        apply eqv_ctx, eqv_sym, e_merge. exact Hs.
    +  cbn [lin3s_frame.psweep] in H.
      destruct (IH R ltac:(lia) (2 :: L) L' ltac:(constructor; [lia | exact HL]) H) as [HF HE].
      split; [exact HF|]. cbn [dec] in HE. change (Dt 2) with [T0] in HE. rewrite <- app_assoc in HE. exact HE.
    +  cbn [lin3s_frame.psweep] in H.
      destruct (IH R ltac:(lia) (3 :: L) L' ltac:(constructor; [lia | exact HL]) H) as [HF HE].
      split; [exact HF|]. cbn [dec] in HE. change (Dt 3) with [T1] in HE. rewrite <- app_assoc in HE. exact HE.
Qed.
Lemma wfold_eqv K : forall W, Forall (le 2) K -> sPO W -> eqv (lin3d23_casc.wfold K W) (Tp :: dec K ++ tl0 W).
Proof.
  induction K as [|t K IH]; intros W HK HS.
  - cbn [lin3d23_casc.wfold fold_left dec app]. destruct HS as [W'' [-> | ->]]; cbn [tl0].
    + change (T1 :: W'') with ([] ++ [T1] ++ W''). change (Tp :: T0 :: W'') with ([] ++ [Tp; T0] ++ W'').
      apply eqv_ctx, e_PZ.
    + apply eqv_refl.
  - inversion HK as [|a b Ht HK']; subst.
    change (lin3d23_casc.wfold (t :: K) W) with (lin3d23_casc.wfold K (wstep t W)).
    pose proof (IH (wstep t W) HK' (rep_sPO _ _)) as E.
    rewrite tl0_wstep in E by exact Ht. rewrite dec_cons, <- app_assoc. exact E.
Qed.
Lemma head_tok gc s C : (gc <= 3)%nat -> (2 <= s)%nat ->
  (pos (C ++ dec (lin3c9_glue.c7toks (keyE gc) s)) = -2 * pos (C ++ Dt s ++ [T0]) + 2 * Z.of_nat gc)%Z /\
  rl (C ++ dec (lin3c9_glue.c7toks (keyE gc) s)) = (rl (C ++ Dt s ++ [T0]) + 3 + gc)%nat /\
  dig (C ++ dec (lin3c9_glue.c7toks (keyE gc) s)) = S (dig (C ++ Dt s ++ [T0])).
Proof.
  intros Hg Hs. unfold pos. rewrite !pw_app, !rl_app', !dig_app.
  destruct (pw C) as [a w].
  destruct gc as [|[|[|[|gc]]]]; [| | | |lia]; cbn [keyE lin3c9_glue.c7toks dec app];
    change (Dt 2) with [T0]; change (Dt 3) with [T1];
    (destruct (scases s Hs) as [-> | [k ->]];
     [ change (Dt 2) with [T0]; change (Dt 3) with [T1]; cbn [app pw fst snd rl rtl dig]; repeat split; lia
     | rewrite ?Dt_4k, ?Dt_3k, <- ?app_assoc, ?pw_repTp, ?rl_app', ?rl_repTp, ?dig_app, ?dig_repTp;
       cbn [app pw fst snd rl rtl dig]; rewrite ?Nat2Z.inj_succ; repeat split; lia ]).
Qed.
Local Open Scope Z_scope.
Definition gfold (v : Z) (Hs : list N) : Z := fold_left (fun v H => 4 * v - Z.of_N H) Hs v.
Definition csum (Hs : list N) : Z := fold_right (fun H a => Z.of_N H + 6 + a) 0 Hs.
Definition cO (P : nat) (s : N) : Z := Z.of_nat (rl (enc (phiON P s))).
Definition cE (P : nat) (rho : N) : Z := Z.of_nat (rl (enc (phiEN P rho))).
Lemma cellsFN_O P s : Z.of_nat (cellsFN (FO P tE) s) = cO P s.
Proof. unfold cellsFN, cO. cbn [phiFN fst snd tlen tc length]. rewrite Nat.add_0_r. reflexivity. Qed.
Lemma cellsFN_E P s : Z.of_nat (cellsFN (FE P tE) s) = cE P s.
Proof. unfold cellsFN, cE. cbn [phiFN fst snd tlen tc length]. rewrite Nat.add_0_r. reflexivity. Qed.
Theorem stepb_law P s G H st G' : stepb P s G H st = Some G' ->
  let '(_, _, _, P2, s2) := st in
  P2 = S P /\
  pos (enc (phiON P2 s2)) - Z.of_N G' = 4 * (pos (enc (phiON P s)) - Z.of_N G) - Z.of_N H /\
  Z.of_nat (stepInc st) + cO P2 s2 + Z.of_N G' = cO P s + Z.of_N G + 6 + Z.of_N H.
Proof.
  destruct st as [[[[k1 gc] k2] P2] s2]. unfold stepb, stepInc.
  destruct ((k1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s k1 + N.of_nat gc =? G))%N eqn:Hc;
    [|discriminate].
  apply andb_prop in Hc as [Hc Hu]. apply andb_prop in Hc as [Hk Hs].
  apply N.leb_le in Hk. apply N.leb_le in Hs. apply N.eqb_eq in Hu.
  destruct (iterC k2 (enc (phiON P (s - k1)) ++ dgt gc ++ [T0]) tE) as [[[Y [| | | |]] u]|] eqn:Hi;
    try discriminate.
  destruct (rts_eqb Y (enc (phiON P2 s2)) && (N.of_nat u <=? H)%N && (s2 <=? 2 * LpN P2)%N) eqn:Hb;
    [|discriminate].
  intro E. inversion E; subst G'. clear E.
  apply andb_prop in Hb as [Hb _]. apply andb_prop in Hb as [HY HuH].
  apply rts_eqb_eq in HY. subst Y. apply N.leb_le in HuH.
  destruct (iterC_pos _ _ _ _ _ (or_introl eq_refl) Hi) as [Hp Hd].
  pose proof (iterC_cells _ _ _ _ _ _ Hi) as HC. cbn [tlen tc length] in HC.
  destruct (pos_mark (enc (phiON P (s - k1))) gc) as (M1 & M2 & M3).
  rewrite M1 in Hp. rewrite M2, !digO in Hd. rewrite M3 in HC.
  pose proof (jumpO_pos P s k1 Hs Hk) as HJ.
  pose proof (jump_cells (FO P tE) s k1 (or_introl eq_refl) Hs Hk) as HJC. rewrite !cellsFN_O in HJC.
  unfold cO in *. repeat split; lia.
Qed.
Theorem finalb_law P s G st P' s' u : finalb P s G st = Some (P', s', u) ->
  P' = S (S P) /\
  pos (enc (phiON P' s')) = 16 * (pos (enc (phiON P s)) - Z.of_N G) - 4 - Z.of_nat u /\
  Z.of_nat (stepInc st) + cO P' s' = cO P s + Z.of_N G + 13 + Z.of_nat u.
Proof.
  destruct st as [[[[k1 gc] k2] P2] s2]. unfold finalb, stepInc.
  destruct ((k1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s k1 + N.of_nat gc =? G))%N eqn:Hc;
    [|discriminate].
  apply andb_prop in Hc as [Hc Hu]. apply andb_prop in Hc as [Hk Hs].
  apply N.leb_le in Hk. apply N.leb_le in Hs. apply N.eqb_eq in Hu.
  destruct (iterC k2 (enc (phiON P (s - k1)) ++ dgt gc ++ [T0; T1; T0]) t1) as [[[Y [| | | |]] u0]|] eqn:Hi;
    try discriminate.
  destruct (rts_eqb Y (enc (phiON P2 s2))) eqn:Hb; [|discriminate].
  intro E. inversion E; subst P' s' u. clear E. apply rts_eqb_eq in Hb. subst Y.
  destruct (iterC_pos _ _ _ _ _ (or_intror eq_refl) Hi) as [Hp Hd].
  pose proof (iterC_cells _ _ _ _ _ _ Hi) as HC. cbn [tlen tc length] in HC.
  destruct (pos_markD (enc (phiON P (s - k1))) gc) as (M1 & M2 & M3).
  rewrite M1 in Hp. rewrite M2, !digO in Hd. rewrite M3 in HC.
  pose proof (jumpO_pos P s k1 Hs Hk) as HJ.
  pose proof (jump_cells (FO P tE) s k1 (or_introl eq_refl) Hs Hk) as HJC. rewrite !cellsFN_O in HJC.
  unfold cO in *. repeat split; lia.
Qed.
Theorem chainb_law Hs : forall cs P s G fin P' s' u, chainb P s G Hs cs fin = Some (P', s', u) ->
  P' = (P + length Hs + 2)%nat /\
  pos (enc (phiON P' s')) = 16 * gfold (pos (enc (phiON P s)) - Z.of_N G) Hs - 4 - Z.of_nat u /\
  Z.of_nat (chainInc cs fin) + cO P' s' = cO P s + Z.of_N G + csum Hs + 13 + Z.of_nat u.
Proof.
  induction Hs as [|H Hs IH]; intros cs P s G fin P' s' u Hc.
  - destruct cs; [|discriminate]. cbn [chainb] in Hc. cbn [length gfold fold_left csum fold_right chainInc].
    destruct (finalb_law P s G fin P' s' u Hc) as (E1 & E2 & E3). repeat split; lia.
  - destruct cs as [|st cs]; [discriminate|]. cbn [chainb] in Hc.
    destruct (stepb P s G H st) as [G'|] eqn:Hst; [|discriminate].
    pose proof (stepb_law P s G H st G' Hst) as L1.
    destruct st as [[[[k1 gc] k2] P2] s2]. destruct L1 as (E1 & E2 & E3).
    destruct (IH cs P2 s2 G' fin P' s' u Hc) as (F1 & F2 & F3).
    rewrite chainInc_cons. cbn [length gfold fold_left csum fold_right].
    change (fold_left (fun v H0 => 4 * v - Z.of_N H0) Hs ?v) with (gfold v Hs).
    change (fold_right (fun H0 a => Z.of_N H0 + 6 + a) 0 Hs) with (csum Hs).
    replace (4 * (pos (enc (phiON P s)) - Z.of_N G) - Z.of_N H) with (pos (enc (phiON P2 s2)) - Z.of_N G') by lia.
    repeat split; lia.
Qed.
Lemma gapsN_len q : length (gapsN q) = q.
Proof. unfold gapsN. rewrite length_map, length_rev, length_seq. reflexivity. Qed.
Theorem childChk_law P rho gbc ct P' s' uf inc c : childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  P' = (2 * P + 3)%nat /\
  pos (enc (phiON P' s')) =
    16 * gfold (-2 * (pos (enc (phiEN (S P) rho)) - Z.of_N gbc) - 6 * Z.of_N (LpN P)) (gapsN (P - 1) ++ [6%N])
    - 4 - Z.of_nat uf /\
  Z.of_N inc + cO P' s' =
    cE (S P) rho + Z.of_N gbc + 6 * Z.of_N (LpN P) + csum (gapsN (P - 1) ++ [6%N]) + 19 + Z.of_nat uf.
Proof.
  destruct ct as [[[[[[k1 gc] kr] P0] s0] cs] fin]. unfold childChk.
  destruct (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
            (usedFN (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool eqn:Eb; [|discriminate].
  repeat (apply andb_prop in Eb as [Eb ?]).
  match goal with H1 : Nat.leb 2 P = true, H2 : (k1 <=? rho)%N = true, H3 : (rho <=? _)%N = true,
                  H4 : Nat.leb gc 3 = true, H5 : (_ =? gbc)%N = true |- _ =>
    apply Nat.leb_le in H1; apply N.leb_le in H2; apply N.leb_le in H3; apply Nat.leb_le in H4;
    apply N.eqb_eq in H5; rename H1 into HP, H2 into Hk, H3 into Hr, H4 into Hg, H5 into Hgbc end.
  destruct (dsweep (VplN (S P)) tE) as [[[Yd [| | | |]] c0]|] eqn:Ed; try discriminate.
  destruct (rts_eqb Yd _) eqn:EY; [|discriminate].
  destruct (enc (phiEN (S P) (rho - k1))) as [|[] [|[] W]] eqn:EW; try discriminate.
  destruct (lin3s_frame.psweep [3%nat] W) as [[|[|[|[|]]] [|s K]]|] eqn:Ep; try discriminate.
  destruct (forallb (Nat.leb 2) (s :: K)) eqn:EF; [|discriminate].
  destruct (iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE)
    as [[[Y [| | | |]] ur]|] eqn:Ei; try discriminate.
  destruct (rts_eqb Y (enc (phiON P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool eqn:Eb2; [|discriminate].
  apply andb_prop in Eb2 as [EY2 Hu]. apply rts_eqb_eq in EY2. subst Y. apply N.leb_le in Hu.
  destruct (chainb P0 s0 (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6%N]) cs fin) as [[[P1 s1] u1]|] eqn:Ec;
    [|discriminate].
  intro H. injection H as <- <- <- <- <-.
  assert (Hr' : (rho < LpN (S P))%N) by (pose proof (lin3s7_blk.LpN_pos (S P)); lia).
  apply lin3d23_casc.forallb_le2 in EF. apply Forall_cons_iff in EF as [Hs2 HK2].
  destruct (psweep_eqv (length W) W (le_n _) [3%nat] _ ltac:(constructor; [lia | constructor]) Ep) as [_ E1].
  apply (eqv_pre [Tp]) in E1. cbn [dec app] in E1. change (Dt 3) with [T1] in E1. change (Dt 2) with [T0] in E1.
  rewrite <- app_assoc in E1. cbn [app] in E1.
  assert (HKp : Forall (le 2) (lin3c9_glue.c7toks (keyE gc) s ++ K)).
  { apply Forall_app. split; [|exact HK2].
    destruct gc as [|[|[|[|gc]]]]; cbn [keyE lin3c9_glue.c7toks]; repeat constructor; lia. }
  pose proof (wfold_eqv _ [Tp] HKp (ex_intro _ [] (or_intror eq_refl))) as E2.
  cbn [tl0] in E2. rewrite app_nil_r, dec_app in E2.
  destruct (head_tok gc s (Tp :: dec K) Hg Hs2) as (T1' & T2' & T3').
  cbn [app] in T1', T2', T3'.
  destruct E1 as (A1 & A2 & A3). destruct E2 as (B1 & B2 & B3).
  assert (PX : pos (Tp :: T1 :: W) = pos (Tp :: dec K ++ Dt s ++ [T0])) by (unfold pos; rewrite A1; reflexivity).
  assert (PR : pos (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) =
               pos (Tp :: dec K ++ dec (lin3c9_glue.c7toks (keyE gc) s))) by (unfold pos; rewrite B1; reflexivity).
  destruct (iterC_pos _ _ _ _ _ (or_introl eq_refl) Ei) as [Hp Hd].
  pose proof (iterC_cells _ _ _ _ _ _ Ei) as HC. cbn [tlen tc length] in HC.
  pose proof (jumpE_pos (S P) rho k1 Hr' Hk) as HJ. rewrite EW in HJ.
  pose proof (jump_cells (FE (S P) tE) rho k1 (or_introl eq_refl) ltac:(cbn [maxSN]; lia) Hk) as HJC.
  rewrite !cellsFN_E in HJC. unfold cE in HJC at 2. rewrite EW in HJC.
  pose proof (digE (S P) (rho - k1)) as DE. rewrite EW in DE.
  rewrite digO, B3, T3', <- A3, DE in Hd.
  assert (EP0 : P0 = S P) by lia. subst P0.
  destruct (chainb_law _ _ _ _ _ _ _ _ _ Ec) as (C1 & C2 & C3).
  rewrite length_app, gapsN_len in C1. cbn [length] in C1.
  pose proof (incOf_eq cs fin kr k1) as EI.
  rewrite N2Z.inj_sub in C2, C3 by lia. rewrite N2Z.inj_mul, nat_N_Z in C2, C3. change (Z.of_N 6) with 6 in C2, C3.
  split; [lia|]. split.
  - rewrite C2.
    replace (pos (enc (phiON (S P) s0)) - (6 * Z.of_N (LpN P) - Z.of_nat ur))
      with (-2 * (pos (enc (phiEN (S P) rho)) - Z.of_N gbc) - 6 * Z.of_N (LpN P)) by lia.
    reflexivity.
  - unfold cO, cE in *. clear - A2 B2 C3 EI HC HJC HP Hgbc T2';lia.
Qed.
Lemma gapsN_S q : gapsN (S q) = (6 * LpN (S q))%N :: gapsN q.
Proof. unfold gapsN. rewrite seq_S, rev_app_distr. reflexivity. Qed.
Lemma LpN_Z6 p : 6 * Z.of_N (LpN p) = 2 * 4 ^ Z.of_nat (S p) - 2.
Proof. pose proof (lin3r13_tlaw.LpN_Z p). lia. Qed.
Lemma pow4_SZ n : 4 ^ Z.of_nat (S n) = 4 * 4 ^ Z.of_nat n.
Proof. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Theorem gfold_gaps q : forall v, 15 * gfold v (gapsN q ++ [6%N]) =
  15 * 4 ^ Z.of_nat (S q) * v - 8 * (4 ^ Z.of_nat (S q)) ^ 2 + 10 * 4 ^ Z.of_nat (S q) - 2.
Proof.
  induction q as [|q IH]; intro v.
  - unfold gapsN. cbn [seq rev map app gfold fold_left]. change (Z.of_N 6) with 6. change (4 ^ Z.of_nat 1) with 4. ring.
  - rewrite gapsN_S. cbn [app gfold fold_left].
    change (fold_left (fun v0 H => 4 * v0 - Z.of_N H) (gapsN q ++ [6%N]) ?w) with (gfold w (gapsN q ++ [6%N])).
    rewrite IH, N2Z.inj_mul. change (Z.of_N 6) with 6. rewrite LpN_Z6, (pow4_SZ (S q)). ring.
Qed.
Theorem csum_gaps q : 3 * csum (gapsN q ++ [6%N]) = 8 * 4 ^ Z.of_nat (S q) + 12 * Z.of_nat q + 4.
Proof.
  induction q as [|q IH]; [reflexivity|].
  rewrite gapsN_S. cbn [app csum fold_right].
  change (fold_right (fun H a => Z.of_N H + 6 + a) 0 (gapsN q ++ [6%N])) with (csum (gapsN q ++ [6%N])).
  rewrite N2Z.inj_mul. change (Z.of_N 6) with 6. pose proof (LpN_Z6 (S q)) as E. rewrite (pow4_SZ (S q)) in *.
  rewrite Nat2Z.inj_succ. lia.
Qed.
Definition FF (P : nat) : Z := 4 ^ Z.of_nat (P + 2).
Theorem child_value P rho gbc ct P' s' uf inc c : childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  (s' <= 2 * LpN P')%N ->
  P' = (2 * P + 3)%nat /\
  15 * psi (FO P' tE) s' =
    22 * FF P ^ 2 - 120 * (Z.of_nat P + 3) * (FF P + 1) - 127
    - 30 * FF P * (psi (FE (S P) tE) rho - Z.of_N gbc) - 15 * (Z.of_nat uf - 4) /\
  3 * (Z.of_N inc + cO P' s') = 3 * cE (S P) rho + 3 * Z.of_N gbc + 2 * FF P + 12 * Z.of_nat P + 43 + 3 * Z.of_nat uf.
Proof.
  intros Hc Hs'. pose proof Hc as Hc0. unfold childChk in Hc0. destruct ct as [[[[[[k1 gc] kr] P0] s0] cs] fin].
  destruct (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
            (usedFN (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool eqn:Eb; [|discriminate]. clear Hc0.
  repeat (apply andb_prop in Eb as [Eb ?]).
  match goal with H1 : Nat.leb 2 P = true, H3 : (rho <=? _)%N = true |- _ =>
    apply Nat.leb_le in H1; apply N.leb_le in H3; rename H1 into HP, H3 into Hr end.
  assert (Hr' : (rho < LpN (S P))%N) by (pose proof (lin3s7_blk.LpN_pos (S P)); lia).
  destruct (childChk_law _ _ _ _ _ _ _ _ _ Hc) as (E1 & E2 & E3). split; [exact E1|].
  pose proof (posO P' s' Hs') as HO. pose proof (posE (S P) rho Hr') as HE.
  pose proof (gfold_gaps (P - 1) (-2 * (pos (enc (phiEN (S P) rho)) - Z.of_N gbc) - 6 * Z.of_N (LpN P))) as HG.
  pose proof (csum_gaps (P - 1)) as HS.
  replace (S (P - 1)) with P in HG, HS by lia.
  pose proof (LpN_Z6 P) as HL.
  assert (X16 : FF P = 16 * 4 ^ Z.of_nat P).
  { unfold FF. replace (P + 2)%nat with (S (S P)) by lia. rewrite !pow4_SZ. ring. }
  assert (XP' : 4 ^ Z.of_nat (S P') = 256 * (4 ^ Z.of_nat P * 4 ^ Z.of_nat P)).
  { subst P'. replace (S (2 * P + 3)) with (S (S (S (S (P + P))))) by lia. rewrite !pow4_SZ.
    rewrite Nat2Z.inj_add, Z.pow_add_r by lia. ring. }
  rewrite (pow4_SZ P) in HL. rewrite (pow4_SZ (S P)), (pow4_SZ P) in HE.
  rewrite XP' in HO. rewrite X16. rewrite HL in HG. rewrite HL in E3. rewrite HL in E2.
  assert (EP' : Z.of_nat P' = 2 * Z.of_nat P + 3) by (clear - E1 HP;lia).
  replace (Z.of_nat (P - 1)) with (Z.of_nat P - 1) in HS by lia. rewrite Nat2Z.inj_succ in HE.
  set (X := 4 ^ Z.of_nat P) in *. set (v := pos (enc (phiEN (S P) rho))) in *.
  set (g := gfold (-2 * (v - Z.of_N gbc) - (2 * (4 * X) - 2)) (gapsN (P - 1) ++ [6%N])) in *.
  set (pE := psi (FE (S P) tE) rho) in *. set (pO := psi (FO P' tE) s') in *. set (po := pos (enc (phiON P' s'))) in *.
  split; [|(clear - E3 HL HS X;lia)].
  assert (Hv : 3 * v = 3 * pE - 112 * X + 12 * Z.of_nat P + 40) by lia.
  assert (HXv : 3 * (X * v) = 3 * (X * pE) - 112 * (X * X) + 12 * (X * Z.of_nat P) + 40 * X).
  { replace (3 * (X * v)) with (X * (3 * v)) by ring. rewrite Hv. ring. }
  assert (HG' : 15 * g = -30 * (X * v) + 30 * (X * Z.of_N gbc) - 128 * (X * X) + 40 * X - 2).
  { rewrite HG. ring. }
  enough (G : 15 * pO = 5632 * (X * X) - 1920 * (X * Z.of_nat P) - 5760 * X - 120 * Z.of_nat P - 427
                        - 15 * Z.of_nat uf - 480 * (X * pE) + 480 * (X * Z.of_N gbc)) by (rewrite G; ring).
  clear HG Hv HE X16 XP' HS E3 HL. clearbody g po pO pE v.
  generalize dependent (X * v). generalize dependent (X * pE). generalize dependent (X * Z.of_N gbc).
  generalize dependent (X * Z.of_nat P). generalize dependent (X * X). intros. lia.
Qed.
Lemma psiE_cells Pb rho : psi (FE Pb tE) rho = 3 * Z.of_N rho - cE Pb rho.
Proof. unfold psi. rewrite cellsFN_E. reflexivity. Qed.
Lemma psiO_cells q s : psi (FO q tE) s = 3 * Z.of_N s - cO q s.
Proof. unfold psi. rewrite cellsFN_O. reflexivity. Qed.
