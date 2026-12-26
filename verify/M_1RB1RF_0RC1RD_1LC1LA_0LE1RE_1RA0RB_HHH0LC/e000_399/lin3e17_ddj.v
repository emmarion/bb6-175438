From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e15_ucls lin3e17_cls.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d28_dd lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Definition ddLd : list nat := [1; 2; 1; 0; 1; 2; 1; 0; 0; 0; 2; 0].
Definition itLd : list nat := [0; 0; 1; 0; 0; 0; 1; 0; 0; 0; 2; 0].
Lemma ddj_word hb u : NF u ->
  ddcontact (reg hb (u ++ [pB; pDp; pB])) = Some (enc ([2] ++ (hdd hb :: dg u) ++ ddLd)).
Proof.
  intro Hu. unfold reg. set (w := u ++ [pB; pDp; pB]).
  change (enc ((2 :: [hdd hb]) ++ dg w ++ [0])) with (Tp :: T1 :: enc ([hdd hb] ++ dg w ++ [0])).
  cbn [ddcontact]. rewrite enc_app. change [3] with (stk [1]). rewrite (sw01 [hdd hb] [1] _ (hdd_le hb)).
  rewrite enc_app.
  assert (Hnb : ~ In pBp w).
  { unfold w. intro Hi. apply in_app_or in Hi as [Hi|[Hi|[Hi|[Hi|[]]]]]; try discriminate. exact (NF_noBp u Hu Hi). }
  rewrite (sw_pairs w ([1] ++ [hdd hb]) _ ltac:(discriminate) Hnb).
  unfold w. rewrite (rndc_NF_nc u Hu [pB; pDp; pB] false [pBp; lin3k_phi.pA; pB] true eq_refl).
  rewrite addLast_false. cbn [enc dt app sweepE]. rewrite dg_app. cbn [dg pdig app].
  set (V' := [1; hdd hb] ++ dg u ++ [1; 2; 1; 0; 1]).
  replace (1 :: hdd hb :: dg u ++ [1; 2; 1; 0; 1; 1]) with (V' ++ [1])
    by (unfold V'; cbn [app]; rewrite <- !app_assoc; reflexivity).
  rewrite stk_snoc. cbn [ddend Nat.add].
  replace (2 :: 2 :: 2 :: 3 :: 4 :: stk V') with (stk (V' ++ [2; 1; 0; 0; 0]))
    by (unfold stk; rewrite map_app, rev_app_distr; reflexivity).
  rewrite walk_stk by (try reflexivity; unfold V'; discriminate).
  f_equal. cbn [tl0]. change [Tp; T1; T0] with (enc [2; 0]). rewrite <- enc_app. f_equal.
  unfold V', ddLd. cbn [app inc_head]. rewrite <- !app_assoc. reflexivity.
Qed.
Definition mkp (a b : nat) : ps :=
  match a, b with O, O => pC | O, _ => pD | _, O => lin3k_phi.pA | _, _ => pB end.
Fixpoint shp (d : nat) (u : list ps) : list ps :=
  match u with [] => [] | x :: u' => mkp d (phi_ x) :: shp (plo x) u' end.
Fixpoint lastlo (d : nat) (u : list ps) : nat := match u with [] => d | x :: u' => lastlo (plo x) u' end.
Lemma shp_length u : forall d, length (shp d u) = length u.
Proof. induction u as [|x u IH]; intro d; [reflexivity|]. cbn [shp length]. rewrite IH. reflexivity. Qed.
Lemma shp_NF u : forall d, NF (shp d u).
Proof.
  induction u as [|x u IH]; intro d; [constructor|]. cbn [shp]. constructor; [|apply IH].
  destruct d as [|d]; destruct (phi_ x); reflexivity.
Qed.
Lemma lastlo_le u : forall d, (d <= 1)%nat -> NF u -> (lastlo d u <= 1)%nat.
Proof.
  induction u as [|x u IH]; intros d Hd Hu; [exact Hd|]. inversion Hu as [|? ? Hx Hu']; subst. cbn [lastlo].
  apply IH; [|exact Hu']. destruct x; cbn in Hx; try discriminate; cbn; lia.
Qed.
Lemma shp_dg u : forall d, (d <= 1)%nat -> NF u -> d :: dg u = dg (shp d u) ++ [lastlo d u].
Proof.
  induction u as [|x u IH]; intros d Hd Hu; [reflexivity|]. inversion Hu as [|? ? Hx Hu']; subst.
  cbn [dg shp lastlo]. rewrite <- app_assoc.
  assert (Hl : (plo x <= 1)%nat) by (destruct x; cbn in Hx; try discriminate; cbn; lia).
  rewrite <- (IH (plo x) Hl Hu').
  destruct x; cbn in Hx; try discriminate; destruct d as [|[|d]]; try lia; reflexivity.
Qed.
Theorem Tv_shp u : forall d, (d <= 1)%nat -> NF u ->
  (2 * Tv (shp d u) + Tv u + 4 + 4 * N.of_nat (lastlo d u) = 4 * 4 ^ N.of_nat (length u) * (N.of_nat d + 1))%N.
Proof.
  induction u as [|x u IH]; intros d Hd Hu.
  - cbn [shp Tv lastlo length]. change (4 ^ N.of_nat 0)%N with 1%N. lia.
  - inversion Hu as [|? ? Hx Hu']; subst.
    assert (Hl : (plo x <= 1)%nat) by (destruct x; cbn in Hx; try discriminate; cbn; lia).
    specialize (IH (plo x) Hl Hu').
    cbn [shp Tv lastlo length]. rewrite shp_length.
    rewrite (Nat2N.inj_succ (length u)), N.pow_succ_r' in *.
    set (p := (4 ^ N.of_nat (length u))%N) in *.
    destruct x; cbn in Hx; try discriminate; destruct d as [|[|d]]; try lia;
      cbn [mkp phi_ plo tdg N.of_nat Pos.of_succ_nat] in *; lia.
Qed.
Definition wEof (hb : bool) (u : list ps) : list ps :=
  shp (hdd hb) u ++ [mkp (lastlo (hdd hb) u) 0; pD; pC; pD; pC; pDp].
Lemma hdd_le1 hb : (hdd hb <= 1)%nat.
Proof. destruct hb; cbn; lia. Qed.
Lemma wE_dg hb u : NF u -> (hdd hb :: dg u) ++ itLd = dg (wEof hb u) ++ [0].
Proof.
  intro Hu. unfold wEof, itLd. rewrite (shp_dg u (hdd hb) (hdd_le1 hb) Hu), dg_app, <- !app_assoc.
  f_equal. pose proof (lastlo_le u (hdd hb) (hdd_le1 hb) Hu) as Hl.
  destruct (lastlo (hdd hb) u) as [|[|k]]; try lia; reflexivity.
Qed.
Lemma wE_length hb u : length (wEof hb u) = (length u + 6)%nat.
Proof. unfold wEof. rewrite length_app, shp_length. reflexivity. Qed.
Theorem e17_ddj_iter hb u g l n rr : NF u -> okG (wEof hb u) -> (62 <= n)%N -> (4100 <= g)%N ->
  cfgR l (N.to_nat n) (reg hb (u ++ [pB; pDp; pB])) (tc t1 *> [S0]^^2 *> Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+
  cfgR l (N.to_nat (n + 9)%N) (enc (fst (phiFN (FE (length u + 6) tE) (idx (wEof hb u)))))
       (tc tE *> [S0]^^(N.to_nat (g - 4)%N) *> rr).
Proof.
  intros Hu Hok Hn Hg.
  rewrite (lpow_split 4%N g) by lia.
  pose proof (dd_sound _ _ l (N.to_nat n) ([S0]^^(N.to_nat (g - 4)%N) *> rr) (ddj_word hb u Hu)) as R1.
  eapply progress_evstep_trans; [exact R1|].
  assert (HU : Forall (fun d => (d <= 1)%nat) (hdd hb :: dg u)).
  { constructor; [apply hdd_le1|]. apply lin3e15_ucls.dg_le1'. exact Hu. }
  pose proof (lin3e17_cls.cit_run l (n + 3)%N (g - 4)%N (hdd hb :: dg u) rr ltac:(lia) ltac:(lia) HU) as R2.
  replace (3 + N.to_nat n)%nat with (N.to_nat (n + 3)%N) by lia.
  replace (n + 9)%N with (n + 3 + 6)%N by lia.
  eapply evstep_trans; [exact R2|].
  destruct (okG_blk _ Hok) as (_ & _ & Hb). rewrite wE_length in Hb.
  cbn [phiFN fst]. unfold phiEN. rewrite blkFast_eq, Hb.
  fold itLd. rewrite (wE_dg hb u Hu). apply evstep_refl.
Qed.
