From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3c2_coll.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Local Open Scope nat_scope.
Lemma inc_head_app X Y : X <> [] -> inc_head (X ++ Y) = inc_head X ++ Y.
Proof. destruct X; [congruence | reflexivity]. Qed.
Lemma addLast_ne' c D : D <> [] -> addLast c D <> [].
Proof.
  intro HD. destruct D as [|d D] using rev_ind; [congruence|].
  rewrite addLast_snoc. intro Hn. apply app_eq_nil in Hn. destruct Hn; discriminate.
Qed.
Theorem dsweep_dig H w T : H <> [] -> Forall (fun x => x <= 1) H -> T = tE \/ T = t1 ->
  dsweep (enc (H ++ dg w ++ [0])) T =
  let '(w', c, e) := rnd w in Some (enc (inc_head (addLast c H) ++ dg w' ++ [0]), T, if e then 4 else 0).
Proof.
  intros HH0 HH HT. unfold dsweep. rewrite !enc_app.
  change (sweepE [] (enc H ++ enc (dg w) ++ enc [0])) with (sweepE (stk []) (enc H ++ enc (dg w) ++ enc [0])).
  rewrite sw01 by exact HH. cbn [app].
  assert (HV : forall c, addLast c H <> []) by (intro c; apply addLast_ne'; exact HH0).
  destruct (bfree_or_split w) as [Hb | (u & v & -> & Hu)].
  -
    pose proof (rndc_carry w Hb) as Hc. unfold rnd.
    rewrite (sw_pairs w H _) by (exact HH0 || exact Hb).
    destruct (rndc false w) as [[w1 c1] e1]. destruct (rndc true w) as [[w2 c2] e2].
    destruct Hc as [-> Hc].
    set (V := addLast c1 H ++ dg w1).
    assert (HVn : V <> []) by (unfold V; intro Hn; apply app_eq_nil in Hn; destruct Hn as [Hn _]; exact (HV c1 Hn)).
    cbn [enc dt sweepE].
    destruct (exists_last HVn) as [V' [v0 HV0]].
    assert (HV1 : V' ++ [S v0] = addLast c2 H ++ dg w2)
      by (rewrite <- Hc; fold V; rewrite HV0, addLast_snoc; reflexivity).
    rewrite HV0, stk_snoc.
    assert (HE : endT (2 :: (v0 + 2) :: stk V') T = Some (stk (V' ++ [S v0]), [T1], T, 4)).
    { rewrite stk_snoc. destruct HT as [-> | ->]; cbn [endT]; replace (S (v0 + 2)) with (S v0 + 2) by lia; reflexivity. }
    rewrite app_nil_r. cbn [sweepE]. rewrite HE.
    rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate).
    cbn [tl0]. rewrite HV1, inc_head_app by exact (HV c2). rewrite !enc_app. cbn [enc dt]. rewrite <- !app_assoc.
    reflexivity.
  -
    unfold rnd. rewrite rndc_split by exact Hu.
    rewrite dg_app, enc_app, <- app_assoc.
    rewrite (sw_pairs u H _) by (exact HH0 || exact Hu).
    destruct (rndc false u) as [[u1 c1] e1].
    set (V := addLast c1 H ++ dg u1).
    assert (HVn : V <> []) by (unfold V; intro Hn; apply app_eq_nil in Hn; destruct Hn as [Hn _]; exact (HV c1 Hn)).
    cbn [dg pdig enc dt repeat app sweepE].
    replace (3 <=? 3) with true by reflexivity. cbn [Nat.sub repeat app].
    rewrite walk_stk by (try exact HVn; reflexivity).
    cbn [tl0]. f_equal. f_equal. f_equal.
    unfold V. rewrite inc_head_app by exact (HV c1). rewrite dg_app, !enc_app. cbn [dg pdig enc dt app repeat].
    rewrite ?enc_app. cbn [enc dt app repeat]. rewrite <- !app_assoc. cbn [app]. reflexivity.
Qed.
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
