From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3g_lang2 lin3k_phi lin3b1_jump lin3c3_marker.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Lemma enc_pair_app H w x : enc (2 :: H ++ dg (w ++ [x]) ++ [0]) = enc (2 :: H ++ dg w) ++ enc (pdig x ++ [0]).
Proof.
  rewrite dg_app. cbn [dg]. rewrite app_nil_r, <- enc_app. f_equal. cbn [app]. f_equal. rewrite <- !app_assoc. reflexivity.
Qed.
Lemma enc_pair_base H w : enc (2 :: H ++ dg w ++ [0]) = enc (2 :: H ++ dg w) ++ [T0].
Proof.
  change [T0] with (enc [0]). rewrite <- enc_app. f_equal. cbn [app]. f_equal. rewrite <- !app_assoc. reflexivity.
Qed.
Theorem t1_g0_pair H w l0 n r :
  cfgR l0 n (enc (2 :: H ++ dg w ++ [0])) (tc t1 *> [S0]^^0 *> mk6 *> r) =
  cfgR l0 n (enc (2 :: H ++ dg (w ++ [pC]) ++ [0])) (tc t1 *> r).
Proof.
  rewrite (mark_ident _ t1 0 [T0; T0] t1 l0 n r eq_refl). f_equal.
  rewrite enc_pair_app, enc_pair_base, <- app_assoc. reflexivity.
Qed.
Theorem t1_g2_pair H w W K : enc (2 :: H ++ dg w ++ [0]) = Tp :: T1 :: W -> sweepE [3] W = End K ->
  mcontact (enc (2 :: H ++ dg w ++ [0])) t1 2 = roundT (enc (2 :: H ++ dg (w ++ [pDp]) ++ [0])) t1.
Proof.
  intros HX Hs. rewrite HX, (mcontact_t1_g2 W K Hs). f_equal.
  rewrite enc_pair_app. cbn [pdig app enc dt repeat]. rewrite enc_pair_base in HX.
  change (Tp :: T1 :: W ++ [Tp; T1; T0]) with ((Tp :: T1 :: W) ++ [Tp; T1; T0]).
  rewrite <- HX, <- app_assoc. reflexivity.
Qed.
Lemma iterC_peel k X T Y T' c Z T'' u : roundT X T = Some (Y, T', c) -> iterC (S k) X T = Some (Z, T'', u) ->
  exists u', iterC k Y T' = Some (Z, T'', u') /\ u = c + u'.
Proof.
  intros HR H. cbn [iterC] in H. rewrite HR in H.
  destruct (iterC k Y T') as [[[Z' T3] u']|]; [|discriminate]. inversion H; subst. exists u'. auto.
Qed.
Lemma bodyA_enc D : bodyA (enc D) = true.
Proof.
  induction D as [|d D IH]; [reflexivity|]. cbn [enc]. destruct d as [|k]; cbn [dt].
  - cbn [app bodyA]. exact IH.
  - rewrite <- app_assoc. apply bodyA_rep. exact IH.
Qed.
Lemma sweepE_T0_aux n : forall W, length W <= n -> forall K K', bodyA W = true ->
  sweepE K (W ++ [T0]) = End K' -> exists K0, K' = 2 :: K0.
Proof.
  induction n as [|n IH]; intros W Hlen K K' HB H.
  - destruct W; [|cbn in Hlen; lia]. cbn in H. inversion H; subst. eexists; reflexivity.
  - destruct W as [|x W]; [cbn in H; inversion H; subst; eexists; reflexivity|].
    destruct x.
    + destruct W as [|y W]; [discriminate|].
      assert (HB' : bodyA W = true) by (apply (bodyA_tail y); exact HB).
      destruct y; cbn [sweepE app] in H.
      * destruct W as [|z W]; [discriminate|].
        destruct K as [|t K]; [discriminate|]. destruct (3 <=? t); [discriminate|].
        destruct (t =? 2); [|discriminate]. destruct K as [|s K]; [discriminate|].
        apply (IH (z :: W) ltac:(cbn in Hlen |- *; lia) _ _ HB' H).
      * apply (IH W ltac:(cbn in Hlen; lia) _ _ HB' H).
      * destruct K as [|t K]; [discriminate|]. destruct (3 <=? t); [discriminate|].
        destruct (t =? 2); [|discriminate]. destruct K as [|s K]; [discriminate|].
        apply (IH W ltac:(cbn in Hlen; lia) _ _ HB' H).
    + cbn [sweepE app] in H. apply (IH W ltac:(cbn in Hlen; lia) _ _ HB H).
    + cbn [sweepE app] in H. apply (IH W ltac:(cbn in Hlen; lia) _ _ HB H).
Qed.
Lemma end_top2 D K : sweepE [3] (enc (D ++ [0])) = End K -> exists K0, K = 2 :: K0.
Proof.
  rewrite enc_app. intro H. apply (sweepE_T0_aux (length (enc D)) (enc D) (le_n _) [3] K (bodyA_enc D) H).
Qed.
