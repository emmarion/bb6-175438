From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3r_count lin3t_round.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
Definition vd (T : tailT) : list rt :=
  match T with t11 => [T0; T1] | t011 => [T0; T0] | t0011 => [T1; T0] | _ => [] end.
Definition pT (T : tailT) : Z * Z := qf (vd T) (0%Z, 1%Z).
Definition QT (X : list rt) (T : tailT) : Z * Z := qf X (pT T).
Definition VBp p K W := qf (Tp :: dec K ++ W) p.
Definition VHp p K W := qf (Tp :: dec K ++ tl0 W) p.
Lemma VBp_T0 p K W : VBp p (2 :: K) W = VBp p K (T0 :: W).
Proof. unfold VBp. cbn [dec Dt Nat.eqb]. rewrite <- app_assoc. reflexivity. Qed.
Lemma VBp_T1 p K W : VBp p (3 :: K) W = VBp p K (T1 :: W).
Proof. unfold VBp. cbn [dec Dt Nat.eqb]. rewrite <- app_assoc. reflexivity. Qed.
Lemma VBp_PZ p K W : VBp p (3 :: K) W = VBp p K (Tp :: T0 :: W).
Proof.
  rewrite VBp_T1. unfold VBp.
  change (Tp :: dec K ++ T1 :: W) with ((Tp :: dec K) ++ [T1] ++ W).
  change (Tp :: dec K ++ Tp :: T0 :: W) with ((Tp :: dec K) ++ [Tp; T0] ++ W).
  rewrite (loc _ _ _ _ _ _ r_PZ). unfold shiftq. rewrite Z.add_0_r. destruct (qf _ _); reflexivity.
Qed.
Lemma Vp_turn3 p K W : VHp p K (T1 :: T0 :: W) = shiftq (-3) (VBp p (3 :: K) (Tp :: T1 :: W)).
Proof.
  unfold VHp, VBp. lhs ((Tp :: dec K) ++ [T0;T0] ++ W); [|lnorm]. rhs ((Tp :: dec K) ++ [T1;Tp;T1] ++ W); [|lnorm].
  apply loc, r_turn3.
Qed.
Lemma Vp_turn4 p k K W : VHp p K (repeat Tp (S k) ++ [T1; T0] ++ W) = shiftq (-3) (VBp p ((4 + k) :: K) (Tp :: T1 :: W)).
Proof.
  unfold VHp, VBp. lhs ((Tp :: dec K ++ repeat Tp k) ++ [T1;T0] ++ W); [|lnorm].
  rhs ((Tp :: dec K ++ repeat Tp k) ++ [Tp;T1;Tp;T1] ++ W); [|lnorm].
  apply loc, r_turn4.
Qed.
Lemma Vp_turn3p p K W : VHp p K (T1 :: W) = shiftq (-3) (VBp p (3 :: K) (Tp :: Tp :: W)).
Proof.
  unfold VHp, VBp. lhs ((Tp :: dec K) ++ [T0] ++ W); [|lnorm]. rhs ((Tp :: dec K) ++ [T1;Tp;Tp] ++ W); [|lnorm].
  apply loc, r_turn3p.
Qed.
Lemma Vp_turn4p p k K W : VHp p K (repeat Tp (S k) ++ [T1] ++ W) = shiftq (-3) (VBp p ((4 + k) :: K) (Tp :: Tp :: W)).
Proof.
  unfold VHp, VBp. lhs ((Tp :: dec K ++ repeat Tp k) ++ [T1] ++ W); [|lnorm].
  rhs ((Tp :: dec K ++ repeat Tp k) ++ [Tp;T1;Tp;Tp] ++ W); [|lnorm].
  apply loc, r_turn4p.
Qed.
Lemma Vp_merge2 p K W : VBp p (2 :: 3 :: 3 :: K) W = shiftq 0 (VBp p (2 :: 2 :: K) (Tp :: T1 :: W)).
Proof.
  unfold VBp. lhs ((Tp :: dec K) ++ [T1;T1;T0] ++ W); [|lnorm]. rhs ((Tp :: dec K) ++ [T0;T0;Tp;T1] ++ W); [|lnorm].
  apply loc, r_merge2.
Qed.
Lemma Vp_merge3 p k K W : VBp p (2 :: 3 :: (4 + k) :: K) W = shiftq 0 (VBp p (2 :: (3 + k) :: K) (Tp :: T1 :: W)).
Proof.
  unfold VBp. lhs ((Tp :: dec K ++ repeat Tp k) ++ [Tp;T1;T1;T0] ++ W); [|lnorm].
  rhs ((Tp :: dec K ++ repeat Tp k) ++ [T1;T0;Tp;T1] ++ W); [|lnorm].
  apply loc, r_merge3.
Qed.
Lemma Vp_merge2p p K W : VBp p (3 :: 3 :: K) W = shiftq 0 (VBp p (2 :: 2 :: K) (Tp :: Tp :: W)).
Proof.
  unfold VBp. lhs ((Tp :: dec K) ++ [T1;T1] ++ W); [|lnorm]. rhs ((Tp :: dec K) ++ [T0;T0;Tp;Tp] ++ W); [|lnorm].
  apply loc, r_merge2p.
Qed.
Lemma Vp_merge3p p k K W : VBp p (3 :: (4 + k) :: K) W = shiftq 0 (VBp p (2 :: (3 + k) :: K) (Tp :: Tp :: W)).
Proof.
  unfold VBp. lhs ((Tp :: dec K ++ repeat Tp k) ++ [Tp;T1;T1] ++ W); [|lnorm].
  rhs ((Tp :: dec K ++ repeat Tp k) ++ [T1;T0;Tp;Tp] ++ W); [|lnorm].
  apply loc, r_merge3p.
Qed.
Lemma sweepE_q_aux p n : forall W, length W <= n -> forall K, Forall (le 2) K ->
  (forall K' W', sweepE K W = Turn K' W' -> VHp p K' W' = shiftq (-3) (VBp p K W)) /\
  (forall K', sweepE K W = End K' -> VBp p K' [] = VBp p K W /\ Forall (le 2) K').
Proof.
  induction n as [|n IH]; intros W Hlen K HF.
  - destruct W; [|cbn in Hlen; lia]. cbn [sweepE].
    split; [intros K' W' H; discriminate | intros K' H; inversion H; subst; auto].
  - destruct W as [|x W].
    + cbn [sweepE]. split; [intros K' W' H; discriminate | intros K' H; inversion H; subst; auto].
    + assert (IHW : forall K, Forall (le 2) K ->
        (forall K' W', sweepE K W = Turn K' W' -> VHp p K' W' = shiftq (-3) (VBp p K W)) /\
        (forall K', sweepE K W = End K' -> VBp p K' [] = VBp p K W /\ Forall (le 2) K'))
        by (intro; apply IH; cbn in Hlen; lia).
      destruct x.
      * destruct W as [|y W]; [cbn [sweepE]; split; intros; discriminate|].
        assert (IHW2 : forall K, Forall (le 2) K ->
          (forall K' W', sweepE K W = Turn K' W' -> VHp p K' W' = shiftq (-3) (VBp p K W)) /\
          (forall K', sweepE K W = End K' -> VBp p K' [] = VBp p K W /\ Forall (le 2) K'))
          by (intro; apply IH; cbn in Hlen; lia).
        destruct y.
        --  cbn [sweepE]. destruct K as [|t K]; [split; intros; discriminate|].
           inversion HF as [|? ? Ht HF']; subst.
           destruct (tcases t Ht) as [-> | [-> | [k ->]]].
           ++ cbn [Nat.leb Nat.eqb]. destruct K as [|s K]; [split; intros; discriminate|]. inversion HF'; subst.
              destruct (scases s ltac:(assumption)) as [-> | [k ->]].
              ** destruct (IHW2 (3 :: 3 :: K)) as [IT IE]; [repeat (apply Forall_cons; [lia|]); auto|].
                 rewrite <- (shift0 (VBp p (2 :: 2 :: K) (Tp :: Tp :: W))), <- Vp_merge2p.
                 split; [exact IT | exact IE].
              ** change (S (3 + k)) with (4 + k).
                 destruct (IHW2 (3 :: (4 + k) :: K)) as [IT IE]; [repeat (apply Forall_cons; [lia|]); auto|].
                 rewrite <- (shift0 (VBp p (2 :: (3 + k) :: K) (Tp :: Tp :: W))), <- Vp_merge3p.
                 split; [exact IT | exact IE].
           ++ cbn [Nat.leb Nat.eqb Nat.sub repeat app]. split; [intros K' W' H; inversion H; subst; apply Vp_turn3p | intros; discriminate].
           ++ rewrite leb3, sub43. split; [intros K' W' H; inversion H; subst; apply Vp_turn4p | intros; discriminate].
        --  cbn [sweepE]. rewrite <- VBp_PZ. apply IHW2. constructor; [lia | exact HF].
        --  cbn [sweepE]. destruct K as [|t K]; [split; intros; discriminate|].
           inversion HF as [|? ? Ht HF']; subst.
           destruct (tcases t Ht) as [-> | [-> | [k ->]]].
           ++ cbn [Nat.leb Nat.eqb]. destruct K as [|s K]; [split; intros; discriminate|]. inversion HF'; subst.
              destruct (scases s ltac:(assumption)) as [-> | [k ->]].
              ** destruct (IHW2 (2 :: 3 :: 3 :: K)) as [IT IE]; [repeat (apply Forall_cons; [lia|]); auto|].
                 rewrite <- (shift0 (VBp p (2 :: 2 :: K) (Tp :: T1 :: W))), <- Vp_merge2.
                 split; [exact IT | exact IE].
              ** change (S (3 + k)) with (4 + k).
                 destruct (IHW2 (2 :: 3 :: (4 + k) :: K)) as [IT IE]; [repeat (apply Forall_cons; [lia|]); auto|].
                 rewrite <- (shift0 (VBp p (2 :: (3 + k) :: K) (Tp :: T1 :: W))), <- Vp_merge3.
                 split; [exact IT | exact IE].
           ++ cbn [Nat.leb Nat.eqb Nat.sub repeat app]. split; [intros K' W' H; inversion H; subst; apply Vp_turn3 | intros; discriminate].
           ++ rewrite leb3, sub43. split; [intros K' W' H; inversion H; subst; apply Vp_turn4 | intros; discriminate].
      * cbn [sweepE]. rewrite <- VBp_T0. apply IHW. constructor; [lia | exact HF].
      * cbn [sweepE]. rewrite <- VBp_T1. apply IHW. constructor; [lia | exact HF].
Qed.
Lemma sweepE_q_turn p W K K' W' : Forall (le 2) K -> sweepE K W = Turn K' W' -> VHp p K' W' = shiftq (-3) (VBp p K W).
Proof. intros HF H. apply (sweepE_q_aux p (length W) W (le_n _) K HF). exact H. Qed.
Lemma sweepE_q_end p W K K' : Forall (le 2) K -> sweepE K W = End K' -> VBp p K' [] = VBp p K W /\ Forall (le 2) K'.
Proof. intros HF H. apply (sweepE_q_aux p (length W) W (le_n _) K HF). exact H. Qed.
Lemma qf_ctx C A B pA pB d : qf A pA = shiftq d (qf B pB) -> qf (C ++ A) pA = shiftq d (qf (C ++ B) pB).
Proof. intro H. rewrite !qf_app, H. apply qf_shift. Qed.
Ltac qend := apply qf_ctx; unfold shiftq, qf; cbn [fold_right qstep fst snd vd]; f_equal; ring.
Lemma endT_q K T K' W' T' c : Forall (le 2) K -> endT K T = Some (K', W', T', c) ->
  VHp (pT T') K' W' = shiftq (-3) (VBp (pT T) K []).
Proof.
  intros HF H. unfold pT, VHp, VBp. destruct T; cbn [endT] in H.
  - destruct K as [|t K]; [discriminate|]. inversion HF as [|? ? Ht HF']; subst.
    destruct (tcases t Ht) as [-> | [-> | [k ->]]].
    + cbn in H. destruct K as [|s K]; [discriminate|]. inversion H; subst. inversion HF'; subst.
      destruct (scases s ltac:(assumption)) as [-> | [k ->]].
      * lhs ((Tp :: dec K) ++ [T1;T0]); [|lnorm]. rhs ((Tp :: dec K) ++ [T0;T0]); [|lnorm]. qend.
      * change (S (3 + k)) with (4 + k). lhs ((Tp :: dec K ++ repeat Tp k) ++ [Tp;T1;T0]); [|lnorm].
        rhs ((Tp :: dec K ++ repeat Tp k) ++ [T1;T0]); [|lnorm]. qend.
    + cbn in H. inversion H; subst.
      lhs ((Tp :: dec K') ++ [T0]); [|lnorm]. rhs ((Tp :: dec K') ++ [T1]); [|lnorm]. qend.
    + rewrite leb3, sub43 in H. inversion H; subst.
      lhs ((Tp :: dec K' ++ repeat Tp k) ++ [T1]); [|lnorm].
      rhs ((Tp :: dec K' ++ repeat Tp k) ++ [Tp;T1]); [|lnorm]. qend.
  - destruct K as [|t K]; [discriminate|]. inversion HF as [|? ? Ht HF']; subst.
    destruct (tcases t Ht) as [-> | [-> | [k ->]]].
    + cbn in H. destruct K as [|s K]; [discriminate|]. inversion H; subst. inversion HF'; subst.
      destruct (scases s ltac:(assumption)) as [-> | [k ->]].
      * lhs ((Tp :: dec K) ++ [T1;T0]); [|lnorm]. rhs ((Tp :: dec K) ++ [T0;T0]); [|lnorm]. qend.
      * change (S (3 + k)) with (4 + k). lhs ((Tp :: dec K ++ repeat Tp k) ++ [Tp;T1;T0]); [|lnorm].
        rhs ((Tp :: dec K ++ repeat Tp k) ++ [T1;T0]); [|lnorm]. qend.
    + cbn in H. inversion H; subst.
      lhs ((Tp :: dec K') ++ [T0]); [|lnorm]. rhs ((Tp :: dec K') ++ [T1]); [|lnorm]. qend.
    + rewrite leb3, sub43 in H. inversion H; subst.
      lhs ((Tp :: dec K' ++ repeat Tp k) ++ [T1]); [|lnorm].
      rhs ((Tp :: dec K' ++ repeat Tp k) ++ [Tp;T1]); [|lnorm]. qend.
  - inversion H; subst. lhs ((Tp :: dec K') ++ []); [|lnorm]. rhs ((Tp :: dec K') ++ []); [|lnorm]. qend.
  - inversion H; subst. lhs ((Tp :: dec K') ++ []); [|lnorm]. rhs ((Tp :: dec K') ++ []); [|lnorm]. qend.
  - destruct K as [|t K]; [discriminate|]. inversion HF as [|? ? Ht HF']; subst.
    destruct (tcases t Ht) as [-> | [-> | [k ->]]].
    + cbn in H. destruct K as [|s K]; [discriminate|]. inversion H; subst. inversion HF'; subst.
      destruct (scases s ltac:(assumption)) as [-> | [k ->]].
      * lhs ((Tp :: dec K) ++ [T1;T1]); [|lnorm]. rhs ((Tp :: dec K) ++ [T0;T0]); [|lnorm]. qend.
      * change (S (3 + k)) with (4 + k). lhs ((Tp :: dec K ++ repeat Tp k) ++ [Tp;T1;T1]); [|lnorm].
        rhs ((Tp :: dec K ++ repeat Tp k) ++ [T1;T0]); [|lnorm]. qend.
    + cbn in H. inversion H; subst.
      lhs ((Tp :: dec K') ++ [T0]); [|lnorm]. rhs ((Tp :: dec K') ++ [T1]); [|lnorm]. qend.
    + rewrite leb3, sub43 in H. inversion H; subst.
      lhs ((Tp :: dec K' ++ repeat Tp k) ++ [T1]); [|lnorm].
      rhs ((Tp :: dec K' ++ repeat Tp k) ++ [Tp;T1]); [|lnorm]. qend.
Qed.
Lemma walk_qp p K : forall W Y, walk K W = Some Y -> sPO W -> qf Y p = VHp p K W.
Proof.
  induction K as [|t K IH]; intros W Y H HS; cbn [walk] in H.
  - inversion H; subst. unfold VHp. destruct HS as [W'' [-> | ->]]; [|reflexivity].
    cbn [dec app tl0].
    change (T1 :: W'') with ([] ++ [T1] ++ W''). change (Tp :: T0 :: W'') with ([] ++ [Tp; T0] ++ W'').
    rewrite (loc [] _ _ _ _ _ r_PZ), shift0. reflexivity.
  - destruct (2 <=? t) eqn:Ht; [|discriminate]. rewrite (sPO_nz W HS) in H. cbn in H.
    apply Nat.leb_le in Ht.
    rewrite (IH _ _ H (rep_sPO _ _)). unfold VHp. rewrite tl0_wstep by exact Ht.
    rewrite dec_cons, <- app_assoc. reflexivity.
Qed.
Theorem roundT_q X T Y T' c : roundT X T = Some (Y, T', c) -> QT Y T' = shiftq (-3) (QT X T).
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [roundT] in H; try discriminate.
  assert (HF : Forall (le 2) [3]) by (repeat constructor).
  change (QT (Tp :: T1 :: W) T) with (VBp (pT T) [3] W).
  destruct (sweepE [3] W) as [K W' | K |] eqn:Hs; [| |discriminate].
  - destruct (walk K W') as [Y'|] eqn:Hw; [|discriminate]. inversion H; subst.
    unfold QT. rewrite (walk_qp _ _ _ _ Hw).
    + apply (sweepE_q_turn _ _ _ _ _ HF Hs).
    + destruct (sweepE_turn W [3] K W' 0inf 0inf Hs) as [_ HS]. exact HS.
  - destruct (endT K T) as [[[[K' W'] T''] c']|] eqn:He; [|discriminate].
    destruct (walk K' W') as [Y'|] eqn:Hw; [|discriminate]. inversion H; subst.
    destruct (sweepE_q_end (pT T) _ _ _ HF Hs) as [HV HFK].
    unfold QT. rewrite (walk_qp _ _ _ _ Hw).
    + rewrite <- HV. apply (endT_q _ _ _ _ _ _ HFK He).
    + destruct (endT_sound _ _ _ _ _ _ 0inf 0inf He) as [_ HS]. exact HS.
Qed.
