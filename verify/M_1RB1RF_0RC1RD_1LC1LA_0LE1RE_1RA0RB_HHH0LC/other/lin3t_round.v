From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_rules.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
Definition CBr l L R r := ls l L {{B}}> rs R r.
Definition CHr l L R r := ls l L {{C}}> [1;0] *> rs R r.
Definition cfgR l0 n X r := CHr (base l0 n) [] X r.
Inductive tailT := tE | t1 | t11 | t011 | t0011.
Definition tc (T : tailT) : list Sym :=
  match T with tE => [] | t1 => [1] | t11 => [1;1] | t011 => [0;1;1] | t0011 => [0;0;1;1] end.
Lemma rs_tl0r X r : X <> [] -> nz X = true -> rs X r = 0 >> rs (tl0 X) r.
Proof. destruct X as [|[] X]; cbn; intros H1 H2; try congruence; reflexivity. Qed.
Lemma st_T0r l L R r : CBr l L (T0 :: R) r -[tm]->* CBr l (2 :: L) R r.
Proof. unfold CBr. cbn [rs rc]. apply (c_sw0 (ls l L) (rs R r)). Qed.
Lemma st_T1r l L R r : CBr l L (T1 :: R) r -[tm]->* CBr l (3 :: L) R r.
Proof. unfold CBr. cbn [rs rc]. apply (c_sw1 (ls l L) (rs R r)). Qed.
Lemma st_PT0r l L R r : CBr l L (Tp :: T0 :: R) r = CBr l L (T1 :: R) r.
Proof. reflexivity. Qed.
Lemma st_turnr l L m X r : X <> [] -> nz X = true ->
  CBr l ((3 + m) :: L) (Tp :: X) r -[tm]->* CHr l L (repeat Tp m ++ T1 :: tl0 X) r.
Proof.
  intros H0 H. unfold CBr, CHr. cbn [rs rc]. rewrite (rs_tl0r X r H0 H), rs_repP. cbn [rs rc].
  eapply evstep_trans.
  - apply (c_turn (ls l L <* [1]^^m) (rs (tl0 X) r)).
  - apply (desc m (ls l L) ([0;1;1;1] *> rs (tl0 X) r)).
Qed.
Lemma st_merger l L s X r : X <> [] -> nz X = true ->
  CBr l (2 :: s :: L) (Tp :: X) r -[tm]->* CBr l (3 :: S s :: L) (tl0 X) r.
Proof.
  intros H0 H. unfold CBr. cbn [rs rc]. rewrite (rs_tl0r X r H0 H).
  eapply evstep_trans.
  - apply (c_merge (ls l L <* [1]^^s) (rs (tl0 X) r)).
  - apply (c_sw1 (ls l L <* [1]^^s <* <[1;0]) (rs (tl0 X) r)).
Qed.
Lemma st_holer l L t R r : CHr l (t :: L) R r -[tm]->* CBr l (S t :: L) (Tp :: R) r.
Proof. unfold CHr, CBr. cbn [rs rc]. apply (c_hole (ls l L <* [1]^^t) (rs R r)). Qed.
Lemma st_gadgetr l0 n R r : cfgR l0 n (Tp :: T1 :: R) r -[tm]->+ CBr (base l0 (3 + n)) [3] R r.
Proof.
  apply evstep_progress.
  - unfold cfgR, CHr, CBr, base. cbn [rs rc ls].
    eapply evstep_trans.
    + apply (c_gadget (l0 <* [1]^^n) (rs R r)).
    + apply (c_sw1 (l0 <* [1]^^n <* <[1;1;1;0;0]) (rs R r)).
  - unfold cfgR, CHr, CBr. intro E. inversion E.
Qed.
Lemma st_turn_end l L m r : CBr l ((3 + m) :: L) [] ([0;0] *> r) -[tm]->* CHr l L (repeat Tp m ++ [T1]) r.
Proof.
  unfold CBr, CHr. cbn [rs]. rewrite rs_repP. cbn [rs rc].
  eapply evstep_trans.
  - apply (c_turn (ls l L <* [1]^^m) r).
  - apply (desc m (ls l L) ([0;1;1;1] *> r)).
Qed.
Lemma st_merge_end l L s r : CBr l (2 :: s :: L) [] ([0;0] *> r) -[tm]->* CBr l (3 :: S s :: L) [] r.
Proof.
  unfold CBr. cbn [rs].
  eapply evstep_trans.
  - apply (c_merge (ls l L <* [1]^^s) r).
  - apply (c_sw1 (ls l L <* [1]^^s <* <[1;0]) r).
Qed.
Lemma st_turn1 l L m r : CBr l ((3 + m) :: L) [] ([1;0;0] *> r) -[tm]->* CHr l L (repeat Tp m ++ [T1]) ([1] *> r).
Proof.
  unfold CBr, CHr. cbn [rs]. rewrite rs_repP. cbn [rs rc].
  eapply evstep_trans.
  - apply (c_turn1 (ls l L <* [1]^^m) r).
  - apply (desc m (ls l L) ([0;1;1;1;1] *> r)).
Qed.
Lemma st_merge1 l L s r : CBr l (2 :: s :: L) [] ([1;0;0] *> r) -[tm]->* CBr l (3 :: S s :: L) [] ([1] *> r).
Proof.
  unfold CBr. cbn [rs].
  eapply evstep_trans.
  - apply (c_merge1 (ls l L <* [1]^^s) r).
  - apply (c_sw1 (ls l L <* [1]^^s <* <[1;0]) ([1] *> r)).
Qed.
Lemma st_end11 l L r : CBr l L [] ([1;1;0;0;0;0] *> r) -[tm]->* CHr l L [Tp] ([0;1;1] *> r).
Proof. unfold CBr, CHr. cbn [rs rc]. apply (c_end11 (ls l L) r). Qed.
Lemma st_end011 l L r : CBr l L [] ([0;1;1;0;0;0;0] *> r) -[tm]->* CHr l L [Tp] ([0;0;1;1] *> r).
Proof. unfold CBr, CHr. cbn [rs rc]. apply (c_end011 (ls l L) r). Qed.
Inductive sres := Turn (K : list nat) (W : list rt) | End (K : list nat) | Fail.
Fixpoint sweepE (L : list nat) (R : list rt) {struct R} : sres :=
  match R with
  | T0 :: R' => sweepE (2 :: L) R'
  | T1 :: R' => sweepE (3 :: L) R'
  | Tp :: T0 :: R' => sweepE (3 :: L) R'
  | Tp :: T1 :: R' =>
      match L with
      | t :: L' => if 3 <=? t then Turn L' (repeat Tp (t - 3) ++ [T1; T0] ++ R')
                   else if t =? 2 then match L' with s :: L'' => sweepE (2 :: 3 :: S s :: L'') R' | [] => Fail end
                   else Fail
      | [] => Fail
      end
  | Tp :: Tp :: R' =>
      match L with
      | t :: L' => if 3 <=? t then Turn L' (repeat Tp (t - 3) ++ [T1] ++ R')
                   else if t =? 2 then match L' with s :: L'' => sweepE (3 :: S s :: L'') R' | [] => Fail end
                   else Fail
      | [] => Fail
      end
  | [Tp] => Fail
  | [] => End L
  end.
Definition endT (K : list nat) (T : tailT) : option (list nat * list rt * tailT * nat) :=
  match T with
  | t11 => Some (K, [Tp], t011, 4%nat)
  | t011 => Some (K, [Tp], t0011, 4%nat)
  | _ =>
    match K with
    | t :: K' =>
      if 3 <=? t then
        match T with t0011 => Some (K', repeat Tp (t - 3) ++ [T1], t11, 0%nat)
                   | _ => Some (K', repeat Tp (t - 3) ++ [T1], T, 2%nat) end
      else if t =? 2 then
        match K' with
        | s :: K'' => match T with t0011 => Some (3 :: S s :: K'', [Tp], t011, 4%nat)
                                 | _ => Some (S s :: K'', [T1], T, 4%nat) end
        | [] => None
        end
      else None
    | [] => None
    end
  end.
Definition roundT (X : list rt) (T : tailT) : option (list rt * tailT * nat) :=
  match X with
  | Tp :: T1 :: W =>
    match sweepE [3] W with
    | Turn K W' => match walk K W' with Some Y => Some (Y, T, 0%nat) | None => None end
    | End K => match endT K T with
               | Some (K', W', T', c) => match walk K' W' with Some Y => Some (Y, T', c) | None => None end
               | None => None
               end
    | Fail => None
    end
  | _ => None
  end.
Definition sPO (W : list rt) := exists W'', W = T1 :: W'' \/ W = Tp :: W''.
Lemma rep_sPO m W : sPO (repeat Tp m ++ T1 :: W).
Proof. destruct m; cbn; eexists; eauto. Qed.
Lemma sPO_ne W : sPO W -> W <> [].
Proof. intros [W'' [-> | ->]]; discriminate. Qed.
Lemma sPO_nz W : sPO W -> nz W = true.
Proof. intros [W'' [-> | ->]]; reflexivity. Qed.
Lemma walk_soundr K : forall W Y l r, walk K W = Some Y -> sPO W -> CHr l K W r -[tm]->* CHr l [] Y r.
Proof.
  induction K as [|t K IH]; intros W Y l r H HS; cbn [walk] in H.
  - inversion H; subst. apply evstep_refl.
  - destruct (2 <=? t) eqn:Ht; [|discriminate]. rewrite (sPO_nz W HS) in H. cbn in H.
    apply Nat.leb_le in Ht.
    eapply evstep_trans; [apply st_holer|].
    replace (S t) with (3 + (t - 2)) by lia.
    eapply evstep_trans; [apply st_turnr; [apply sPO_ne | apply sPO_nz]; exact HS|].
    apply IH; [exact H | apply rep_sPO].
Qed.
Lemma sweepE_sound_aux n : forall W, length W <= n -> forall K l r,
  (forall K' W', sweepE K W = Turn K' W' -> CBr l K W r -[tm]->* CHr l K' W' r /\ sPO W') /\
  (forall K', sweepE K W = End K' -> CBr l K W r -[tm]->* CBr l K' [] r).
Proof.
  induction n as [|n IH]; intros W Hlen K l r.
  - destruct W; [|cbn in Hlen; lia]. cbn [sweepE]. split; [intros K' W' H; discriminate | intros K' H; inversion H; subst; apply evstep_refl].
  - destruct W as [|x W].
    + cbn [sweepE]. split; [intros K' W' H; discriminate | intros K' H; inversion H; subst; apply evstep_refl].
    + assert (IHW : forall K, (forall K' W', sweepE K W = Turn K' W' -> CBr l K W r -[tm]->* CHr l K' W' r /\ sPO W') /\
                              (forall K', sweepE K W = End K' -> CBr l K W r -[tm]->* CBr l K' [] r))
        by (intro; apply IH; cbn in Hlen; lia).
      destruct x.
      * destruct W as [|y W]; [cbn [sweepE]; split; intros; discriminate|].
        assert (IHW2 : forall K, (forall K' W', sweepE K W = Turn K' W' -> CBr l K W r -[tm]->* CHr l K' W' r /\ sPO W') /\
                              (forall K', sweepE K W = End K' -> CBr l K W r -[tm]->* CBr l K' [] r))
          by (intro; apply IH; cbn in Hlen; lia).
        destruct y.
        --  cbn [sweepE]. destruct K as [|t K]; [split; intros; discriminate|].
           destruct (3 <=? t) eqn:H3.
           ++ apply Nat.leb_le in H3. split; [intros K' W' H' | intros K' H'; discriminate].
              inversion H'; subst. split; [|apply rep_sPO].
              replace t with (3 + (t - 3)) at 1 by lia.
              apply (st_turnr l K' (t - 3) (Tp :: W) r); [discriminate | reflexivity].
           ++ destruct (t =? 2) eqn:H2; [|split; intros; discriminate]. apply Nat.eqb_eq in H2; subst.
              destruct K as [|s K]; [split; intros; discriminate|].
              destruct (IHW2 (3 :: S s :: K)) as [IT IE]. split.
              ** intros K' W' H. destruct (IT K' W' H) as [IT1 IT2]. split; [|exact IT2].
                 eapply evstep_trans; [apply (st_merger l K s (Tp :: W) r); [discriminate | reflexivity]|]. exact IT1.
              ** intros K' H. eapply evstep_trans; [apply (st_merger l K s (Tp :: W) r); [discriminate | reflexivity]|]. apply IE; exact H.
        --  cbn [sweepE]. rewrite st_PT0r. destruct (IHW2 (3 :: K)) as [IT IE]. split.
           ++ intros K' W' H. destruct (IT K' W' H) as [IT1 IT2]. split; [|exact IT2].
              eapply evstep_trans; [apply st_T1r|]. exact IT1.
           ++ intros K' H. eapply evstep_trans; [apply st_T1r|]. apply IE; exact H.
        --  cbn [sweepE]. destruct K as [|t K]; [split; intros; discriminate|].
           destruct (3 <=? t) eqn:H3.
           ++ apply Nat.leb_le in H3. split; [intros K' W' H' | intros K' H'; discriminate].
              inversion H'; subst. split; [|apply rep_sPO].
              replace t with (3 + (t - 3)) at 1 by lia.
              apply (st_turnr l K' (t - 3) (T1 :: W) r); [discriminate | reflexivity].
           ++ destruct (t =? 2) eqn:H2; [|split; intros; discriminate]. apply Nat.eqb_eq in H2; subst.
              destruct K as [|s K]; [split; intros; discriminate|].
              destruct (IHW2 (2 :: 3 :: S s :: K)) as [IT IE].
              assert (Hm : CBr l (2 :: s :: K) (Tp :: T1 :: W) r -[tm]->* CBr l (2 :: 3 :: S s :: K) W r).
              { eapply evstep_trans; [apply (st_merger l K s (T1 :: W) r); [discriminate | reflexivity]|].
                cbn [tl0]. apply st_T0r. }
              split.
              ** intros K' W' H. destruct (IT K' W' H) as [IT1 IT2]. split; [|exact IT2].
                 eapply evstep_trans; [exact Hm|]. exact IT1.
              ** intros K' H. eapply evstep_trans; [exact Hm|]. apply IE; exact H.
      * cbn [sweepE]. destruct (IHW (2 :: K)) as [IT IE]. split.
        -- intros K' W' H. destruct (IT K' W' H) as [IT1 IT2]. split; [|exact IT2].
           eapply evstep_trans; [apply st_T0r|]. exact IT1.
        -- intros K' H. eapply evstep_trans; [apply st_T0r|]. apply IE; exact H.
      * cbn [sweepE]. destruct (IHW (3 :: K)) as [IT IE]. split.
        -- intros K' W' H. destruct (IT K' W' H) as [IT1 IT2]. split; [|exact IT2].
           eapply evstep_trans; [apply st_T1r|]. exact IT1.
        -- intros K' H. eapply evstep_trans; [apply st_T1r|]. apply IE; exact H.
Qed.
Lemma sweepE_turn W K K' W' l r : sweepE K W = Turn K' W' -> CBr l K W r -[tm]->* CHr l K' W' r /\ sPO W'.
Proof. apply (sweepE_sound_aux (length W) W (le_n _) K l r). Qed.
Lemma sweepE_end W K K' l r : sweepE K W = End K' -> CBr l K W r -[tm]->* CBr l K' [] r.
Proof. apply (sweepE_sound_aux (length W) W (le_n _) K l r). Qed.
Lemma endT_sound K T K' W' T' c l r : endT K T = Some (K', W', T', c) ->
  CBr l K [] (tc T *> [0]^^c *> r) -[tm]->* CHr l K' W' (tc T' *> r) /\ sPO W'.
Proof.
  intro H. destruct T; cbn [endT] in H.
  -  destruct K as [|t K]; [discriminate|]. destruct (3 <=? t) eqn:H3.
    + apply Nat.leb_le in H3. inversion H; subst. split; [|apply rep_sPO].
      change (tc tE *> [0]^^2 *> r) with ([0;0] *> r). change (tc tE *> r) with r.
      replace t with (3 + (t - 3)) at 1 by lia. apply st_turn_end.
    + destruct (t =? 2) eqn:H2; [|discriminate]. apply Nat.eqb_eq in H2; subst.
      destruct K as [|s K]; [discriminate|]. inversion H; subst. split; [|apply (rep_sPO 0)].
      change (tc tE *> [0]^^4 *> r) with ([0;0] *> [0;0] *> r). change (tc tE *> r) with r.
      eapply evstep_trans; [apply st_merge_end|]. apply (st_turn_end l (S s :: K) 0 r).
  -  destruct K as [|t K]; [discriminate|]. destruct (3 <=? t) eqn:H3.
    + apply Nat.leb_le in H3. inversion H; subst. split; [|apply rep_sPO].
      change (tc t1 *> [0]^^2 *> r) with ([1;0;0] *> r).
      replace t with (3 + (t - 3)) at 1 by lia. apply st_turn1.
    + destruct (t =? 2) eqn:H2; [|discriminate]. apply Nat.eqb_eq in H2; subst.
      destruct K as [|s K]; [discriminate|]. inversion H; subst. split; [|apply (rep_sPO 0)].
      change (tc t1 *> [0]^^4 *> r) with ([1;0;0] *> [0;0] *> r).
      eapply evstep_trans; [apply st_merge1|]. apply (st_turn1 l (S s :: K) 0 r).
  -  inversion H; subst. split; [|eexists; right; reflexivity].
    change (tc t11 *> [0]^^4 *> r) with ([1;1;0;0;0;0] *> r). apply st_end11.
  -  inversion H; subst. split; [|eexists; right; reflexivity].
    change (tc t011 *> [0]^^4 *> r) with ([0;1;1;0;0;0;0] *> r). apply st_end011.
  -  destruct K as [|t K]; [discriminate|]. destruct (3 <=? t) eqn:H3.
    + apply Nat.leb_le in H3. inversion H; subst. split; [|apply rep_sPO].
      change (tc t0011 *> [0]^^0 *> r) with ([0;0] *> [1;1] *> r).
      replace t with (3 + (t - 3)) at 1 by lia. apply st_turn_end.
    + destruct (t =? 2) eqn:H2; [|discriminate]. apply Nat.eqb_eq in H2; subst.
      destruct K as [|s K]; [discriminate|]. inversion H; subst. split; [|eexists; right; reflexivity].
      change (tc t0011 *> [0]^^4 *> r) with ([0;0] *> [1;1;0;0;0;0] *> r).
      eapply evstep_trans; [apply st_merge_end|]. apply st_end11.
Qed.
Theorem roundT_sound X T Y T' c l0 n r : roundT X T = Some (Y, T', c) ->
  cfgR l0 n X (tc T *> [0]^^c *> r) -[tm]->+ cfgR l0 (3 + n) Y (tc T' *> r).
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [roundT] in H; try discriminate.
  eapply progress_evstep_trans; [apply st_gadgetr|].
  destruct (sweepE [3] W) as [K W' | K |] eqn:Hs; [| |discriminate].
  - destruct (walk K W') as [Y'|] eqn:Hw; [|discriminate]. inversion H; subst.
    destruct (sweepE_turn W [3] K W' (base l0 (3 + n)) (tc T' *> [0]^^0 *> r) Hs) as [H1 H2].
    eapply evstep_trans; [exact H1|]. apply (walk_soundr _ _ _ _ _ Hw H2).
  - destruct (endT K T) as [[[[K' W'] T''] c']|] eqn:He; [|discriminate].
    destruct (walk K' W') as [Y'|] eqn:Hw; [|discriminate]. inversion H; subst.
    eapply evstep_trans; [apply (sweepE_end W [3] K _ _ Hs)|].
    destruct (endT_sound _ _ _ _ _ _ (base l0 (3 + n)) r He) as [H1 H2].
    eapply evstep_trans; [exact H1|]. apply (walk_soundr _ _ _ _ _ Hw H2).
Qed.
