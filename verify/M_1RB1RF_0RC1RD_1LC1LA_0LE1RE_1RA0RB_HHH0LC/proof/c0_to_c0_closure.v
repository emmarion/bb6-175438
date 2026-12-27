(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3r_round.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3r_count.
Import lin3r_round.
Local Open Scope Z_scope.
Definition qstep (x : rt) (p : Z * Z) : Z * Z :=
  let '(q, e) := p in
  match x with Tp => (q + 1 - e, e) | T0 => (q, -2 * e) | T1 => (q + 1 + 2 * e, -2 * e) end.
Definition qf (X : list rt) (p : Z * Z) : Z * Z := fold_right qstep p X.
Definition q3 (X : list rt) : Z * Z := qf X (0, 1).
Definition shiftq (d : Z) (p : Z * Z) : Z * Z := (fst p + d, snd p).
Lemma qf_app A B p : qf (A ++ B) p = qf A (qf B p).
Proof. apply fold_right_app. Qed.
Lemma qstep_shift x d p : qstep x (shiftq d p) = shiftq d (qstep x p).
Proof. destruct p as [q e]; destruct x; unfold shiftq; cbn [qstep fst snd]; f_equal; ring. Qed.
Lemma qf_shift C d p : qf C (shiftq d p) = shiftq d (qf C p).
Proof.
  induction C as [|x C IH]; [reflexivity|].
  change (qstep x (qf C (shiftq d p)) = shiftq d (qstep x (qf C p))).
  rewrite IH. apply qstep_shift.
Qed.
Definition rel (A B : list rt) (d : Z) := forall q e, qf A (q, e) = shiftq d (qf B (q, e)).
Lemma loc C A B E d p : rel A B d -> qf (C ++ A ++ E) p = shiftq d (qf (C ++ B ++ E) p).
Proof.
  intro H. rewrite !qf_app. destruct (qf E p) as [q e]. rewrite H. apply qf_shift.
Qed.
Ltac relt := intros q e; unfold shiftq, qf; cbn [fold_right qstep fst snd]; f_equal; ring.
Lemma r_PZ : rel [Tp; T0] [T1] 0.                           Proof. relt. Qed.
Lemma r_turn3 : rel [T0; T0] [T1; Tp; T1] (-3).             Proof. relt. Qed.
Lemma r_turn4 : rel [T1; T0] [Tp; T1; Tp; T1] (-3).         Proof. relt. Qed.
Lemma r_turn3p : rel [T0] [T1; Tp; Tp] (-3).                Proof. relt. Qed.
Lemma r_turn4p : rel [T1] [Tp; T1; Tp; Tp] (-3).            Proof. relt. Qed.
Lemma r_merge2 : rel [T1; T1; T0] [T0; T0; Tp; T1] 0.       Proof. relt. Qed.
Lemma r_merge3 : rel [Tp; T1; T1; T0] [T1; T0; Tp; T1] 0.   Proof. relt. Qed.
Lemma r_merge2p : rel [T1; T1] [T0; T0; Tp; Tp] 0.          Proof. relt. Qed.
Lemma r_merge3p : rel [Tp; T1; T1] [T1; T0; Tp; Tp] 0.      Proof. relt. Qed.
Local Open Scope nat_scope.
Definition Dt (t : nat) : list rt := if t =? 2 then [T0] else repeat Tp (t - 3) ++ [T1].
Fixpoint dec (K : list nat) : list rt := match K with [] => [] | t :: K' => dec K' ++ Dt t end.
Lemma tcases t : 2 <= t -> t = 2 \/ t = 3 \/ exists k, t = 4 + k.
Proof. intro H. destruct t as [|[|[|[|k]]]]; try lia; auto. right; right; exists k; lia. Qed.
Lemma rep_snoc k : Tp :: repeat Tp k = repeat Tp k ++ [Tp].
Proof. induction k as [|k IH]; [reflexivity|]. cbn. f_equal. exact IH. Qed.
Lemma Dt3k k : Dt (3 + k) = repeat Tp k ++ [T1].
Proof.
  unfold Dt. replace (3 + k =? 2) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (3 + k - 3) with k by lia. reflexivity.
Qed.
Lemma Dt4k k : Dt (4 + k) = repeat Tp k ++ [Tp; T1].
Proof.
  unfold Dt. replace (4 + k =? 2) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (4 + k - 3) with (S k) by lia. cbn [repeat].
  rewrite rep_snoc, <- app_assoc. reflexivity.
Qed.
Lemma dec_cons t K : dec (t :: K) = dec K ++ Dt t.
Proof. reflexivity. Qed.
Ltac lhs X := match goal with |- qf ?A _ = _ => replace A with X end.
Ltac rhs X := match goal with |- _ = shiftq _ (qf ?A _) => replace A with X end.
Ltac lnorm := repeat (rewrite dec_cons || rewrite Dt3k || rewrite Dt4k); cbn [tl0 repeat app Dt Nat.eqb];
  repeat rewrite <- app_assoc; cbn [app]; try reflexivity.
Lemma shift0 x : shiftq 0 x = x.
Proof. destruct x; unfold shiftq; cbn; rewrite Z.add_0_r; reflexivity. Qed.
Lemma scases s : 2 <= s -> s = 2 \/ exists k, s = 3 + k.
Proof. intro H. destruct (Nat.eq_dec s 2) as [->|]; [auto|]. right. exists (s - 3). lia. Qed.
Lemma leb3 k : (3 <=? 4 + k) = true.  Proof. apply Nat.leb_le; lia. Qed.
Lemma sub43 k : 4 + k - 3 = S k.      Proof. lia. Qed.
Definition startsPO (W : list rt) := exists W'', W = T1 :: W'' \/ W = Tp :: W''.
Lemma rep_starts m W : startsPO (repeat Tp m ++ T1 :: W).
Proof. destruct m; cbn; eexists; eauto. Qed.
Lemma tl0_wstep t W : 2 <= t -> tl0 (wstep t W) = Dt t ++ tl0 W.
Proof.
  intro H. unfold wstep. destruct (scases t H) as [-> | [k ->]].
  - reflexivity.
  - rewrite Dt3k. replace (3 + k - 2) with (S k) by lia. cbn [repeat app tl0]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma nz_starts W : startsPO W -> nz W = true.
Proof. intros [W'' [-> | ->]]; reflexivity. Qed.
Lemma dec_app K1 K2 : dec (K1 ++ K2) = dec K2 ++ dec K1.
Proof.
  induction K1 as [|t K1 IH]; cbn [app dec]; [rewrite app_nil_r; reflexivity|].
  rewrite IH, app_assoc. reflexivity.
Qed.
Lemma walk_exact Kt b : forall W, Forall (le 2) Kt -> 3 <= b -> startsPO W ->
  walk (Kt ++ [b]) W = Some (Tp :: dec (Kt ++ [b]) ++ tl0 W).
Proof.
  induction Kt as [|t Kt IH]; intros W HF Hb HS; cbn [app walk].
  - rewrite (nz_starts W HS). replace (2 <=? b) with true by (symmetry; apply Nat.leb_le; lia).
    cbn [andb walk dec app]. unfold wstep. destruct (scases b ltac:(lia)) as [-> | [k ->]]; [lia|].
    rewrite Dt3k. replace (3 + k - 2) with (S k) by lia. cbn [repeat app]. rewrite <- app_assoc. reflexivity.
  - inversion HF as [|? ? Ht HF']; subst. rewrite (nz_starts W HS).
    replace (2 <=? t) with true by (symmetry; apply Nat.leb_le; lia). cbn [andb].
    rewrite (IH (wstep t W) HF' Hb (rep_starts (t - 2) (tl0 W))), tl0_wstep by exact Ht.
    cbn [app dec]. rewrite <- app_assoc. reflexivity.
Qed.
End lin3r_count.

Module lin3t_rules.
Import lin3r_rules String.
Lemma c_turn1 : forall l r, l <* <[1;1;1;0] {{B}}> [1;0;0] *> r -[tm]->* l {{C}}> [1;0;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_merge1 : forall l r, l <* <[0;1;1;0] {{B}}> [1;0;0] *> r -[tm]->* l <* <[1;0] {{B}}> [0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_end11 : forall l r, l {{B}}> [1;1;0;0;0;0] *> r -[tm]->* l {{C}}> [1;0;0;0;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_end011 : forall l r, l {{B}}> [0;1;1;0;0;0;0] *> r -[tm]->* l {{C}}> [1;0;0;0;0;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
End lin3t_rules.

Module lin3t_round.
Import lin3r_rules lin3r_round lin3t_rules.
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
End lin3t_round.

Module lin3t_count.
Import lin3r_round lin3r_count lin3t_round.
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
End lin3t_count.

Module lin3c0_closure.
Import lin3r_round lin3t_round.
Inductive obj := Obj (a : nat) (V : list rt) (T : tailT).
Fixpoint objR (os : list (nat * obj)) : side :=
  match os with
  | [] => 0inf
  | (g, Obj a V T) :: os' => [0]^^g *> [1]^^a *> rs V (tc T *> objR os')
  end.
Definition NBOT := 400.
Definition LEMIN := 600.
Definition Mst (K : list nat) (n : nat) (X : list rt) (T : tailT) (os : list (nat * obj)) : Q * tape :=
  cfgR (ls 0inf K) n X (tc T *> objR os).
End lin3c0_closure.
