(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List ZArith Lia.
From BusyCoq Require Helper TM.
From L3 Require lin3r_round.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s_frame.
Import lin3r_rules lin3r_round.
Definition CBr l L R r := ls l L {{B}}> rs R r.
Definition CHr l L R r := ls l L {{C}}> [1;0] *> rs R r.
Definition cfgr l0 n X r := CHr (base l0 n) [] X r.
Lemma rs_tl0r X r : nz X = true -> X <> [] -> rs X r = 0 >> rs (tl0 X) r.
Proof. destruct X as [|[] X]; cbn; intros H1 H2; try discriminate; try reflexivity. congruence. Qed.
Lemma str_T0 l L R r : CBr l L (T0 :: R) r -[tm]->* CBr l (2 :: L) R r.
Proof. unfold CBr. cbn [rs rc]. apply (c_sw0 (ls l L) (rs R r)). Qed.
Lemma str_T1 l L R r : CBr l L (T1 :: R) r -[tm]->* CBr l (3 :: L) R r.
Proof. unfold CBr. cbn [rs rc]. apply (c_sw1 (ls l L) (rs R r)). Qed.
Lemma str_PT0 l L R r : CBr l L (Tp :: T0 :: R) r = CBr l L (T1 :: R) r.
Proof. reflexivity. Qed.
Lemma str_merge l L s X r : nz X = true -> X <> [] ->
  CBr l (2 :: s :: L) (Tp :: X) r -[tm]->* CBr l (3 :: S s :: L) (tl0 X) r.
Proof.
  intros H H'. unfold CBr. cbn [rs rc]. rewrite (rs_tl0r X r H H').
  eapply evstep_trans.
  - apply (c_merge (ls l L <* [1]^^s) (rs (tl0 X) r)).
  - apply (c_sw1 (ls l L <* [1]^^s <* <[1;0]) (rs (tl0 X) r)).
Qed.
Lemma str_gadget l0 n R r : cfgr l0 n (Tp :: T1 :: R) r -[tm]->+ CBr (base l0 (3 + n)) [3] R r.
Proof.
  apply evstep_progress.
  - unfold cfgr, CHr, CBr, base. cbn [rs rc ls].
    eapply evstep_trans.
    + apply (c_gadget (l0 <* [1]^^n) (rs R r)).
    + apply (c_sw1 (l0 <* [1]^^n <* <[1;1;1;0;0]) (rs R r)).
  - unfold cfgr, CHr, CBr. intro E. inversion E.
Qed.
Fixpoint psweep (L : list nat) (R : list rt) {struct R} : option (list nat) :=
  match R with
  | [] => Some L
  | T0 :: R' => psweep (2 :: L) R'
  | T1 :: R' => psweep (3 :: L) R'
  | Tp :: T0 :: R' => psweep (3 :: L) R'
  | Tp :: T1 :: R' =>
      match L with
      | 2 :: s :: L'' => psweep (2 :: 3 :: S s :: L'') R'
      | _ => None
      end
  | Tp :: Tp :: R' =>
      match L with
      | 2 :: s :: L'' => match R' with [] => None | _ => psweep (3 :: S s :: L'') R' end
      | _ => None
      end
  | _ => None
  end.
Lemma psweep_sound_aux n : forall W, length W <= n -> forall K K' l r, psweep K W = Some K' ->
  CBr l K W r -[tm]->* CBr l K' [] r.
Proof.
  induction n as [|n IH]; intros W Hlen K K' l r H.
  - destruct W; [|cbn in Hlen; lia]. cbn in H. inversion H; subst. apply evstep_refl.
  - destruct W as [|x W].
    + cbn in H. inversion H; subst. apply evstep_refl.
    + destruct x.
      * destruct W as [|y W]; [discriminate|].
        destruct y.
        -- cbn [psweep] in H. destruct K as [|[|[|[|t]]] K]; try discriminate.
           destruct K as [|s K]; [discriminate|].
           destruct W as [|z W]; [discriminate|].
           eapply evstep_trans; [apply (str_merge l K s (Tp :: z :: W) r eq_refl); discriminate|]. cbn [tl0].
           apply (IH (z :: W)); [cbn in Hlen |- *; lia | exact H].
        -- cbn [psweep] in H. rewrite str_PT0.
           eapply evstep_trans; [apply str_T1|]. apply (IH W); [cbn in Hlen; lia | exact H].
        -- cbn [psweep] in H. destruct K as [|[|[|[|t]]] K]; try discriminate.
           destruct K as [|s K]; [discriminate|].
           eapply evstep_trans; [apply (str_merge l K s (T1 :: W) r eq_refl); discriminate|]. cbn [tl0].
           eapply evstep_trans; [apply str_T0|].
           apply (IH W); [cbn in Hlen; lia | exact H].
      * cbn [psweep] in H. eapply evstep_trans; [apply str_T0|]. apply (IH W); [cbn in Hlen; lia | exact H].
      * cbn [psweep] in H. eapply evstep_trans; [apply str_T1|]. apply (IH W); [cbn in Hlen; lia | exact H].
Qed.
Lemma psweep_sound W K K' l r : psweep K W = Some K' -> CBr l K W r -[tm]->* CBr l K' [] r.
Proof. apply (psweep_sound_aux (length W) W (le_n _)). Qed.
Theorem round_reach_end W K l0 n r : psweep [3] W = Some K ->
  cfgr l0 n (Tp :: T1 :: W) r -[tm]->+ CBr (base l0 (3 + n)) K [] r.
Proof.
  intro H. eapply progress_evstep_trans; [apply str_gadget|]. apply (psweep_sound _ _ _ _ _ H).
Qed.
End lin3s_frame.

Module lin3s_collision.
Import lin3r_rules lin3r_round lin3s_frame.
Lemma arrive l0 n W s K R : psweep [3] W = Some (2 :: s :: K) ->
  cfgr l0 n (Tp :: T1 :: W) R -[tm]->+ (ls (base l0 (3 + n)) K <* [1]^^s) <* <[0;1;1;0] {{B}}> R.
Proof.
  intro H. pose proof (round_reach_end W _ l0 n R H) as H1. unfold CBr in H1. cbn [ls rs lpow app Str_app] in H1 |- *.
  exact H1.
Qed.
End lin3s_collision.

Module lin3s_shed.
Import lin3r_rules lin3r_round lin3s_frame.
Lemma c_shed : forall l r,
  l <* <[0;0] {{C}}> [1;0;0;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->*
  l <* <[1;1;1;0;1;1;0;1;1;0;0;1;1;1;0] {{B}}> r.
Proof. intros l r. es' & l r. Qed.
Definition shed_base l0 n := l0 <* [1]^^(3 + n) <* [0;1;1;0].
Theorem shed_mid l0 n Y r :
  cfgr l0 n (T1 :: T0 :: T1 :: Y) r -[tm]->+ CBr (base (shed_base l0 n) 2) [3] Y r.
Proof.
  apply evstep_progress.
  - unfold cfgr, CHr, CBr, base, shed_base. cbn [rs rc ls].
    change (3 + n) with (S (S (S n))).
    pose proof (c_shed (l0 <* [1]^^n) (rs Y r)) as H.
    cbn [lpow app Str_app] in H |- *. exact H.
  - unfold cfgr, CHr, CBr. intro E. inversion E.
Qed.
End lin3s_shed.
