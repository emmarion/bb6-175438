From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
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
