From L3 Require Import r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3b1_jump.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump.
From Coq Require Import List Arith Streams.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Lemma ntl_app {A} (xs : list A) (y : Stream A) i : Str_nth_tl (length xs + i) (xs *> y) = Str_nth_tl i y.
Proof. induction xs as [|x xs IH]; [reflexivity|]. cbn [length Str_app Nat.add Str_nth_tl tl]. exact IH. Qed.
Lemma ntl_add {A} (y : Stream A) i j : Str_nth_tl (i + j) y = Str_nth_tl i (Str_nth_tl j y).
Proof. symmetry. apply Str_nth_tl_plus. Qed.
Lemma len_p1 (x : Sym) n : length ([x]^^n) = n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [lpow]. rewrite length_app, IH. cbn [length]. lia. Qed.
Lemma far tm k : forall c c', c -[tm]->> k / c' ->
  exists a b, a + b = 2 * k /\ Str_nth_tl k (fst (fst (snd c))) = Str_nth_tl a (fst (fst (snd c'))) /\
                               Str_nth_tl k (snd (snd c)) = Str_nth_tl b (snd (snd c')).
Proof.
  induction k as [|k IH]; intros c c' H.
  - inversion H; subst. exists O, O. repeat split.
  - inversion H as [|k0 c0 c1 c2 H1 H2]; subst. destruct (IH _ _ H2) as (a & b & E & EL & ER).
    inversion H1 as [q q' s s' l r HT|q q' s s' l r HT]; subst; cbn [move_left move_right fst snd] in *.
    + exists a, (S (S b)). split; [lia|]. split.
      * cbn [Str_nth_tl]. exact EL.
      * change (S (S b)) with (2 + b)%nat. rewrite (ntl_add _ (S (S O)) b), <- ER, <- ntl_add. reflexivity.
    + exists (S (S a)), b. split; [lia|]. split.
      * change (S (S a)) with (2 + a)%nat. rewrite (ntl_add _ (S (S O)) a), <- EL, <- ntl_add. reflexivity.
      * cbn [Str_nth_tl]. exact ER.
Qed.
Lemma evstep_multi tm c c' : c -[tm]->* c' -> exists k, c -[tm]->> k / c'.
Proof. induction 1 as [c|c c1 c2 H1 H2 [k IH]]; [exists O; constructor|exists (S k); econstructor; eassumption]. Qed.
Definition sqb (n : nat) : Sym := if Nat.sqrt n * Nat.sqrt n =? n then s1 else s0.
CoFixpoint sq (n : nat) : Stream Sym := Cons (sqb n) (sq (S n)).
Lemma sq_ntl i : forall n, Str_nth_tl i (sq n) = sq (n + i).
Proof. induction i as [|i IH]; intro n; [rewrite Nat.add_0_r; reflexivity|]. cbn [Str_nth_tl]. cbn [sq tl]. rewrite IH. f_equal. lia. Qed.
Lemma sq_hd n : hd (sq n) = sqb n.
Proof. reflexivity. Qed.
Lemma sq_lt a b : a < b -> sq a <> sq b.
Proof.
  intros Hab E. set (p := b - a). set (m := a + p + 1).
  assert (E1 : sqb (m * m) = sqb (m * m + p)).
  { rewrite <- !sq_hd. replace (m * m) with (a + (m * m - a)) at 1 by nia. replace (m * m + p) with (b + (m * m - a)) by nia.
    rewrite <- !sq_ntl, E. reflexivity. }
  unfold sqb in E1. rewrite Nat.sqrt_square, Nat.eqb_refl in E1.
  assert (ES : Nat.sqrt (m * m + p) = m) by (apply Nat.sqrt_unique; nia).
  rewrite ES in E1. replace (m * m =? m * m + p) with false in E1 by (symmetry; apply Nat.eqb_neq; unfold p; lia). discriminate E1.
Qed.
Lemma sq_inj a b : sq a = sq b -> a = b.
Proof.
  intro E. destruct (Nat.lt_trichotomy a b) as [H|[H|H]]; [exfalso; exact (sq_lt a b H E)|exact H|exfalso; exact (sq_lt b a H (eq_sym E))].
Qed.
Lemma align (A B : list Sym) k a : Str_nth_tl k (A *> sq O) = Str_nth_tl a (B *> sq O) -> k + length B = a + length A.
Proof.
  intro E. apply (f_equal (Str_nth_tl (length A + length B))) in E. rewrite <- !ntl_add in E.
  replace (length A + length B + k) with (length A + (length B + k)) in E by lia.
  replace (length A + length B + a) with (length B + (length A + a)) in E by lia.
  rewrite !ntl_app, !sq_ntl in E. apply sq_inj in E. lia.
Qed.
Theorem conserve tm q q' (La Lb Ra Rb : list Sym) s s' :
  (forall l r : side, (q, (La *> l, s, Ra *> r)) -[tm]->* (q', (Lb *> l, s', Rb *> r))) ->
  length La + length Ra = length Lb + length Rb.
Proof.
  intro H. destruct (evstep_multi _ _ _ (H (sq O) (sq O))) as [k Hk].
  destruct (far tm k _ _ Hk) as (a & b & E & EL & ER). cbn [fst snd] in EL, ER.
  apply align in EL. apply align in ER. lia.
Qed.
Lemma cfgR_tape l n X (A : list Sym) r :
  cfgR l n X (A *> r) = (C, (([0; 0] ++ [1]^^n) *> l, 1, ([0] ++ flat X ++ A) *> r)).
Proof.
  unfold cfgR, CHr, base. cbn [ls]. rewrite rs_flat, !Str_app_assoc. reflexivity.
Qed.
Theorem conserve_R n X (A : list Sym) n' X' (B : list Sym) :
  (forall l r, cfgR l n X (A *> r) -[tm]->* cfgR l n' X' (B *> r)) ->
  n' + rl X' + length B = n + rl X + length A.
Proof.
  intro H. assert (H' : forall l r : side, (C, (([0; 0] ++ [1]^^n) *> l, 1, ([0] ++ flat X ++ A) *> r)) -[tm]->*
                                           (C, (([0; 0] ++ [1]^^n') *> l, 1, ([0] ++ flat X' ++ B) *> r))).
  { intros l r. rewrite <- !cfgR_tape. apply H. }
  apply conserve in H'. rewrite !length_app, !flat_len, !len_p1 in H'. cbn [length] in H'. lia.
Qed.
