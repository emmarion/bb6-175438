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
(* A step pops one side and pushes the other. The two tapes therefore
   have common tails after removing equal total lengths on both sides. *)
Lemma common_tails tm c c' : c -[tm]->* c' ->
  exists x y a b, x + y = a + b /\
    Str_nth_tl x (fst (fst (snd c))) = Str_nth_tl a (fst (fst (snd c'))) /\
    Str_nth_tl y (snd (snd c)) = Str_nth_tl b (snd (snd c')).
Proof.
  induction 1 as [c|c c1 c' H _ (x & y & a & b & E & L & R)].
  - exists O, O, O, O. repeat split.
  - destruct H; cbn [move_left move_right fst snd] in *.
    + exists (S x), y, a, (S b). split; [lia|]. split; [exact L|].
      change (S b) with (1 + b). rewrite (ntl_add _ (S O) b), <- R, <- ntl_add. reflexivity.
    + exists x, (S y), (S a), b. split; [lia|]. split; [|exact R].
      change (S a) with (1 + a). rewrite (ntl_add _ (S O) a), <- L, <- ntl_add. reflexivity.
Qed.
(* Mark the squares. The gaps grow without bound, so equality of two
   tails identifies the exact offset. *)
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
  intro H. destruct (common_tails _ _ _ (H (sq O) (sq O))) as (x & y & a & b & E & EL & ER).
  cbn [fst snd] in EL, ER.
  apply align in EL. apply align in ER. lia.
Qed.
Lemma kc_app K J : kc (K ++ J) = kc K + kc J.
Proof. induction K as [|x K IH]; [reflexivity|]. cbn [app kc]. rewrite IH. lia. Qed.
Lemma stack_cells K : exists A : list Sym, length A = kc K /\ forall l, ls l K = A *> l.
Proof.
  induction K as [|x K (A & L & E)].
  - exists (@nil Sym). split; reflexivity.
  - exists ([S0] ++ [S1]^^x ++ A). split.
    + rewrite !length_app, len_p1. change Sym with sym in *. rewrite L. reflexivity.
    + intro l. cbn [ls]. rewrite E, !Str_app_assoc. reflexivity.
Qed.
Theorem conserve_CHr K X (A : list Sym) K' X' (B : list Sym) :
  (forall l r, CHr l K X (A *> r) -[tm]->* CHr l K' X' (B *> r)) ->
  kc K' + rl X' + length B = kc K + rl X + length A.
Proof.
  intro H. destruct (stack_cells K) as (L & EL & S), (stack_cells K') as (L' & EL' & S').
  assert (W : forall l r : side, (C, (L *> l, 1, ([0] ++ flat X ++ A) *> r)) -[tm]->*
                              (C, (L' *> l, 1, ([0] ++ flat X' ++ B) *> r))).
  { intros l r. specialize (H l r). unfold CHr in H.
    rewrite !rs_flat, S, S' in H. rewrite !Str_app_assoc. exact H. }
  apply conserve in W. rewrite EL, EL', !length_app, !flat_len in W. cbn [length] in W. lia.
Qed.
Theorem conserve_R n X (A : list Sym) n' X' (B : list Sym) :
  (forall l r, cfgR l n X (A *> r) -[tm]->* cfgR l n' X' (B *> r)) ->
  n' + rl X' + length B = n + rl X + length A.
Proof.
  intro H. pose proof (conserve_CHr [O;n] X A [O;n'] X' B H) as E.
  cbn [kc] in E. lia.
Qed.
