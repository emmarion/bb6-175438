(* Many rounds of a register in one jump, and the words of a size by their index. *)
From L3 Require sweep_round digit_pass.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require machine_rules sweep_tape register_round tape_width.
Import machine_rules sweep_tape sweep_round register_round tape_width.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Definition rtl (x : rt) : nat := match x with Tp => 1 | T0 => 3 | T1 => 4 end.
Fixpoint rl (X : list rt) : nat := match X with [] => 0 | x :: X' => rtl x + rl X' end.
Definition tlen (T : tailT) : nat := length (tc T).
Fixpoint kc (K : list nat) : nat := match K with [] => 0 | t :: K' => S t + kc K' end.
Lemma rl_app A B : rl (A ++ B) = rl A + rl B.
Proof. induction A as [|a A IH]; cbn; [reflexivity|]. rewrite IH. lia. Qed.
Lemma rl_rep m : rl (repeat Tp m) = m.
Proof. induction m as [|m IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma rl_rc x : length (rc x) = rtl x.
Proof. destruct x; reflexivity. Qed.
Definition flat (X : list rt) : list Sym := flat_map rc X.
Lemma rs_flat X r : rs X r = flat X *> r.
Proof. induction X as [|x X IH]; cbn [rs flat flat_map]; [reflexivity|]. rewrite IH, Str_app_assoc. reflexivity. Qed.
Lemma flat_len X : length (flat X) = rl X.
Proof. induction X as [|x X IH]; cbn [flat flat_map rl]; [reflexivity|]. rewrite length_app, rl_rc. fold (flat X). lia. Qed.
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
  assert (W : forall l r : side, (C, (L *> l, S1, ([S0] ++ flat X ++ A) *> r)) -[tm]->*
                              (C, (L' *> l, S1, ([S0] ++ flat X' ++ B) *> r))).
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
Lemma zeros_add {s : Sym} a b (r : side) : [s]^^(a + b) *> r = [s]^^a *> [s]^^b *> r.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.
(* Words by index. Every index is a number in N; blk and what is built on it take the index in nat. *)
Local Open Scope N_scope.
Fixpoint LpN (p : nat) : N := match p with O => 1 | S p' => 4 * LpN p' + 1 end.
Fixpoint blkN (p : nat) (rho : N) : list ps :=
  match p with
  | O => []
  | S p' =>
      let l := LpN p' in
      if rho =? 0 then pDp :: blkN p' (l - 1)
      else if rho <=? l then pD :: blkN p' (rho - 1)
      else if rho <=? 2 * l then pC :: blkN p' (rho - l - 1)
      else if rho =? 2 * l + 1 then pBp :: blkN p' (l - 1)
      else if rho <=? 3 * l + 1 then pB :: blkN p' (rho - 2 * l - 2)
      else pA :: blkN p' (rho - 3 * l - 2)
  end.
Lemma LpN_eq p : LpN p = N.of_nat (Lp p).
Proof. induction p as [|p IH]; [reflexivity|]. cbn [LpN Lp]. rewrite IH. lia. Qed.
Local Open Scope nat_scope.
Definition blk (p rho : nat) : list ps := blkN p (N.of_nat rho).
(* The index of a block is the place of its first letter x and the index r of the rest. Behind a mark the rest has its last index. *)
Definition letterAt (l : nat) (x : ps) : nat :=
  match x with pDp => 1 | pD => l + 1 | pC => 2 * l + 1 | pBp => 2 * l + 2 | pB => 3 * l + 2 | pA => 4 * l + 2 end.
Definition restOK (l : nat) (x : ps) (r : nat) : Prop := r < l /\ match x with pDp | pBp => r + 1 = l | pA => r + 2 <= l | _ => True end.
Lemma blk_front p x r rho : restOK (Lp p) x r -> rho + Lp p = letterAt (Lp p) x + r -> blk (S p) rho = x :: blk p r.
Proof.
  intros [R M] E. unfold blk. cbn [blkN]. rewrite LpN_eq. destruct x; cbn [letterAt] in *;
    repeat match goal with
    | |- context [(?a =? ?b)%N] => first [rewrite (proj2 (N.eqb_eq a b)) by lia|rewrite (proj2 (N.eqb_neq a b)) by lia]
    | |- context [(?a <=? ?b)%N] => first [rewrite (proj2 (N.leb_le a b)) by lia|rewrite (proj2 (N.leb_gt a b)) by lia]
    end; do 2 f_equal; lia.
Qed.
Lemma front_ex p rho : rho < Lp (S p) -> exists x r, restOK (Lp p) x r /\ rho + Lp p = letterAt (Lp p) x + r.
Proof.
  pose proof (Lp_pos p) as L. cbn [Lp]. intro H. unfold restOK.
  destruct (Nat.eq_dec rho 0); [exists pDp, (Lp p - 1); cbn [letterAt]; lia|].
  destruct (le_lt_dec rho (Lp p)); [exists pD, (rho - 1); cbn [letterAt]; lia|].
  destruct (le_lt_dec rho (2 * Lp p)); [exists pC, (rho - Lp p - 1); cbn [letterAt]; lia|].
  destruct (Nat.eq_dec rho (2 * Lp p + 1)); [exists pBp, (Lp p - 1); cbn [letterAt]; lia|].
  destruct (le_lt_dec rho (3 * Lp p + 1)); [exists pB, (rho - 2 * Lp p - 2)|exists pA, (rho - 3 * Lp p - 2)]; cbn [letterAt]; lia.
Qed.
Definition predw (p rho : nat) := if rho =? 0 then Lp p - 1 else rho - 1.
(* A round lowers the index by one: it moves the letter one place down when the rest runs over, and frees a mark. *)
Theorem rnd_blk p : forall rho, rho < Lp p -> exists e, rnd (blk p rho) = (blk p (predw p rho), rho =? 0, e).
Proof.
  induction p as [|p IH]; intros rho Hr; [exists true; cbn in Hr; replace rho with 0 by lia; reflexivity|].
  pose proof (Lp_pos p) as L. destruct (front_ex p rho Hr) as (x & r & F & E). rewrite (blk_front p x r rho F E). destruct F as [R M].
  destruct (ps_eq_dec x pBp) as [->|N].
  - cbn [letterAt] in E. exists false. unfold predw. rewrite (proj2 (Nat.eqb_neq rho 0)) by lia. rewrite (blk_front p pC r (rho - 1)) by (unfold restOK; cbn [letterAt]; lia). reflexivity.
  - destruct (IH r R) as [e Er]. exists e. rewrite rnd_cons, Er by exact N. cbn [fst snd].
    rewrite (blk_front p (if r =? 0 then pinc (pre x) else pre x) (predw p r) (predw (S p) rho)).
    + f_equal. f_equal. destruct (Nat.eqb_spec rho 0), x; cbn [cy letterAt] in *; first [reflexivity|congruence|lia].
    + unfold predw, restOK. destruct (Nat.eqb_spec r 0), x; cbn [pinc pre letterAt] in *; first [congruence|lia].
    + unfold predw. cbn [Lp]. destruct (Nat.eqb_spec r 0), (Nat.eqb_spec rho 0), x; cbn [pinc pre letterAt] in *; first [congruence|lia].
Qed.
(* The words at the top of the range, by the distance from its end. *)
Lemma top_blk c P : blkN P (LpN P - N.of_nat c) = blk P (Lp P - c).
Proof. unfold blk. rewrite LpN_eq. f_equal. lia. Qed.
Lemma blkN_length P : forall rho, length (blkN P rho) = P.
Proof.
  induction P as [|P IH]; intro rho; [reflexivity|]. cbn [blkN].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [length]; rewrite IH; reflexivity.
Qed.
Lemma blk_len p rho : length (blk p rho) = p.
Proof. apply blkN_length. Qed.
Fixpoint dsum (D : list nat) : nat := match D with [] => 0 | d :: D' => d + dsum D' end.
Lemma rl_enc D : rl (enc D) = dsum D + 3 * length D.
Proof.
  induction D as [|d D IH]; [reflexivity|]. cbn [enc dsum length]. rewrite rl_app, IH.
  destruct d; cbn [dt rl rtl]; [lia|]. rewrite rl_app, rl_rep. cbn [rl rtl]. lia.
Qed.
Definition tail_eqb (T U : tailT) : bool :=
  match T, U with tE, tE | t1, t1 | t11, t11 | t011, t011 | t0011, t0011 => true | _, _ => false end.
Lemma tail_eqb_eq T U : tail_eqb T U = true -> T = U.
Proof. destruct T, U; cbn; congruence. Qed.
