(* The value of a word of any letters, how one round changes it, and that a word settles after as many rounds as it has letters. *)
From L3 Require digit_pass.
From L3 Require sweep_round sweep_partial register_size.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require machine_rules sweep_tape register_round register_jump word_block.
Import machine_rules sweep_tape sweep_round register_round digit_pass register_jump word_block.
From Coq Require Import List Arith Lia ZArith NArith Bool.
From L3 Require Import register_size.
Import ListNotations.
(* The value of a word and the law of one round. *)
Local Open Scope Z_scope.
Definition edg (x : ps) : Z :=
  match x with register_round.pA => 3 | pB => 2 | pBp => 1 | pC => 1 | pD => 0 | pDp => -1 end.
Fixpoint Ew (w : list ps) : Z :=
  match w with [] => 0 | x :: v => edg x * p4 (S (length v)) + Ew v end.
Definition b2z (b : bool) : Z := if b then 1 else 0.
Definition b2n (b : bool) : N := if b then 1%N else 0%N.
(* A line that lies below 4^n0 with its slope stays below the powers of 4. *)
Lemma line_below a b n0 n : a <= p4 n0 -> a * Z.of_nat n0 + b <= p4 n0 -> (n0 <= n)%nat -> a <= p4 n /\ a * Z.of_nat n + b <= p4 n.
Proof. intros A L H. induction H as [|n H IH]; [exact (conj A L)|]. rewrite fourS. pose proof (four_pos n). lia. Qed.
Lemma Ew_app u v : Ew (u ++ v) = p4 (length v) * Ew u + Ew v.
Proof.
  induction u as [|x u IH]; [cbn [app Ew]; lia|]. cbn [app Ew]. rewrite IH, length_app.
  rewrite !fourS, p4plus. ring.
Qed.
Lemma Ew_ub w : Ew w <= p4 (S (length w)) - 4.
Proof.
  induction w as [|x v IH]; [exact (Z.le_refl 0)|]. cbn [Ew length]. rewrite (fourS (S (length v))).
  pose proof (four_pos (S (length v))). destruct x; cbn [edg]; lia.
Qed.
Lemma Ew_Dp v : Ew (pDp :: v) < 0.
Proof. cbn [Ew edg]. pose proof (Ew_ub v). pose proof (four_pos (S (length v))). lia. Qed.
Lemma rndc_law w : forall cin w' cout e, ~ In pBp w -> rndc cin w = (w', cout, e) ->
  length w' = length w /\ e = true /\
  Ew w' = Ew w - 4 * b2z cin + b2z cout * p4 (S (length w)) /\
  (nfrz w' + b2n cout <= nfrz w + b2n cin)%N /\ (cellsW w' + b2n cout = cellsW w + b2n cin)%N.
Proof.
  induction w as [|x v IH]; intros cin w' cout e Hb H.
  - cbn in H. injection H as <- <- <-. destruct cin; cbn; repeat split; lia.
  - assert (Hb' : ~ In pBp v) by (intro; apply Hb; right; assumption).
    assert (Hx : x <> pBp) by (intro; apply Hb; left; congruence).
    destruct (rndc cin v) as [[v2 c] e0] eqn:E.
    destruct (IH cin v2 c e0 Hb' E) as (L & Ee & EE & EF & EC).
    rewrite rndc_cons, E in H by exact Hx. injection H as <- <- <-.
    cbn [length Ew nfrz cellsW]. rewrite L, EE. rewrite (fourS (S (length v))).
    set (p := p4 (S (length v))) in *.
    split; [reflexivity|]. split; [exact Ee|].
    destruct x; try congruence; destruct c; destruct cin; cbn [pre pinc cy edg b2z b2n nfz ccl] in *;
      (split; [(clear - p;lia)|split; (clear - EC EF;lia)]).
Qed.
Theorem rnd_law w w' c e : rnd w = (w', c, e) ->
  length w' = length w /\ Ew w' = Ew w - 4 * b2z e + b2z c * p4 (S (length w)) /\
  ((e = true /\ ~ In pBp w /\ (cellsW w' + b2n c = cellsW w + 1)%N) \/
   (e = false /\ (nfrz w' + b2n c < nfrz w)%N /\ (cellsW w' + 3 + b2n c = cellsW w)%N)).
Proof.
  intro H. destruct (bfree_or_split w) as [Hb | (u & v & -> & Hu)].
  - destruct (rndc_law w true w' c e Hb H) as (L & -> & EE & EF & EC).
    split; [exact L|]. split; [cbn [b2z] in *; lia|]. left. cbn [b2n] in EC. auto.
  - unfold rnd in H. rewrite rndc_split in H by exact Hu.
    destruct (rndc false u) as [[u1 c1] e1] eqn:E. injection H as <- <- <-.
    destruct (rndc_law u false u1 c1 e1 Hu E) as (L & _ & EE & EF & EC).
    rewrite !length_app. cbn [length]. rewrite L. split; [reflexivity|].
    rewrite !Ew_app. cbn [Ew edg length b2z] in *. rewrite EE.
    split.
    + change (S (length u + S (length v))) with (S (length u) + S (length v))%nat. rewrite p4plus. ring.
    + right. split; [reflexivity|]. rewrite !nfrz_app, !cellsW_app. cbn [nfrz cellsW nfz ccl b2n] in *. lia.
Qed.
Lemma Ew_lb w : 4 - p4 (S (length w)) <= 3 * Ew w.
Proof.
  induction w as [|x v IH]; [exact (Z.le_refl 0)|]. cbn [Ew length]. rewrite (fourS (S (length v))).
  pose proof (four_pos (S (length v))). destruct x; cbn [edg]; lia.
Qed.
Lemma Ew_mod4 w : exists k, Ew w = 4 * k.
Proof.
  induction w as [|x v [k IH]]; [exists 0; reflexivity|]. cbn [Ew]. rewrite fourS, IH.
  exists (edg x * p4 (length v) + k). ring.
Qed.
Local Open Scope nat_scope.
(* Rounds of a word: itw applies them, cc counts the carries out of it,
   ix is its index. A round lowers the index by one, a carry adds L. *)
Definition rw (w : list ps) : list ps := fst (fst (rnd w)).
Fixpoint itw (n : nat) (w : list ps) : list ps := match n with O => w | S k => itw k (rw w) end.
Lemma rw_length w : length (rw w) = length w.
Proof. apply digit_pass.rndc_len. Qed.
Lemma itw_length n : forall w, length (itw n w) = length w.
Proof. induction n as [|n IH]; intro w; [reflexivity|]. cbn [itw]. rewrite IH. apply rw_length. Qed.
Lemma itw_add a : forall b w, itw (a + b) w = itw b (itw a w).
Proof. induction a as [|a IH]; intros b w; [reflexivity|]. cbn [Nat.add itw]. apply IH. Qed.
Definition cyo (w : list ps) : bool := snd (fst (rnd w)).
Fixpoint cc (n : nat) (w : list ps) : nat := match n with O => 0 | S k => (if cyo w then 1 else 0) + cc k (rw w) end.
Lemma ix3 w : (3 * ix w = Ew w + Z.of_N (cellsW w) + 2 * Z.of_nat (length w))%Z.
Proof. induction w as [|x v IH]; [reflexivity|]. cbn [ix Ew cellsW length]. pose proof (Lp_Z (length v)). destruct x; cbn [letterAt edg ccl]; lia. Qed.
Lemma ix_bnd w : (2 * Z.of_nat (length w) + 1 - Z.of_nat (Lp (length w)) <= ix w < Z.of_nat (Lp (length w)) + Z.of_nat (length w))%Z.
Proof. induction w as [|x v IH]; [cbn; lia|]. cbn [ix length Lp]. pose proof (Lp_pos (length v)). destruct x; cbn [letterAt]; lia. Qed.
Lemma ix_pos w : (0 <= Ew w)%Z -> (Z.of_nat (length w) <= ix w)%Z.
Proof.
  induction w as [|x v IH]; [cbn; lia|]. intro H. pose proof (ix_bnd v) as B. pose proof (Ew_Dp v) as N. cbn [ix length].
  destruct x; cbn [letterAt]; lia.
Qed.
(* The cells that n rounds read: a round reads four or removes a mark. *)
Fixpoint readW (n : nat) (w : list ps) : nat := match n with O => 0 | S k => (if snd (rnd w) then 4 else 0) + readW k (rw w) end.
Lemma readW_le n : forall w, readW n w <= 4 * n.
Proof. induction n as [|n IH]; intro w; cbn [readW]; [lia|]. specialize (IH (rw w)). destruct (snd (rnd w)); lia. Qed.
(* The account of n rounds: the value pays the cells read, a carry adds one full bank, and each round moves three cells to the left. *)
Lemma itw_law n : forall w,
  (Ew (itw n w) = Ew w + Z.of_nat (cc n w) * p4 (S (length w)) - Z.of_nat (readW n w))%Z /\
  (cellsW (itw n w) + N.of_nat (cc n w) + N.of_nat (3 * n) = cellsW w + N.of_nat (readW n w))%N.
Proof.
  induction n as [|n IH]; intro w; cbn [itw cc readW]; [lia|]. destruct (IH (rw w)) as [V C]. rewrite rw_length in V. unfold rw, cyo in *.
  destruct (rnd w) as [[x c] e] eqn:E. destruct (rnd_law _ _ _ _ E) as (_ & V1 & C1). cbn [fst snd] in *.
  destruct C1 as [(-> & _ & C1)|(-> & _ & C1)]; destruct c; cbn [b2z b2n] in *; split; lia.
Qed.
Lemma readW_S n : forall w, readW (S n) w = readW n w + if snd (rnd (itw n w)) then 4 else 0.
Proof. induction n as [|n IH]; intro w; [cbn [readW itw]; lia|]. specialize (IH (rw w)). cbn [readW itw] in *. lia. Qed.
Lemma ix_itw n w : ix (itw n w) = (ix w - Z.of_nat n + Z.of_nat (cc n w) * Z.of_nat (Lp (length w)))%Z.
Proof.
  destruct (itw_law n w) as [V C]. pose proof (ix3 w) as A. pose proof (ix3 (itw n w)) as B. rewrite itw_length in B.
  replace (p4 (S (length w)))%Z with (3 * Z.of_nat (Lp (length w)) + 1)%Z in V by (rewrite Lp_Z; lia). lia.
Qed.
Lemma rw_cons x s : x <> pBp -> rw (x :: s) = (if cyo s then pinc (pre x) else pre x) :: rw s.
Proof. intro H. unfold rw, cyo. rewrite (rnd_cons x s H). reflexivity. Qed.
(* The index of a word of the register lies below L, so it decides alone about the carry. *)
Lemma okG_rnd1 x v : okG v -> okG (rw v) -> okG (rw (x :: v)).
Proof.
  intros H H'. destruct (ps_eq_dec x pBp) as [->|N]; [split; [exact H|exact I]|]. rewrite rw_cons by exact N. split; [exact H'|].
  destruct (ix_ok v H) as [B _], (ix_ok _ H') as [B' _]. pose proof (ix_itw 1 v) as A. cbn [itw cc] in A. rewrite rw_length in *.
  destruct (cyo v), x; cbn [pre pinc]; try congruence; try exact I; lia.
Qed.
Theorem okG_rw w : okG w -> okG (rw w).
Proof. induction w as [|x v IH]; [intros _; exact I|]. intros [H _]. exact (okG_rnd1 x v H (IH H)). Qed.
Lemma okG_itw n : forall w, okG w -> okG (itw n w).
Proof. induction n as [|n IH]; intros w H; [exact H|]. cbn [itw]. apply IH, okG_rw, H. Qed.
Lemma itw_S n w : itw (S n) w = rw (itw n w).
Proof. rewrite <- Nat.add_1_r, itw_add. reflexivity. Qed.
Lemma cc_add a : forall b w, cc (a + b) w = cc a w + cc b (itw a w).
Proof. induction a as [|a IH]; intros; [reflexivity|]. cbn [Nat.add cc itw]. rewrite IH. lia. Qed.
Lemma cc_S n w : cc (S n) w = cc n w + (if cyo (itw n w) then 1 else 0).
Proof. rewrite <- Nat.add_1_r, cc_add. cbn [cc]. lia. Qed.
Lemma cyo_cons x s : x <> pBp -> cyo (x :: s) = cy x.
Proof. intro H. unfold cyo. rewrite (rnd_cons x s H). reflexivity. Qed.
(* The tail of a word loses at most one round to a mark at the head: the
   mark becomes C, and the one carry that is left can only bring it to B. *)
Lemma lag x s p : cc p s <= 1 -> forall k, k <= p ->
  (exists y, itw k (x :: s) = y :: itw k s) \/
  exists j y, k = S j /\ itw k (x :: s) = y :: itw j s /\ (y = pC \/ y = pD /\ cc j s = 1).
Proof.
  intros C k. induction k as [|k IH]; intro K; [left; eexists; reflexivity|].
  destruct (IH ltac:(lia)) as [(y & E)|(j & y & -> & E & Y)]; rewrite itw_S, E.
  - destruct (ps_eq_dec y pBp) as [->|N]; [right; exists k, pC; split; [reflexivity|split; [reflexivity|left; reflexivity]]|].
    left. rewrite rw_cons, itw_S by exact N. eexists. reflexivity.
  - right. exists (S j). rewrite rw_cons, <- itw_S by (destruct Y as [->|[-> _]]; discriminate).
    eexists. split; [reflexivity|]. split; [reflexivity|].
    replace p with (S j + (p - S j)) in C by lia. rewrite cc_add in C. rewrite cc_S in C |- *.
    destruct Y as [->|[-> Y]]; destruct (cyo (itw j s)); cbn [pre pinc]; first [left; reflexivity|exfalso; lia|right; split; [reflexivity|lia]].
Qed.
Theorem settle w : okG (itw (length w) w).
Proof.
  induction w as [|x s IH]; [exact I|]. cbn [length].
  assert (C : cc (length s) s <= 1).
  { pose proof (ix_itw (length s) s) as V. pose proof (ix_bnd s). pose proof (ix_bnd (itw (length s) s)) as B.
    rewrite itw_length in B. nia. }
  rewrite itw_S. destruct (lag x s _ C _ (le_n _)) as [(y & E)|(j & y & L & E & Y)]; rewrite E; [exact (okG_rnd1 _ _ IH (okG_rw _ IH))|].
  rewrite rw_cons, <- itw_S, <- L by (destruct Y as [->|[-> _]]; discriminate). split; [exact IH|].
  rewrite L, cc_S in C.
  destruct Y as [->|[-> Y]]; destruct (cyo (itw j s)); cbn [pre pinc]; try exact I; lia.
Qed.

Lemma no_lap w n : length w <= n -> (Z.of_nat n <= ix w)%Z -> cc n w = 0.
Proof.
  intros L V. assert (G : okG (itw n w)).
  { replace n with (length w + (n - length w)) by lia. rewrite itw_add. apply okG_itw, settle. }
  destruct (ix_ok _ G) as [B _]. rewrite itw_length in B. pose proof (ix_itw n w) as I. nia.
Qed.
(* As many rounds as letters carry at most once, and not at all from a value of at least 0. *)
Lemma one_carry w (a : bool) : (a = false -> (0 <= Ew w)%Z) -> cc (length w) w <= if a then 1 else 0.
Proof.
  intro H. destruct a; [|rewrite (no_lap w _ (le_n _) (ix_pos w (H eq_refl))); lia].
  pose proof (ix_itw (length w) w). pose proof (ix_bnd w). pose proof (ix_bnd (itw (length w) w)) as B. rewrite itw_length in B. nia.
Qed.
Theorem shedT_sound l0 n Y Y' T T' c r : roundT (2 :: Y) T = Some (Y', T', c) ->
  cfgR l0 n (enc (1 :: 0 :: 1 :: Y)) (tc T *> [S0]^^c *> r) -[tm]->+
  cfgR (ls l0 [2; 3 + n]%nat) 2 (enc Y') (tc T' *> r).
Proof.
  intro H. eapply progress_evstep_trans.
  - exact (sweep_partial.shed_mid l0 n (enc Y) (tc T *> [S0]^^c *> r)).
  - exact (sweep_sound [1] _ _ _ _ _ _ _ H).
Qed.
Lemma Lp_ge5 p : 1 <= p -> 5 <= Lp p.
Proof. intro H. destruct p as [|p]; [lia|]. cbn [Lp]. pose proof (Lp_pos p). lia. Qed.
