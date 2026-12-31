From L3 Require Import r_to_t_count s_frame_to_shed e0_to_e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
(* The value of a word and the law of one round. *)
Local Open Scope Z_scope.
Definition edg (x : ps) : Z :=
  match x with lin3k_phi.pA => 3 | pB => 2 | pBp => 1 | pC => 1 | pD => 0 | pDp => -1 end.
Fixpoint Ew (w : list ps) : Z :=
  match w with [] => 0 | x :: v => edg x * 4 ^ Z.of_nat (S (length v)) + Ew v end.
Definition b2z (b : bool) : Z := if b then 1 else 0.
Definition b2n (b : bool) : N := if b then 1%N else 0%N.
Lemma p4S k : 4 ^ Z.of_nat (S k) = 4 * 4 ^ Z.of_nat k.
Proof. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma p4pos k : 0 < 4 ^ Z.of_nat k.
Proof. apply Z.pow_pos_nonneg; lia. Qed.
Lemma Ew_app u v : Ew (u ++ v) = 4 ^ Z.of_nat (length v) * Ew u + Ew v.
Proof.
  induction u as [|x u IH]; [cbn [app Ew]; lia|]. cbn [app Ew]. rewrite IH, length_app.
  rewrite !p4S, Nat2Z.inj_add, Z.pow_add_r by lia. ring.
Qed.
Lemma Ew_ub w : Ew w <= 4 ^ Z.of_nat (S (length w)) - 4.
Proof.
  induction w as [|x v IH]; [cbn; lia|]. cbn [Ew length]. rewrite (p4S (S (length v))).
  pose proof (p4pos (S (length v))). destruct x; cbn [edg]; lia.
Qed.
Lemma Ew_Dp v : Ew (pDp :: v) < 0.
Proof. cbn [Ew edg]. pose proof (Ew_ub v). pose proof (p4pos (S (length v))). lia. Qed.
Lemma rndc_law w : forall cin w' cout e, ~ In pBp w -> rndc cin w = (w', cout, e) ->
  length w' = length w /\ e = true /\
  Ew w' = Ew w - 4 * b2z cin + b2z cout * 4 ^ Z.of_nat (S (length w)) /\
  (nfrz w' + b2n cout <= nfrz w + b2n cin)%N /\ (cellsW w' + b2n cout = cellsW w + b2n cin)%N.
Proof.
  induction w as [|x v IH]; intros cin w' cout e Hb H.
  - cbn in H. injection H as <- <- <-. destruct cin; cbn; repeat split; lia.
  - assert (Hb' : ~ In pBp v) by (intro; apply Hb; right; assumption).
    assert (Hx : x <> pBp) by (intro; apply Hb; left; congruence).
    destruct (rndc cin v) as [[v2 c] e0] eqn:E.
    destruct (IH cin v2 c e0 Hb' E) as (L & Ee & EE & EF & EC).
    rewrite rndc_cons, E in H by exact Hx. injection H as <- <- <-.
    cbn [length Ew nfrz cellsW]. rewrite L, EE. rewrite (p4S (S (length v))).
    set (p := 4 ^ Z.of_nat (S (length v))) in *.
    split; [reflexivity|]. split; [exact Ee|].
    destruct x; try congruence; destruct c; destruct cin; cbn [pre pinc cy edg b2z b2n nfz ccl] in *;
      (split; [(clear - p;lia)|split; (clear - EC EF;lia)]).
Qed.
Theorem rnd_law w w' c e : rnd w = (w', c, e) ->
  length w' = length w /\ Ew w' = Ew w - 4 * b2z e + b2z c * 4 ^ Z.of_nat (S (length w)) /\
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
    + replace (S (length u + S (length v))) with (S (length u) + S (length v))%nat by lia.
      rewrite (Nat2Z.inj_add (S (length u))), Z.pow_add_r by lia. ring.
    + right. split; [reflexivity|]. rewrite !nfrz_app, !cellsW_app. cbn [nfrz cellsW nfz ccl b2n] in *. lia.
Qed.
Lemma carry_top w w' e : rnd w = (w', true, e) -> w = [] \/ exists v, w = pDp :: v.
Proof.
  destruct w as [|x v]; [auto|]. intro H. right. unfold rnd in H.
  destruct x; cbn [rndc] in H; try (destruct (rndc true v) as [[v2 c] e0]);
    apply (f_equal (fun t => snd (fst t))) in H; cbn [fst snd cy] in H; try discriminate. eexists. reflexivity.
Qed.
Lemma Ew_lb w : 4 - 4 ^ Z.of_nat (S (length w)) <= 3 * Ew w.
Proof.
  induction w as [|x v IH]; [cbn; lia|]. cbn [Ew length]. rewrite (p4S (S (length v))).
  pose proof (p4pos (S (length v))). destruct x; cbn [edg]; lia.
Qed.
Lemma Ew_mod4 w : exists k, Ew w = 4 * k.
Proof.
  induction w as [|x v [k IH]]; [exists 0; reflexivity|]. cbn [Ew]. rewrite p4S, IH.
  exists (edg x * 4 ^ Z.of_nat (length v) + k). ring.
Qed.
Local Open Scope nat_scope.
(* Rounds of a word: itw applies them, cc counts the carries out of it,
   ix is its index. A round lowers the index by one, a carry adds L. *)
Lemma rndc_len cin w : length (fst (fst (rndc cin w))) = length w.
Proof.
  induction w as [|x w IH]; [reflexivity|].
  destruct x; cbn [rndc]; try reflexivity;
    destruct (rndc cin w) as [[w' c] e]; cbn [fst length] in *; rewrite IH; reflexivity.
Qed.
Definition rw (w : list ps) : list ps := fst (fst (rnd w)).
Fixpoint itw (n : nat) (w : list ps) : list ps := match n with O => w | S k => itw k (rw w) end.
Lemma rw_length w : length (rw w) = length w.
Proof. apply rndc_len. Qed.
Lemma itw_length n : forall w, length (itw n w) = length w.
Proof. induction n as [|n IH]; intro w; [reflexivity|]. cbn [itw]. rewrite IH. apply rw_length. Qed.
Lemma itw_add a : forall b w, itw (a + b) w = itw b (itw a w).
Proof. induction a as [|a IH]; intros b w; [reflexivity|]. cbn [Nat.add itw]. apply IH. Qed.
Lemma rnd_okG v : okG v -> exists e,
  rnd v = (blkN (length v) (if (idx v =? 0)%N then LpN (length v) - 1 else idx v - 1)%N, (idx v =? 0)%N, e).
Proof.
  intro Hv. destruct (okG_blk v Hv) as (Hf & Hlt & Hb).
  set (p := length v) in *. set (rho := N.to_nat (idx v)).
  assert (Hr : rho < Lp p) by (unfold rho; rewrite LpN_eq in Hlt; lia).
  destruct (rnd_blk p rho Hr) as [e E]. exists e.
  rewrite <- (N2Nat.id (idx v)) in Hb. fold rho in Hb. rewrite blkN_eq in Hb. rewrite Hb in E. rewrite E.
  unfold predw.
  destruct (Nat.eqb_spec rho 0) as [E0|E0]; destruct (N.eqb_spec (idx v) 0) as [E1|E1]; try (unfold rho in *; lia).
  - rewrite <- blkN_eq. repeat f_equal. rewrite LpN_eq. lia.
  - rewrite <- blkN_eq. repeat f_equal. unfold rho. lia.
Qed.
Theorem okG_rnd1 x v : okG v -> okG (rw (x :: v)).
Proof.
  intro Hv. unfold rw. destruct (ps_eq_dec x pBp) as [->|Hx].
  { cbn. split; [exact Hv|exact I]. }
  rewrite (rnd_cons x v Hx). cbn [fst]. destruct (rnd_okG v Hv) as [e E]. rewrite E. cbn [fst snd].
  destruct (okG_blk v Hv) as (Hf & Hlt & Hb).
  set (r' := (if (idx v =? 0)%N then (LpN (length v) - 1)%N else (idx v - 1)%N)).
  assert (Hr' : (r' < LpN (length v))%N) by (unfold r'; destruct (N.eqb_spec (idx v) 0); lia).
  cbn [okG]. split; [apply blk_okG; exact Hr'|]. rewrite blkN_length, (idx_blkN _ _ Hr').
  unfold r'. destruct (N.eqb_spec (idx v) 0); destruct x; cbn [pre pinc]; try congruence; try exact I; lia.
Qed.
Theorem okG_rw w : okG w -> okG (rw w).
Proof. destruct w as [|x v]; [intros _; exact I|]. cbn [okG]. intros [Hv _]. apply okG_rnd1. exact Hv. Qed.
Lemma okG_itw n : forall w, okG w -> okG (itw n w).
Proof. induction n as [|n IH]; intros w H; [exact H|]. cbn [itw]. apply IH, okG_rw, H. Qed.
Definition cyo (w : list ps) : bool := snd (fst (rnd w)).
Fixpoint cc (n : nat) (w : list ps) : nat := match n with O => 0 | S k => (if cyo w then 1 else 0) + cc k (rw w) end.
Definition ix (w : list ps) : Z := (Z.of_N (valW w) - Z.of_N (fex w))%Z.
Lemma ix3 w : (3 * ix w = Ew w + Z.of_N (cellsW w) + 2 * Z.of_nat (length w))%Z.
Proof.
  unfold ix. induction w as [|x v IH]; [reflexivity|]. cbn [valW fex Ew cellsW length].
  pose proof (lin3z04_blk.pow_L (length v)) as EL. apply (f_equal Z.of_N) in EL. pose proof (LpN_pos (length v)).
  destruct x; cbn [offp nfz edg ccl]; rewrite ?N2Z.inj_add, ?N2Z.inj_sub by lia; lia.
Qed.
Lemma ix_bnd w : (2 * Z.of_nat (length w) + 1 - Z.of_N (LpN (length w)) <= ix w < Z.of_N (LpN (length w)) + Z.of_nat (length w))%Z.
Proof.
  unfold ix. induction w as [|x v IH]; [cbn; lia|]. cbn [valW fex length]. rewrite LpN_S. pose proof (LpN_pos (length v)).
  destruct x; cbn [offp nfz]; lia.
Qed.
Lemma ix_pos w : (0 <= Ew w)%Z -> (Z.of_nat (length w) <= ix w)%Z.
Proof.
  induction w as [|x v IH]; [cbn; lia|]. destruct x; try (pose proof (Ew_Dp v); lia).
  5: { cbn [Ew edg]. intro H. specialize (IH ltac:(lia)). unfold ix in *. cbn [valW fex offp nfz length]. lia. }
  all: intros _; pose proof (ix_bnd v) as B; pose proof (LpN_pos (length v)); unfold ix in *;
    cbn [valW fex offp nfz length]; lia.
Qed.
Lemma ix_blk p r : r < Lp p -> ix (blk p r) = Z.of_nat r.
Proof.
  intro H. rewrite <- blkN_eq. pose proof (valW_blkN p (N.of_nat r) ltac:(rewrite LpN_eq; lia)) as V. unfold ix. lia.
Qed.
(* The cells that n rounds read: a round reads four or removes a mark. *)
Fixpoint readW (n : nat) (w : list ps) : nat := match n with O => 0 | S k => (if snd (rnd w) then 4 else 0) + readW k (rw w) end.
Lemma readW_le n : forall w, readW n w <= 4 * n.
Proof. induction n as [|n IH]; intro w; cbn [readW]; [lia|]. specialize (IH (rw w)). destruct (snd (rnd w)); lia. Qed.
(* The account of n rounds: the value pays the cells read, a carry adds one full bank, and each round moves three cells to the left. *)
Lemma itw_law n : forall w,
  (Ew (itw n w) = Ew w + Z.of_nat (cc n w) * 4 ^ Z.of_nat (S (length w)) - Z.of_nat (readW n w))%Z /\
  (cellsW (itw n w) + N.of_nat (cc n w) + N.of_nat (3 * n) = cellsW w + N.of_nat (readW n w))%N.
Proof.
  induction n as [|n IH]; intro w; cbn [itw cc readW]; [lia|]. destruct (IH (rw w)) as [V C]. rewrite rw_length in V. unfold rw, cyo in *.
  destruct (rnd w) as [[x c] e] eqn:E. destruct (rnd_law _ _ _ _ E) as (_ & V1 & C1). cbn [fst snd] in *.
  destruct C1 as [(-> & _ & C1)|(-> & _ & C1)]; destruct c; cbn [b2z b2n] in *; split; lia.
Qed.
(* So the value alone bounds the carries. *)
Lemma carries n w a : (Z.of_nat (readW n w) <= Ew w + b2z a * 4 ^ Z.of_nat (S (length w)))%Z -> cc n w <= if a then 1 else 0.
Proof.
  intro B. destruct (itw_law n w) as [V _]. pose proof (Ew_ub (itw n w)) as U. rewrite itw_length in U.
  pose proof (p4pos (S (length w))). destruct a; cbn [b2z] in B; nia.
Qed.
Lemma ix_itw n w : ix (itw n w) = (ix w - Z.of_nat n + Z.of_nat (cc n w) * Z.of_N (LpN (length w)))%Z.
Proof.
  destruct (itw_law n w) as [V C]. pose proof (ix3 w) as A. pose proof (ix3 (itw n w)) as B. rewrite itw_length in B.
  pose proof (lin3z04_blk.pow_L (length w)) as EL. apply (f_equal Z.of_N) in EL.
  assert (P : (4 ^ Z.of_nat (S (length w)) = 3 * Z.of_N (LpN (length w)) + 1)%Z) by lia. rewrite P in V. lia.
Qed.
Lemma itw_S n w : itw (S n) w = rw (itw n w).
Proof. rewrite <- Nat.add_1_r, itw_add. reflexivity. Qed.
Lemma cc_add a : forall b w, cc (a + b) w = cc a w + cc b (itw a w).
Proof. induction a as [|a IH]; intros; [reflexivity|]. cbn [Nat.add cc itw]. rewrite IH. lia. Qed.
Lemma cc_S n w : cc (S n) w = cc n w + (if cyo (itw n w) then 1 else 0).
Proof. rewrite <- Nat.add_1_r, cc_add. cbn [cc]. lia. Qed.
Lemma rw_cons x s : x <> pBp -> rw (x :: s) = (if cyo s then pinc (pre x) else pre x) :: rw s.
Proof. intro H. unfold rw, cyo. rewrite (rnd_cons x s H). reflexivity. Qed.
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
  rewrite itw_S. destruct (lag x s _ C _ (le_n _)) as [(y & E)|(j & y & L & E & Y)]; rewrite E; [exact (okG_rnd1 _ _ IH)|].
  rewrite rw_cons, <- itw_S, <- L by (destruct Y as [->|[-> _]]; discriminate). split; [exact IH|].
  rewrite L, cc_S in C.
  destruct Y as [->|[-> Y]]; destruct (cyo (itw j s)); cbn [pre pinc]; try exact I; lia.
Qed.

Lemma ix_ok w : okG w -> (0 <= ix w < Z.of_N (LpN (length w)))%Z /\ blk (length w) (Z.to_nat (ix w)) = w.
Proof.
  intro H. destruct (okG_blk w H) as (F & B & E). unfold ix, idx in *. split; [lia|].
  rewrite <- blkN_eq. etransitivity; [|exact E]. f_equal. lia.
Qed.
Lemma no_lap w n : length w <= n -> (Z.of_nat n <= ix w)%Z ->
  cc n w = 0 /\ itw n w = blk (length w) (Z.to_nat (ix w - Z.of_nat n)).
Proof.
  intros L V. assert (G : okG (itw n w)).
  { replace n with (length w + (n - length w)) by lia. rewrite itw_add. apply okG_itw, settle. }
  destruct (ix_ok _ G) as [B E]. rewrite itw_length in B, E. pose proof (ix_itw n w) as I.
  assert (C : cc n w = 0) by nia. rewrite C in I. split; [exact C|]. rewrite <- E at 1. do 2 f_equal. lia.
Qed.
(* As many rounds as letters carry at most once, and not at all from a value of at least 0. *)
Lemma one_carry w (a : bool) : (a = false -> (0 <= Ew w)%Z) -> cc (length w) w <= if a then 1 else 0.
Proof.
  intro H. destruct a; [|rewrite (proj1 (no_lap w _ (le_n _) (ix_pos w (H eq_refl)))); lia].
  pose proof (ix_itw (length w) w). pose proof (ix_bnd w). pose proof (ix_bnd (itw (length w) w)) as B. rewrite itw_length in B. nia.
Qed.
Lemma iter_odd T : T = tE \/ T = t1 -> forall k w h, h + cc k w <= 1 ->
  exists u, iterC k (enc (2 :: h :: dg w ++ [0])) T = Some (enc (2 :: (h + cc k w) :: dg (itw k w) ++ [0]), T, u).
Proof.
  intro HT. induction k as [|k IH]; intros w h C; [exists 0; cbn; rewrite Nat.add_0_r; reflexivity|].
  cbn [cc] in C. pose proof (bridge [h] w T ltac:(constructor; [lia|constructor]) HT) as B. cbn [app] in B.
  cbn [iterC cc itw]. rewrite B. unfold rw, cyo in *. destruct (rnd w) as [[x c] e]. cbn [fst snd] in *.
  replace (addLast c [2; h]) with [2; (if c then 1 else 0) + h] by (destruct c; reflexivity). cbn [app].
  destruct (IH x ((if c then 1 else 0) + h) ltac:(lia)) as [u E]. rewrite E.
  rewrite (Nat.add_assoc h), (Nat.add_comm h). eexists. reflexivity.
Qed.
Theorem iter_odd_ovf T : T = tE \/ T = t1 -> forall k w, cc k w = 0 -> cyo (itw k w) = true ->
  exists u, iterC (S k) (enc (2 :: 1 :: dg w ++ [0])) T = Some (enc (2 :: 2 :: dg (itw (S k) w) ++ [0]), T, u).
Proof.
  intros HT k w C0 C. destruct (iter_odd T HT k w 1 ltac:(lia)) as [u U]. rewrite C0 in U. cbn [Nat.add] in U.
  pose proof (bridge [1] (itw k w) T ltac:(repeat constructor) HT) as B. rewrite itw_S. unfold cyo, rw in *.
  destruct (rnd (itw k w)) as [[x c] e]. cbn [fst snd] in *. subst c.
  eexists. rewrite <- Nat.add_1_r. eapply iterC_add; [exact U|apply iterC_one; exact B].
Qed.
Lemma after_gadget l W T Y T' c r : roundT (Tp :: T1 :: W) T = Some (Y, T', c) ->
  CBr l [3] W (tc T *> [S0]^^c *> r) -[tm]->* CHr l [] Y (tc T' *> r).
Proof.
  intro H. exact (rest_sound [3] W T Y T' c l r H).
Qed.
Theorem shedT_sound l0 n Y Y' T T' c r : roundT (Tp :: T1 :: Y) T = Some (Y', T', c) ->
  cfgR l0 n (T1 :: T0 :: T1 :: Y) (tc T *> [S0]^^c *> r) -[tm]->+
  cfgR (lin3s_shed.shed_base l0 n) 2 Y' (tc T' *> r).
Proof.
  intro H. eapply progress_evstep_trans.
  - exact (lin3s_shed.shed_mid l0 n Y (tc T *> [S0]^^c *> r)).
  - exact (after_gadget _ _ _ _ _ _ _ H).
Qed.
Lemma Lp_ge5 p : 1 <= p -> 5 <= Lp p.
Proof. intro H. destruct p as [|p]; [lia|]. cbn [Lp]. pose proof (Lp_pos p). lia. Qed.
(* The word on top of size p + 1 is A and the word on top of size p. So a register of that word, with any head digits D, has the
   register of size p behind its first pair. c = 0 is the first index of size p, c = 1 the second. *)
Lemma open_word en p c D : 1 <= p -> c <= 1 -> exists Y U,
  encF (Fam true p en) (2 * Lp p - 1 - c) = (Tp :: T1 :: Y, U) /\
  let R := regD en D (blk (S p) (Lp (S p) - 1 - c)) in (enc (fst R), snd R) = (enc D ++ T1 :: Y, U).
Proof.
  intros Hp Hc. pose proof (Lp_ge5 p Hp) as L. unfold encF. rewrite phiF_reg. unfold regF. cbn [regHw].
  replace (2 * Lp p - 1 - c) with (sof p 0 (Lp p - 2 - c)) by (unfold sof; cbn [Nat.eqb]; lia). rewrite odd_codes by lia.
  replace (Lp (S p) - 1 - c) with (4 * Lp p - c) by (cbn [Lp]; lia). rewrite blkS_A by lia.
  replace (4 * Lp p - c - 3 * Lp p - 2) with (Lp p - 2 - c) by lia.
  destruct (blk_split p (Lp p - 2 - c) Hp) as (w & x & ->).
  destruct en as [T|]; cbn [regD fst snd]; [|change (pA :: w ++ [x]) with ((pA :: w) ++ [x]); unfold vtail; rewrite !removelast_snoc, !last_snoc];
    do 2 eexists; (split; [reflexivity|]); rewrite enc_app; reflexivity.
Qed.
(* The register at its first index, the word of a stopped register: behind its first pair stands the fresh register one size smaller. *)
Lemma next_open en p : 1 <= p -> exists Y U, encF (Fam true p en) (2 * Lp p - 2) = (Tp :: T1 :: Y, U) /\
  encF (Fam true (S p) en) (2 * Lp (S p) - 1) = (Tp :: T1 :: T0 :: T1 :: Y, U).
Proof.
  intro Hp. destruct (open_word en p 1 [2; 0] Hp (le_n 1)) as (Y & U & A & B). exists Y, U.
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in A by lia. split; [exact A|]. pose proof (Lp_ge5 p Hp) as L.
  unfold encF. rewrite phiF_reg. unfold regF. cbn [regHw].
  replace (2 * Lp (S p) - 1) with (sof (S p) 0 (Lp (S p) - 1 - 1)) by (unfold sof; cbn [Nat.eqb Lp]; lia).
  rewrite odd_codes by (cbn [Lp]; lia). exact B.
Qed.
(* A register that has run out sheds T1, T0, T1. Behind them stands the register one size smaller at its first index. *)
Definition shed_head F X T := exists W,
  enc (fst (endF F)) = T1 :: T0 :: T1 :: W /\ Tp :: T1 :: W = X /\ snd (endF F) = T.
Lemma shed_next en p : endingOK en p -> let R := encF (Fam true p en) (2 * Lp p - 1) in
  shed_head (Fam true (S p) en) (fst R) (snd R).
Proof.
  intros H R. destruct p as [|p].
  - destruct en as [T|]; [exists [T1; T0]; repeat split|cbn in H; lia].
  - destruct (open_word en (S p) 0 [1; 0] ltac:(lia) (Nat.le_0_l 1)) as (Y & U & A & B). rewrite Nat.sub_0_r in A, B. unfold R. rewrite A.
    exists Y. exact (conj (f_equal fst B) (conj eq_refl (f_equal snd B))).
Qed.
