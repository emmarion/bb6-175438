From L3 Require lin3r20_jumpc lin3r20_round lin3s7_cells.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e69_stop lin3d32_rho lin3d32_climb.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint gdb (w : list ps) : bool :=
  match w with
  | [] => true
  | x :: v => gdb v && match x with
                       | pD | pC | pB => true
                       | pA => match v with pD :: _ | pC :: _ => true | pB :: _ :: _ => true | _ => false end
                       | _ => false
                       end
  end.
Local Open Scope N_scope.
Lemma gdb_ok w : gdb w = true -> NF w /\ okW w /\ okb w = true.
Proof.
  induction w as [|x v IH]; intro H; [split; [constructor|split; [exact I|reflexivity]]|].
  cbn [gdb] in H. apply andb_prop in H as [Hv Hx]. destruct (IH Hv) as (N1 & O1 & B1).
  destruct (okW_blk v O1) as [Hlt _].
  assert (HA : x = pA -> valW v + 2 <= LpN (length v)).
  { intros ->. destruct v as [|y v']; [discriminate|]. cbn [valW length]. rewrite LpN_S.
    destruct O1 as [O2 _]. destruct (okW_blk v' O2) as [Hlt' _]. pose proof (LpN_pos (length v')).
    destruct y; try discriminate; cbn [offp]; try lia.
    destruct v' as [|y' v'']; [discriminate|]. cbn [length] in *. rewrite LpN_S in *. pose proof (LpN_pos (length v'')). lia. }
  split; [|split].
  - constructor; [destruct x; try discriminate; reflexivity | exact N1].
  - cbn [okW]. split; [exact O1|]. destruct x; try discriminate; try exact I. exact (HA eq_refl).
  - cbn [okb]. rewrite B1. destruct x; try discriminate; try reflexivity. cbn [andb]. apply N.leb_le. exact (HA eq_refl).
Qed.
Lemma gdb_cons x v : (x = pD \/ x = pC \/ x = pB) -> gdb v = true -> gdb (x :: v) = true.
Proof. intros [->|[->| ->]] H; cbn [gdb]; rewrite H; reflexivity. Qed.
Lemma gdb_repD n v : gdb v = true -> gdb (repeat pD n ++ v) = true.
Proof. intro H. induction n as [|n IH]; [exact H|]. cbn [repeat app]. apply gdb_cons; [left; reflexivity | exact IH]. Qed.
Lemma gdb_rpAD t v : gdb v = true -> gdb (rp pA pD t ++ v) = true.
Proof.
  intro H. induction t as [|t IH]; [exact H|]. cbn [rp app]. cbn [gdb]. rewrite IH. reflexivity.
Qed.
Lemma gdb_rpBD t v : gdb v = true -> gdb (rp pB pD t ++ v) = true.
Proof. intro H. induction t as [|t IH]; [exact H|]. cbn [rp app]. cbn [gdb]. rewrite IH. reflexivity. Qed.
Lemma Tv_BD t : 15 * Tv (rp pB pD t) + 32 = 32 * 16 ^ N.of_nat t.
Proof.
  induction t as [|t IH]; [reflexivity|]. cbn [rp Tv tdg length]. rewrite rp_len.
  replace (N.of_nat (S (S (2 * t)))) with (N.of_nat (2 * t) + 2) by lia.
  rewrite N.pow_add_r, p4_2. rewrite (Nat2N.inj_succ t), N.pow_succ_r'. change (4 ^ 2) with 16. lia.
Qed.
Lemma win_low u x v : NF (x :: v) -> x <> pA ->
  lowW (Tv (u ++ x :: v)) (S (length v)) = x :: v /\
  negb ((Tv (u ++ x :: v) / 4 ^ N.of_nat (S (length v))) mod 4 =? 3) = true.
Proof.
  intros H Hx. split; [exact (lowW_eq (S (length v)) u (x :: v) H eq_refl)|].
  rewrite Tv_digit. destruct x; try congruence; reflexivity.
Qed.
Lemma dig_mod T n j : (j < n)%nat -> ((T mod 4 ^ N.of_nat n) / 4 ^ N.of_nat j) mod 4 = (T / 4 ^ N.of_nat j) mod 4.
Proof.
  intro H. replace n with (j + S (n - S j))%nat at 1 by lia.
  rewrite Nat2N.inj_add, N.pow_add_r, (Nat2N.inj_succ (n - S j)), N.pow_succ_r'.
  rewrite N.Div0.mod_mul_r. rewrite (N.mul_comm (4 ^ N.of_nat j)), N.div_add by (apply N.pow_nonzero; lia).
  rewrite (N.div_small (T mod 4 ^ N.of_nat j)) by (apply N.mod_lt, N.pow_nonzero; lia). cbn [N.add].
  rewrite N.Div0.mod_mul_r. rewrite N.mul_comm, N.Div0.mod_add. apply N.Div0.mod_mod.
Qed.
Lemma lowW_mod T n h : (h < n)%nat -> lowW (T mod 4 ^ N.of_nat n) h = lowW T h.
Proof.
  intro H. induction h as [|h IH]; [reflexivity|]. cbn [lowW]. rewrite dig_mod by lia. f_equal. apply IH. lia.
Qed.
Lemma rhoT_NF w : NF w -> okW w -> rhoT w = Some (Z.of_N (valW w), Z.of_N (LpN (length w))).
Proof.
  induction w as [|x v IH]; intros HN HO; [reflexivity|].
  inversion HN as [|? ? Hx Hv]; subst. destruct HO as [Ov Ox].
  rewrite rhoT_cons, (IH Hv Ov). cbv zeta. cbn [valW length]. rewrite LpN_S.
  destruct x; try discriminate; cbn [offp].
  - replace (Z.of_N (valW v) + 2 <=? Z.of_N (LpN (length v)))%Z with true by (symmetry; apply Z.leb_le; lia).
    f_equal. f_equal; lia.
  - f_equal. f_equal; lia.
  - f_equal. f_equal; lia.
  - f_equal. f_equal; lia.
Qed.
Lemma hasBp_NF w : NF w -> hasBp w = false.
Proof.
  induction 1 as [|x v Hx _ IH]; [reflexivity|]. unfold hasBp in *. cbn [existsb]. rewrite IH.
  destruct x; try discriminate; reflexivity.
Qed.
Lemma rndc_false_NF w : NF w -> rndc false w = (w, false, true).
Proof.
  induction 1 as [|x v Hx _ IH]; [reflexivity|]. destruct x; try discriminate; cbn [rndc]; rewrite IH; reflexivity.
Qed.
Lemma rnd_snocC w : NF w -> rnd (w ++ [pC]) = (w ++ [pD], false, true).
Proof.
  intro H. unfold rnd. rewrite rndc_snoc.
  - cbn [cy]. rewrite (rndc_false_NF w H). reflexivity.
  - intro Hi. pose proof (hasBp_NF w H) as Hb. unfold hasBp in Hb.
    assert (E : existsb (fun x => match x with pBp => true | _ => false end) w = true)
      by (apply existsb_exists; exists pBp; split; [exact Hi | reflexivity]).
    rewrite Hb in E. discriminate.
  - discriminate.
Qed.
Lemma Ud_NF w : NF w -> Ud (length w) 1 w (Z.of_N (valW w)) (Z.of_N (LpN (length w))) = Z.of_N (Tv w).
Proof.
  intro H. unfold Ud. cbn [Nat.eqb]. pose proof (T_rel w) as E1. pose proof (lin3s7_cells.cellsW_sD w) as E2.
  rewrite (lin3r20_jumpc.nfrz_NF w H) in E2. pose proof (lin3r20_round.dsum_dg w) as E3. lia.
Qed.
Definition tdn (x : ps) : nat := N.to_nat (tdg x).
Lemma letter_tdn x : nfz x = true -> letter (tdn x) = x.
Proof. destruct x; try discriminate; reflexivity. Qed.
Lemma map_letter w : NF w -> map letter (map tdn w) = w.
Proof. induction 1 as [|x v Hx _ IH]; [reflexivity|]. cbn [map]. rewrite (letter_tdn x Hx), IH. reflexivity. Qed.
Local Open Scope Z_scope.
Lemma Tv_div4 w : exists q, Z.of_N (Tv w) = 4 * q /\ 0 <= q.
Proof.
  pose proof (Tv_mod4 w) as H. pose proof (N.div_mod (Tv w) 4 ltac:(lia)) as D. rewrite H in D.
  exists (Z.of_N (Tv w / 4)). split; lia.
Qed.
Lemma digs_word w : forall m acc, digsZ (length w + m) (Z.of_N (Tv w) / 4) acc = digsZ m 0 (map tdn w ++ acc).
Proof.
  induction w as [|x w IH] using rev_ind; intros m acc; [reflexivity|].
  rewrite length_app. cbn [length]. replace (length w + 1 + m)%nat with (S (length w + m)) by lia.
  cbn [digsZ]. rewrite Tv_app. cbn [length Tv]. change (4 ^ N.of_nat 1)%N with 4%N. change (4 ^ N.of_nat 0)%N with 1%N.
  destruct (Tv_div4 w) as (q & Eq & Hq). assert (Hd : (tdg x < 4)%N) by (destruct x; cbn; lia).
  replace (Z.of_N (4 * Tv w + (tdg x * 4 + 0)) / 4) with (Z.of_N (tdg x) + q * 4).
  2: { symmetry. replace (Z.of_N (4 * Tv w + (tdg x * 4 + 0))) with ((Z.of_N (Tv w) + Z.of_N (tdg x)) * 4) by lia.
       rewrite Z.div_mul by lia. lia. }
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 2) with 4. rewrite Z.div_add by lia.
  rewrite (Z.div_small (Z.of_N (tdg x)) 4) by lia. cbn [Z.add].
  change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (2 ^ 2) with 4. rewrite Z_mod_plus_full.
  rewrite (Z.mod_small (Z.of_N (tdg x)) 4) by lia.
  replace q with (Z.of_N (Tv w) / 4) by (rewrite Eq, Z.mul_comm, Z.div_mul; lia).
  rewrite IH, map_app, <- app_assoc. cbn [map app]. unfold tdn. rewrite <- Z_N_nat, N2Z.id. reflexivity.
Qed.
Theorem climb_word P w (f : Z) : NF w -> okW w -> okW (w ++ [pD]) -> length w = P -> f = - Z.of_N (Tv w) ->
  firstOK P f (cand P f) = Some (1%nat, w ++ [pD]).
Proof.
  intros HN HO HO' HL Ef. subst P.
  destruct (Tv_div4 w) as (q & Eq & Hq).
  assert (EV : (f mod 4 - f) / 4 = Z.of_N (Tv w) / 4).
  { rewrite Ef, Eq. replace (- (4 * q)) with ((- q) * 4) by ring. rewrite Z_mod_mult. f_equal. lia. }
  assert (ED : digsZ (S (length w)) ((f mod 4 - f) / 4) [] = Some (0%nat :: map tdn w)).
  { rewrite EV. replace (S (length w)) with (length w + 1)%nat by lia. rewrite digs_word, app_nil_r. reflexivity. }
  unfold cand. cbv zeta. rewrite ED. cbn [Nat.leb Nat.sub]. rewrite (map_letter w HN). cbn [app firstOK].
  assert (EC : contactChk (length w) f 1 w = true /\ gapOf (length w) f 1 w = 0%nat).
  { unfold contactChk, gapOf. rewrite (rhoT_NF w HN HO), Nat.eqb_refl, (hasBp_NF w HN). cbn [Nat.leb negb andb].
    rewrite (Ud_NF w HN), Ef.
    replace (Z.of_N (Tv w) + - Z.of_N (Tv w)) with 0 by lia. split; reflexivity. }
  destruct EC as [EC EG]. rewrite EC, EG. unfold outW. cbn [Nat.eqb]. rewrite (rnd_snocC w HN). cbn [andb Nat.leb].
  rewrite (rhoT_NF (w ++ [pD])); [reflexivity | | exact HO'].
  apply NF_app. split; [exact HN | repeat constructor].
Qed.
Theorem climb_one P w (f H : Z) o : NF w -> okW w -> okW (w ++ [pD]) -> length w = P -> f = - Z.of_N (Tv w) -> 4 <= H ->
  climbChk P f [H] o = Some (S P, 4 * f + H - 4, (1%nat, w ++ [pD])).
Proof.
  intros HN HO HO' HL Ef HH. destruct (Tv_div4 w) as (q & Eq & Hq).
  cbn [climbChk]. rewrite (climb_word P w f HN HO HO' HL Ef).
  replace (f <=? 2) with true by (symmetry; apply Z.leb_le; lia).
  replace (Z.even f) with true by (rewrite Ef, Eq; replace (- (4 * q)) with (2 * (- 2 * q)) by ring; rewrite Z.even_mul; reflexivity).
  replace (4 <=? H) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.
Local Open Scope N_scope.
Lemma gdb_snocD w : gdb w = true -> gdb (w ++ [pD]) = true.
Proof.
  induction w as [|x v IH]; intro H; [reflexivity|]. cbn [gdb] in H. apply andb_prop in H as [Hv Hx].
  cbn [app gdb]. rewrite (IH Hv). cbn [andb].
  destruct x; try discriminate; try reflexivity.
  destruct v as [|y v']; [discriminate|]. destruct y; try discriminate; try reflexivity.
  destruct v' as [|y' v'']; [discriminate|]. reflexivity.
Qed.
Lemma gdb_rpDB t v : gdb v = true -> gdb (rp pD pB t ++ v) = true.
Proof. intro H. induction t as [|t IH]; [exact H|]. cbn [rp app]. cbn [gdb]. rewrite IH. reflexivity. Qed.
Lemma Tv_repD n v : Tv (repeat pD n ++ v) = Tv v.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [repeat app Tv tdg]. rewrite IH. lia. Qed.
Lemma p4_odd t : 4 ^ N.of_nat (S (2 * t)) = 4 * 16 ^ N.of_nat t.
Proof. rewrite Nat2N.inj_succ, N.pow_succ_r', p4_2. reflexivity. Qed.
Lemma p4_add a b : 4 ^ N.of_nat (a + b) = 4 ^ N.of_nat a * 4 ^ N.of_nat b.
Proof. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. Qed.
Lemma p16_add a b : 16 ^ N.of_nat (a + b) = 16 ^ N.of_nat a * 16 ^ N.of_nat b.
Proof. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. Qed.
Definition cw (m0 t r : nat) : list ps := [pD; pB] ++ repeat pD m0 ++ [pC; pC] ++ rp pA pD t ++ [pA] ++ rp pB pD (S r).
Lemma cw_len m0 t r : length (cw m0 t r) = (m0 + 2 * t + 2 * r + 7)%nat.
Proof. unfold cw. rewrite !length_app, repeat_length, !rp_len. cbn [length]. lia. Qed.
Lemma cw_gdb m0 t r : gdb (cw m0 t r) = true.
Proof.
  unfold cw. apply gdb_cons; [tauto|]. apply gdb_cons; [tauto|]. apply gdb_repD. apply gdb_cons; [tauto|]. apply gdb_cons; [tauto|].
  apply gdb_rpAD. pose proof (gdb_rpBD r [] eq_refl) as G. rewrite app_nil_r in G. cbn [app rp]. cbn [gdb]. rewrite G. reflexivity.
Qed.
Lemma cw_Tv m0 t r :
  15 * Tv (cw m0 t r) + 32 = 30 * 4 ^ N.of_nat (m0 + 2 * t + 2 * r + 6) + 22272 * (16 ^ N.of_nat t * 16 ^ N.of_nat r) + 320 * 16 ^ N.of_nat r.
Proof.
  unfold cw. set (X := 16 ^ N.of_nat r). set (Y := 16 ^ N.of_nat t).
  pose proof (Tv_BD (S r)) as A1. rewrite (Nat2N.inj_succ r), N.pow_succ_r' in A1. fold X in A1.
  assert (A2 : 15 * Tv ([pA] ++ rp pB pD (S r)) + 32 = 3392 * X).
  { cbn [app]. cbn [Tv tdg]. rewrite rp_len, p4_odd, (Nat2N.inj_succ r), N.pow_succ_r'. fold X. cbn [app] in A1. lia. }
  assert (L2 : length ([pA] ++ rp pB pD (S r)) = S (2 * S r)) by (rewrite length_app, rp_len; reflexivity).
  pose proof (Tv_AD t) as A0. fold Y in A0.
  assert (A3 : 15 * Tv (rp pA pD t ++ [pA] ++ rp pB pD (S r)) + 32 = 3072 * (Y * X) + 320 * X).
  { rewrite Tv_app, L2, p4_odd, (Nat2N.inj_succ r), N.pow_succ_r'. fold X.
    set (v := Tv ([pA] ++ rp pB pD (S r))) in *. set (u := Tv (rp pA pD t)) in *.
    assert (15 * (4 * (16 * X) * u) + 3072 * X = 3072 * (Y * X)) by nia. lia. }
  assert (L3 : length (rp pA pD t ++ [pA] ++ rp pB pD (S r)) = S (2 * (t + S r))) by (rewrite length_app, L2, rp_len; lia).
  assert (A4 : 15 * Tv ([pC; pC] ++ rp pA pD t ++ [pA] ++ rp pB pD (S r)) + 32 = 22272 * (Y * X) + 320 * X).
  { rewrite Tv_app, L3, p4_odd, p16_add, (Nat2N.inj_succ r), N.pow_succ_r'. fold X Y. change (Tv [pC; pC]) with 20.
    set (v := Tv (rp pA pD t ++ [pA] ++ rp pB pD (S r))) in *. lia. }
  assert (L4 : length (repeat pD m0 ++ [pC; pC] ++ rp pA pD t ++ [pA] ++ rp pB pD (S r)) = (m0 + 2 * t + 2 * r + 5)%nat).
  { rewrite length_app, repeat_length, (length_app [pC; pC]), L3. cbn [length]. lia. }
  rewrite Tv_app, L4, Tv_repD. change (Tv [pD; pB]) with 8.
  replace (m0 + 2 * t + 2 * r + 6)%nat with (S (m0 + 2 * t + 2 * r + 5)) by lia. rewrite (Nat2N.inj_succ (m0 + 2 * t + 2 * r + 5)), N.pow_succ_r'.
  set (q := 4 ^ N.of_nat (m0 + 2 * t + 2 * r + 5)) in *. set (v := Tv ([pC; pC] ++ rp pA pD t ++ [pA] ++ rp pB pD (S r))) in *. lia.
Qed.
Definition txW (r : nat) : list ps := [pA; pC; pA; pC] ++ rp pD pB r ++ [pD; pD].
Definition ttW (r : nat) : list ps := [pA; pC; pA; pC] ++ rp pD pB r ++ [pD; pD; pB].
Lemma txW_len r : length (txW r) = (2 * r + 6)%nat.
Proof. unfold txW. rewrite !length_app, rp_len. cbn [length]. lia. Qed.
Lemma ttW_len r : length (ttW r) = (2 * r + 7)%nat.
Proof. unfold ttW. rewrite !length_app, rp_len. cbn [length]. lia. Qed.
Lemma txW_Tv r : 15 * Tv (txW r) + 128 = 212288 * 16 ^ N.of_nat r.
Proof.
  unfold txW. pose proof (Tv_DB r) as A0. set (X := 16 ^ N.of_nat r) in *.
  rewrite Tv_app, (Tv_app (rp pD pB r)). rewrite length_app, rp_len. cbn [length].
  replace (2 * r + 2)%nat with (2 * S r)%nat by lia. rewrite p4_2, (Nat2N.inj_succ r), N.pow_succ_r'. fold X.
  change (Tv [pA; pC; pA; pC]) with 884. change (Tv [pD; pD]) with 0. change (4 ^ N.of_nat 2) with 16. lia.
Qed.
Lemma ttW_Tv r : 15 * Tv (ttW r) + 392 = 849152 * 16 ^ N.of_nat r.
Proof.
  unfold ttW. pose proof (Tv_DB r) as A0. set (X := 16 ^ N.of_nat r) in *.
  rewrite Tv_app, (Tv_app (rp pD pB r)). rewrite length_app, rp_len. cbn [length].
  replace (2 * r + 3)%nat with (S (2 * S r))%nat by lia. rewrite p4_odd, (Nat2N.inj_succ r), N.pow_succ_r'. fold X.
  change (Tv [pA; pC; pA; pC]) with 884. change (Tv [pD; pD; pB]) with 8. change (4 ^ N.of_nat 3) with 64. lia.
Qed.
Definition txV (r : nat) : list ps := [pA; pC] ++ rp pD pB r ++ [pD; pD].
Definition ttV (r : nat) : list ps := [pA; pC] ++ rp pD pB r ++ [pD; pD; pB].
Lemma txV_ok r : gdb (pC :: txV r) = true /\ length (txV r) = (2 * r + 4)%nat /\ txW r = [pA] ++ pC :: txV r.
Proof.
  split; [|split; [|reflexivity]].
  - apply gdb_cons; [tauto|]. unfold txV. cbn [app]. cbn [gdb]. rewrite (gdb_rpDB r [pD; pD]) by reflexivity. reflexivity.
  - unfold txV. rewrite !length_app, rp_len. cbn [length]. lia.
Qed.
Lemma ttV_ok r : gdb (pC :: ttV r) = true /\ length (ttV r) = (2 * r + 5)%nat /\ ttW r = [pA] ++ pC :: ttV r.
Proof.
  split; [|split; [|reflexivity]].
  - apply gdb_cons; [tauto|]. unfold ttV. cbn [app]. cbn [gdb]. rewrite (gdb_rpDB r [pD; pD; pB]) by reflexivity. reflexivity.
  - unfold ttV. rewrite !length_app, rp_len. cbn [length]. lia.
Qed.
Lemma mod_pow_le T n m : (n <= m)%nat -> (T mod 4 ^ N.of_nat m) mod 4 ^ N.of_nat n = T mod 4 ^ N.of_nat n.
Proof.
  intro H. replace m with (n + (m - n))%nat at 1 by lia. rewrite p4_add, N.Div0.mod_mul_r.
  rewrite (N.mul_comm (4 ^ N.of_nat n)), N.Div0.mod_add. apply N.Div0.mod_mod.
Qed.
Lemma win_mod T n u x v : T mod 4 ^ N.of_nat (S n) = Tv (u ++ x :: v) -> (S (length v) <= n)%nat -> NF (x :: v) -> x <> pA ->
  lowW T (S (length v)) = x :: v /\ negb ((T / 4 ^ N.of_nat (S (length v))) mod 4 =? 3) = true.
Proof.
  intros HT Hl HN Hx. rewrite <- (lowW_mod T (S n)) by lia. rewrite <- (dig_mod T (S n)) by lia. rewrite HT.
  apply win_low; assumption.
Qed.
Lemma off_win tN p n w : (2 * 4 ^ N.of_nat p <= tN)%N -> (tN mod 4 ^ N.of_nat (S n))%N = Tv w -> (S n <= p)%nat ->
  (((tN - 2 * 4 ^ N.of_nat p) mod 4 ^ N.of_nat (S p)) mod 4 ^ N.of_nat (S n))%N = Tv w /\
  (((tN - 2 * 4 ^ N.of_nat p) mod 4 ^ N.of_nat (S p)) mod 4)%N = 0%N.
Proof.
  intros H2 HC Hn. set (rN := (tN - 2 * 4 ^ N.of_nat p)%N). set (x := (rN mod 4 ^ N.of_nat (S p))%N).
  assert (Hr2 : (rN mod 4 ^ N.of_nat (S n))%N = Tv w).
  { assert (Et : tN = (rN + 2 * 4 ^ N.of_nat (p - S n) * 4 ^ N.of_nat (S n))%N).
    { rewrite <- N.mul_assoc, <- p4_add. replace (p - S n + S n)%nat with p by lia. unfold rN. symmetry. apply N.sub_add. exact H2. }
    rewrite Et in HC. rewrite N.Div0.mod_add in HC. exact HC. }
  assert (Hx : (x mod 4 ^ N.of_nat (S n))%N = Tv w) by (unfold x; rewrite mod_pow_le by lia; exact Hr2).
  split; [exact Hx|].
  pose proof (mod_pow_le x 1 (S n) ltac:(lia)) as H4. rewrite Hx in H4. change (4 ^ N.of_nat 1)%N with 4%N in H4.
  rewrite <- H4. apply Tv_mod4.
Qed.
Local Open Scope Z_scope.
Lemma p4_NZ n : Z.of_N (4 ^ N.of_nat n) = 4 ^ Z.of_nat n.
Proof. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Lemma p16_NZ n : Z.of_N (16 ^ N.of_nat n) = 16 ^ Z.of_nat n.
Proof. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Lemma p4_dvd n m : (n <= m)%nat -> (4 ^ Z.of_nat n | 4 ^ Z.of_nat m).
Proof. intro H. exists (4 ^ Z.of_nat (m - n)). rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma cong_mod T n w : 0 <= T -> length w = n -> (4 ^ Z.of_nat (S n) | 15 * (T - Z.of_N (Tv w))) ->
  (Z.to_N T mod 4 ^ N.of_nat (S n))%N = Tv w.
Proof.
  intros HT Hl HD.
  assert (HR : Znumtheory.rel_prime (4 ^ Z.of_nat (S n)) 15).
  { apply Znumtheory.rel_prime_sym, Zpow_facts.rel_prime_Zpower_r; [lia|]. apply Znumtheory.Zgcd_1_rel_prime. reflexivity. }
  destruct (Znumtheory.Gauss _ _ _ HD HR) as [U EU].
  pose proof (Tv_bnd w) as HB. rewrite Hl in HB.
  assert (EM : T mod 4 ^ Z.of_nat (S n) = Z.of_N (Tv w)).
  { replace T with (Z.of_N (Tv w) + U * 4 ^ Z.of_nat (S n)) by lia. rewrite Z_mod_plus_full. apply Z.mod_small.
    rewrite <- p4_NZ. lia. }
  apply N2Z.inj. rewrite N2Z.inj_mod, p4_NZ, Z2N.id by lia. exact EM.
Qed.
