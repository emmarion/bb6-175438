(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d20_to_d32_climb d25_to_s5_absorb d27_to_d36_late d27_to_s14_ffast e0_to_e0_fastphi e15_to_e17_bval e22_to_e57_ev
 e25_to_e67_next e29_to_e55_aoff e35_to_e702_origin e63_to_e72_lev e68_to_e70_alg e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e72_word.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3e69_stop lin3d32_rho lin3d32_climb.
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
    assert (15 * (4 * (16 * X) * u) + 3072 * X = 3072 * (Y * X)) by (clear - A0 A2 X Y u v; nia). lia. }
  assert (L3 : length (rp pA pD t ++ [pA] ++ rp pB pD (S r)) = S (2 * (t + S r))) by (rewrite length_app, L2, rp_len; lia).
  assert (A4 : 15 * Tv ([pC; pC] ++ rp pA pD t ++ [pA] ++ rp pB pD (S r)) + 32 = 22272 * (Y * X) + 320 * X).
  { rewrite Tv_app, L3, p4_odd, p16_add, (Nat2N.inj_succ r), N.pow_succ_r'. fold X Y. change (Tv [pC; pC]) with 20.
    lia. }
  assert (L4 : length (repeat pD m0 ++ [pC; pC] ++ rp pA pD t ++ [pA] ++ rp pB pD (S r)) = (m0 + 2 * t + 2 * r + 5)%nat).
  { rewrite length_app, repeat_length, (length_app [pC; pC]), L3. cbn [length]. lia. }
  rewrite Tv_app, L4, Tv_repD. change (Tv [pD; pB]) with 8.
  replace (m0 + 2 * t + 2 * r + 6)%nat with (S (m0 + 2 * t + 2 * r + 5)) by lia. rewrite (Nat2N.inj_succ (m0 + 2 * t + 2 * r + 5)), N.pow_succ_r'.
  lia.
Qed.
Definition txW (r : nat) : list ps := [pA; pC; pA; pC] ++ rp pD pB r ++ [pD; pD].
Definition ttW (r : nat) : list ps := [pA; pC; pA; pC] ++ rp pD pB r ++ [pD; pD; pB].
Lemma txW_len r : length (txW r) = (2 * r + 6)%nat.
Proof. unfold txW. rewrite !length_app, rp_len. cbn [length]. lia. Qed.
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
    { rewrite <- N.mul_assoc, <- p4_add. replace (p - S n + S n)%nat with p by (clear - Hn rN; lia). unfold rN. symmetry. apply N.sub_add. exact H2. }
    rewrite Et in HC. rewrite N.Div0.mod_add in HC. exact HC. }
  assert (Hx : (x mod 4 ^ N.of_nat (S n))%N = Tv w) by (unfold x; rewrite mod_pow_le by (clear - Hn; lia); exact Hr2).
  split; [exact Hx|].
  pose proof (mod_pow_le x 1 (S n) ltac:((clear; lia))) as H4. rewrite Hx in H4. change (4 ^ N.of_nat 1)%N with 4%N in H4.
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
End lin3e72_word.

Module lin3e72_num.
Import lin3b1_jump lin3d25_window lin3e19_cert lin3s7_blk lin3e15_psi lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e67_lock
 lin3e69_lci lin3e69_easy lin3e69_seq lin3e35_kap lin3e35_cst lin3m3_reent lin3m3_beven lin3e55_off lin3e69_stop lin3e69_size lin3e55_chk lin3e70_chk
 lin3e72_lev.
Local Open Scope Z_scope.
Lemma mul_ge21 a E : 21 <= a -> 0 <= E -> 21 * E <= a * E.
Proof. intros. nia. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation z := (zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation E := (16 ^ Z.of_nat (kOf l)).
Lemma Hm1 : (1 <= m0)%nat. Proof. lia. Qed.
Lemma lvE_pa : Z.of_nat p = 46 * a + 12 /\ 21 <= a.
Proof.
  split; [exact (lev_pa m0 l Hm1 HN HL)|]. pose proof (LpN_ge21 m0 Hm) as H. pose proof (LpN_eq m0) as EL. unfold aL. lia.
Qed.
Lemma lvE_p3 : (59 <= p)%nat. Proof. destruct lvE_pa. lia. Qed.
Lemma lvE_L : LN_ p = 4 * Lm + 1 /\ LN_ (S p) = 16 * Lm + 5 /\ LN_ (S (S p)) = 64 * Lm + 21 /\ 4 ^ Z.of_nat p = 3 * Lm + 1 /\ 1 <= Lm.
Proof.
  pose proof lvE_p3 as Hp. assert (EL : LN_ p = 4 * Lm + 1).
  { replace p with (S (p - 1)) at 1 by lia. apply LN_S. }
  rewrite !LN_S, EL. pose proof (lin3e17_law.LpN_Z (p - 1)) as E4. replace (S (p - 1)) with p in E4 by lia.
  pose proof (LpN_pos (p - 1)). unfold LN_ in *. repeat split; lia.
Qed.
Lemma lvE_La : 15 * Z.of_nat p <= Lm.
Proof. pose proof lvE_p3 as Hp. pose proof (LpN_16 (p - 1) ltac:(lia)). pose proof (LpN_lin (p - 1)). unfold LN_. lia. Qed.
Theorem cstE :
  UoN (p - 1) = 6 * Lm - 2 /\ UoN p = 24 * Lm + 4 /\ UoN (S p) = 96 * Lm + 24 /\ UoN (S (S p)) = 384 * Lm + 120 /\
  lin3d39_inst.betaN (S p) = - 9 * Z.of_nat p - 10 /\ lin3d39_inst.cAN (p - 1) = 9 * Z.of_nat p + 2 /\
  lin3d39_inst.cAN (S (S p)) = 9 * Z.of_nat p + 26 /\ TN (S (S p)) = 3 * Z.of_nat p + 8 /\ TN (p - 1) = 3 * Z.of_nat p /\
  lin3s2_train.pw2 (p - 1) = 6 * Lm + 2 /\ lin3s2_train.pw2 (S (S p)) = 384 * Lm + 128 /\
  lin3m2_rcfg.KturnF (p - 1) = 6 * Lm - 2 /\ KdmE p = 2 * Lm - 3 * Z.of_nat p + 4 /\
  lin3m2_rcfg.c1F (S p) = 3 * Z.of_nat p + 6 /\ (forall e, mRzF p e = 24 * Lm - 45 * Z.of_nat p - 55 - 15 * e).
Proof.
  pose proof lvE_p3 as Hp. destruct lvE_L as (L0 & L1 & L2 & _).
  destruct (statsE m0 p Hm (lev_p m0 l Hm1 HN HL)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _).
  rewrite (UoN_k (p - 1)), (UoN_k p), (UoN_k (S p)), (UoN_k (S (S p))) by lia.
  rewrite betaN_k, !cAN_k, !TN_k, !pw2_k, KturnF_k. unfold KdmE. rewrite (KdC_k (p - 1)) by lia. rewrite c1F_k.
  replace (S (p - 1)) with p by lia. rewrite A1, A2, A3, A4, A5, A6, A7, A8, L0, L1, L2.
  repeat split; try lia. intro e. rewrite (mRzF_k p e) by lia. rewrite A5, L0. lia.
Qed.
Theorem z15 : 15 * z = - 1392 * E - 90 * Lm - 2310 * a - 708 /\ 64 * ((3 * a + 1) * E) = 3 * Lm + 1 /\ 1 <= E /\ 4096 * E <= 3 * Lm + 1.
Proof.
  destruct (z_closed m0 l Hm1 HN HL k) as [A1 _]. destruct (pw_k m0 l Hm1 HN HL) as [_ Pe]. specialize (Pe He).
  destruct lvE_L as (L0 & _). destruct lvE_pa as [_ A21]. rewrite L0 in Pe.
  assert (E1 : 1 <= E) by (apply (Z.pow_le_mono_r 16 0); lia).
  set (EE := E) in *. set (ae := a * EE) in *.
  replace ((3 * a + 1) * EE) with (3 * ae + EE) in * by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * EE) with (- 3312 * EE - 5760 * ae) in A1 by (unfold ae; ring).
  assert (AE : 21 * EE <= ae) by (unfold ae; apply mul_ge21; lia).
  clearbody EE ae. repeat split; lia.
Qed.
Lemma z_bd : - 61 * Lm - 1540 * a - 480 <= 10 * z /\ z <= - 6 * Lm - 154 * a - 140.
Proof. destruct z15 as (Z1 & _ & E1 & E2). destruct lvE_L as (_ & _ & _ & _ & HL1). lia. Qed.
Theorem eE_val : eE p c k gA gB = z /\ Z.of_N (GsF p c k gA gB) = 96 * Lm + 24 + z.
Proof.
  destruct (levC m0 l Hm1 HN HL) as (EUA & _). destruct cstE as (_ & _ & U1 & _). destruct lvE_L as (L0 & _).
  destruct z_bd as [Z0 Z1]. pose proof lvE_La as La. destruct lvE_pa as [Pa _]. unfold eE, GsF. rewrite EUA, U1, L0. lia.
Qed.
Lemma zB_pred : 4 * zB p c gA gB (k - 1) = - 234 - 770 * a - 96 * Lm - 24 - z.
Proof.
  pose proof (kOf_ge2 m0 l Hm1 HN HL) as Hk. destruct (z_closed m0 l Hm1 HN HL (k - 1)) as [A1 B1].
  destruct (z_closed m0 l Hm1 HN HL k) as [A2 _]. destruct lvE_L as (L0 & _).
  replace (Z.of_nat k) with (Z.succ (Z.of_nat (k - 1))) in A2 by lia. rewrite Z.pow_succ_r in A2 by lia.
  rewrite B1, L0. set (EE := 16 ^ Z.of_nat (k - 1)) in *. set (ae := a * EE) in *.
  replace (- (3312 + 5760 * a) * EE) with (- 3312 * EE - 5760 * ae) in A1 by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * (16 * EE)) with (- 52992 * EE - 92160 * ae) in A2 by (unfold ae; ring).
  set (z1 := zA p c gA gB (k - 1)) in *. set (zz := z) in *. clearbody EE ae z1 zz. lia.
Qed.
Theorem numE :
  mRE p c k gA gB = 24 * Lm - 2070 * a - 595 - 15 * z /\
  eBpF p c k gA gB (eE p c k gA gB) = - 16 * z - 96 * Lm - 2426 * a - 738 /\
  e2E p c k gA gB = - 16 * z - 102 * Lm - 2426 * a - 736 /\
  Z.of_N (hME p c k gA gB) = 48 * z + 312 * Lm + 6864 * a + 2100 /\
  (forall h, st3E p c k gA gB h = - 64 * z - 414 * Lm - 9290 * a - 2836 + Z.of_N h) /\
  st2E p c k gA gB = 64 * z + 24 * Lm + 8934 * a + 2602 /\
  Z.of_N (G2E p c k gA gB) = 64 * z + 408 * Lm + 8934 * a + 2722 /\
  KdmE p = 2 * Lm - 138 * a - 32.
Proof.
  destruct cstE as (U0 & U1 & U2 & U3 & B1 & C0 & C3 & T3 & T0 & W0 & W3 & KT & KD & C1 & MR).
  destruct eE_val as [EE EG]. destruct lvE_pa as [Pa A21]. destruct lvE_L as (L0 & L1 & L2 & F4 & HL1).
  destruct (levC m0 l Hm1 HN HL) as (EUA & EUB & ECA & ECB & _ & _ & _ & EWA & EWB).
  destruct z_bd as [Z0 Z1]. pose proof zB_pred as ZB. pose proof lvE_La as La.
  assert (M1 : mRE p c k gA gB = 24 * Lm - 2070 * a - 595 - 15 * z) by (unfold mRE; rewrite MR, EE; lia).
  assert (M2 : eBpF p c k gA gB (eE p c k gA gB) = - 16 * z - 96 * Lm - 2426 * a - 738).
  { unfold eBpF. rewrite MR, EE, ECB, EWB, L0. lia. }
  assert (M3 : e2E p c k gA gB = - 16 * z - 102 * Lm - 2426 * a - 736).
  { unfold e2E, GBE, GBF. rewrite M2, EUB, U1, KT, L0. lia. }
  assert (M4 : Z.of_N (hME p c k gA gB) = 48 * z + 312 * Lm + 6864 * a + 2100).
  { unfold hME, hMzF, mmemZ. rewrite M3, W0, C0. lia. }
  assert (M5 : forall h, st3E p c k gA gB h = - 64 * z - 414 * Lm - 9290 * a - 2836 + Z.of_N h).
  { intro h. unfold st3E, lin3s2_train.stepZ. rewrite M3, W0, C0. lia. }
  assert (M6 : st2E p c k gA gB = 64 * z + 24 * Lm + 8934 * a + 2602).
  { unfold st2E, lin3s2_train.stepZ, cstepN. rewrite M4, EE, B1, W3, C3, N2Z.inj_mul, LpF_Z, L0. change (Z.of_N 6) with 6. lia. }
  repeat split; try assumption; try lia.
  unfold G2E, G1F. rewrite M6, U3. lia.
Qed.
Local Notation M2 := (S (S (lp l))).
Local Notation G2 := (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Local Notation EV := (EvEF (S (S (lp l))) (lp l) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Theorem frE : Ev (frW M2) = 192 * Lm - 138 * a + 10 /\ Z.of_N (lin3s7_blk.cellsW (frW M2)) = Z.of_nat p + 4.
Proof.
  destruct (statsE m0 p Hm (lev_p m0 l Hm1 HN HL)) as (_ & _ & _ & _ & _ & _ & _ & A8 & _ & _ & _ & _ & EF).
  destruct lvE_L as (_ & _ & _ & F4 & _). pose proof (lev_a4 m0 l Hm1 HN HL) as A4.
  unfold frW. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq. split.
  - rewrite EF, <- A4. replace (Z.of_nat (p + 3)) with (Z.of_nat p + 3) by lia. rewrite Z.pow_add_r, F4 by lia. change (4 ^ 3) with 64. lia.
  - exact A8.
Qed.
Theorem tailE :
  (T0F M2 G2 mod 4 =? 0) = false /\
  T0F M2 G2 = - 64 * z - 216 * Lm - 9072 * a - 2710 /\
  tq (tailF M2 p G2) = (p - 1)%nat /\ tM (tailF M2 p G2) = S M2 /\
  tT (tailF M2 p G2) = - 256 * z - 870 * Lm - 36288 * a - 10842 /\
  Z.of_N (tG (tailF M2 p G2)) = 6 * Lm - 4 /\
  tS (tailF M2 p G2) = 64 * z + 408 * Lm + 8980 * a + 2744.
Proof.
  destruct frE as [EF EC]. destruct numE as (_ & _ & _ & _ & _ & _ & EG & _). destruct lvE_pa as [Pa A21].
  destruct lvE_L as (_ & _ & _ & _ & HL1). destruct z_bd as [Z0 Z1]. pose proof lvE_La as La.
  assert (ET : T0F M2 G2 = - 64 * z - 216 * Lm - 9072 * a - 2710) by (unfold T0F; rewrite EF; lia).
  assert (EM : (T0F M2 G2 mod 4 =? 0) = false).
  { apply Z.eqb_neq. rewrite ET.
    replace (- 64 * z - 216 * Lm - 9072 * a - 2710) with (2 + (- 16 * z - 54 * Lm - 2268 * a - 678) * 4) by ring.
    rewrite Z_mod_plus_full. discriminate. }
  split; [exact EM|]. split; [exact ET|]. unfold tailF. cbv zeta. rewrite EM. cbn [tq tM tT tG tS].
  rewrite EF, EC. assert (EQ : Z.of_N (lin3e0_fastphi.LpF (p - 1)) = Lm) by apply LpF_Z.
  repeat split; lia.
Qed.
Lemma qKz_p : qKz (p - 1 - 1) = 2 * Lm - 92 * a - 30.
Proof.
  destruct lvE_pa as [Pa _]. destruct lvE_L as (_ & _ & _ & F4 & _). unfold qKz.
  replace (S (S (p - 1 - 1))) with p by lia. rewrite F4.
  replace (2 * (3 * Lm + 1) - 32 - 6 * Z.of_nat (p - 1 - 1)) with ((2 * Lm - 92 * a - 30) * 3) by lia.
  apply Z.div_mul. lia.
Qed.
Lemma mul_le_1000 x y : 0 <= x -> y <= 1000 * x -> x * y <= 1000 * (x * x).
Proof. intros. nia. Qed.
Lemma EvE_bd : Lm <= EV /\ EV <= 30736 * 16 ^ Z.of_nat p.
Proof.
  destruct tailE as (_ & _ & Eq & EMt & ETt & _). destruct lvE_L as (_ & _ & _ & F4 & HL1). pose proof lvE_p3 as Hp.
  destruct z_bd as [Z0 Z1]. destruct lvE_pa as [Pa A21]. pose proof lvE_La as La.
  unfold EvEF. cbv zeta. rewrite Eq, EMt, ETt. unfold lin3e55_aoff.EvEo.
  replace (Z.of_nat (S M2 + (p - 1) - 2)) with (2 * Z.of_nat (p - 1) + 2) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (4 ^ 2) with 16.
  replace (Z.of_nat p) with (Z.succ (Z.of_nat (p - 1))) in F4 |- * by lia. rewrite !Z.pow_succ_r in F4 |- * by lia.
  rewrite pow4_sq. set (P4 := 4 ^ Z.of_nat (p - 1)) in *.
  pose proof (mul_le_1000 P4 (- 256 * z - 870 * Lm - 36288 * a - 10842) ltac:(lia) ltac:(lia)) as HM.
  assert (HU0 : 0 <= P4 * (- 256 * z - 870 * Lm - 36288 * a - 10842)) by (apply Z.mul_nonneg_nonneg; lia).
  replace (480 * P4 * (- 256 * z - 870 * Lm - 36288 * a - 10842)) with (480 * (P4 * (- 256 * z - 870 * Lm - 36288 * a - 10842))) by ring.
  set (U := P4 * (- 256 * z - 870 * Lm - 36288 * a - 10842)) in *. assert (HQ : P4 <= P4 * P4) by (clear;nia).
  set (QQ := P4 * P4) in *. clearbody U QQ. split.
  - apply Z.div_le_lower_bound; lia.
  - apply Z.div_le_upper_bound; lia.
Qed.
Theorem aE_val :
  aE p c k gA gB = EV + 64 * z + 416 * Lm + 9072 * a + 2784 /\
  lifeF M2 p G2 = EV + 276 * a + 88 /\ Z.of_nat (lin3m3_ovf.cOvN (M2 + p + 3)) = 4 /\ Z.of_nat (debc (2 * p + 4)) = 4.
Proof.
  destruct tailE as (_ & _ & Eq & EMt & ETt & EGt & ESt). destruct lvE_pa as [Pa A21]. pose proof qKz_p as EK.
  destruct (statsE m0 p Hm (lev_p m0 l Hm1 HN HL)) as (_ & _ & _ & _ & _ & _ & _ & _ & A9 & _ & A11 & A12 & _).
  split; [|split; [|split]].
  - unfold aE, aF. cbv zeta. rewrite Eq, ESt, EGt, EK. lia.
  - unfold lifeF. replace (M2 + p + 3)%nat with (S (2 * p + 4)) by lia. rewrite cells0_k, A9. lia.
  - replace (M2 + p + 3)%nat with (S (2 * p + 4)) by lia. rewrite cOv_k. replace (S (2 * p + 4)) with (2 * p + 5)%nat by lia. rewrite A11, A9. lia.
  - rewrite A12. reflexivity.
Qed.
End Real.
End lin3e72_num.

Module lin3e72_climb.
Import lin3s7_blk lin3e15_psi lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e67_lock lin3e69_lci lin3e69_seq lin3m3_reent
 lin3e55_off lin3e69_stop lin3e55_chk lin3e70_chk lin3d32_climb lin3e72_lev lin3e72_num lin3e72_word.
Local Open Scope Z_scope.
Lemma p16_4 n : 16 ^ Z.of_nat n = 4 ^ Z.of_nat (2 * n).
Proof. replace (Z.of_nat (2 * n)) with (2 * Z.of_nat n) by lia. rewrite Z.pow_mul_r by lia. reflexivity. Qed.
Lemma toN_lt T n : 0 <= T -> T < 4 ^ Z.of_nat n -> (Z.to_N T <? 4 ^ N.of_nat n)%N = true.
Proof. intros H0 H1. apply N.ltb_lt. apply N2Z.inj_lt. rewrite p4_NZ, Z2N.id by lia. exact H1. Qed.
Lemma toN_mod4 T q : 0 <= T -> T = 4 * q -> (Z.to_N T mod 4 =? 0)%N = true.
Proof.
  intros H0 E. apply N.eqb_eq. apply N2Z.inj. rewrite N2Z.inj_mod, Z2N.id by lia. rewrite E, Z.mul_comm. apply Z_mod_mult.
Qed.
Lemma and10 (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : bool) :
  b1 = true -> b2 = true -> b3 = true -> b4 = true -> b5 = true -> b6 = true -> b7 = true -> b8 = true -> b9 = true -> b10 = true ->
  b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10 = true.
Proof. intros. subst. reflexivity. Qed.
Lemma and14 (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : bool) :
  b1 = true -> b2 = true -> b3 = true -> b4 = true -> b5 = true -> b6 = true -> b7 = true -> b8 = true -> b9 = true -> b10 = true ->
  b11 = true -> b12 = true -> b13 = true -> b14 = true ->
  b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10 && b11 && b12 && b13 && b14 = true.
Proof. intros. subst. reflexivity. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation z := (zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation E := (16 ^ Z.of_nat (kOf l)).
Local Notation M2 := (S (S (lp l))).
Local Notation G2 := (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Lemma ev_rt : exists r t, m0 = (2 * r)%nat /\ (1 <= r)%nat /\ k = (t + r + 1)%nat /\ (3 <= t)%nat /\ (2 * k + m0 + 4 = p)%nat /\
  3 * a + 1 = 4 * 16 ^ Z.of_nat r.
Proof.
  pose proof He as He'. apply Nat.even_spec in He'. destruct He' as [r Er]. destruct (kOf_par m0 l ltac:(lia) HN HL) as [_ Kp].
  specialize (Kp He).
  pose proof (lev_am m0 l ltac:(lia) HN HL) as Am. destruct (lvE_pa m0 l Hm He HN HL) as [Pa _].
  exists r, (k - r - 1)%nat. repeat split; try lia.
  pose proof (lev_a4 m0 l ltac:(lia) HN HL) as A4. rewrite A4, Er.
  replace (Z.of_nat (S (2 * r))) with (Z.succ (2 * Z.of_nat r)) by lia. rewrite Z.pow_succ_r, Z.pow_mul_r by lia. reflexivity.
Qed.
Theorem climbE : exists x, climbChk (S p) (eE p c k gA gB + lin3m2_rcfg.c1F (S p)) [Z.of_N (6 * lin3e0_fastphi.LpF p)] (0%nat, []) = Some x.
Proof.
  destruct ev_rt as (r & t & Em & Hr & Ek & Ht & Kp & A4).
  destruct (cstE m0 l Hm He HN HL) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C1 & _).
  destruct (eE_val m0 l Hm He HN HL) as [EE _]. destruct (z15 m0 l Hm He HN HL) as (Z15 & _).
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa _]. destruct (lvE_L m0 l Hm He HN HL) as (L0 & _ & _ & F4 & HL1).
  destruct (gdb_ok _ (cw_gdb m0 t r)) as (N1 & O1 & _). destruct (gdb_ok _ (gdb_snocD _ (cw_gdb m0 t r))) as (_ & O2 & _).
  eexists. apply (climb_one (S p) (cw m0 t r)); try assumption.
  - rewrite cw_len. lia.
  - pose proof (cw_Tv m0 t r) as HT. replace (m0 + 2 * t + 2 * r + 6)%nat with p in HT by lia.
    apply (f_equal Z.of_N) in HT. rewrite !N2Z.inj_add, !N2Z.inj_mul, p4_NZ, !p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EE2 : E = 16 * (16 ^ Z.of_nat t * 16 ^ Z.of_nat r)).
    { rewrite Ek. replace (Z.of_nat (t + r + 1)) with (Z.succ (Z.of_nat t + Z.of_nat r)) by lia.
      rewrite Z.pow_succ_r, Z.pow_add_r by lia. reflexivity. }
    rewrite EE, C1. rewrite F4 in HT. rewrite EE2 in Z15.
    set (YX := 16 ^ Z.of_nat t * 16 ^ Z.of_nat r) in *. set (X := 16 ^ Z.of_nat r) in *. set (TT := Z.of_N (Tv (cw m0 t r))) in *.
    set (zz := z) in *. clearbody YX X TT zz. lia.
  - rewrite N2Z.inj_mul, LpF_Z, L0. cbn [Z.of_N]. lia.
Qed.
Theorem reentE : isS (reentChk (S p) (GsF p c k gA gB) (6 * lin3e0_fastphi.LpF p) (hME p c k gA gB)) = true.
Proof.
  destruct climbE as [x Hx].
  destruct (cstE m0 l Hm He HN HL) as (U0 & U1 & U2 & U3 & B1 & C0 & C3 & T3 & T0 & W0 & W3 & KT & KD & C1 & MR).
  destruct (eE_val m0 l Hm He HN HL) as [EE EG]. destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21].
  destruct (lvE_L m0 l Hm He HN HL) as (L0 & L1 & L2 & F4 & HL1). destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1].
  pose proof (lvE_La m0 l Hm He HN HL) as La. destruct (numE m0 l Hm He HN HL) as (_ & _ & _ & M4 & _ & M6 & _).
  assert (E1 : cstepN (S p) (eE p c k gA gB) (6 * lin3e0_fastphi.LpF p) = 4 * z + 24 * Lm + 414 * a + 124).
  { unfold cstepN. rewrite EE, B1, N2Z.inj_mul, LpF_Z, L0. cbn [Z.of_N]. lia. }
  unfold reentChk. cbv zeta. fold (eE p c k gA gB). rewrite Hx. fold (st2E p c k gA gB).
  rewrite E1, M6, T3, U3.
  replace (4 * z + 24 * Lm + 414 * a + 124 <=? - (3 * Z.of_nat p + 8)) with true by (symmetry; apply Z.leb_le; lia).
  replace (Z.even (4 * z + 24 * Lm + 414 * a + 124)) with true.
  2: { symmetry. replace (4 * z + 24 * Lm + 414 * a + 124) with (2 * (2 * z + 12 * Lm + 207 * a + 62)) by ring. rewrite Z.even_mul. reflexivity. }
  replace (0 <=? 64 * z + 24 * Lm + 8934 * a + 2602 + (384 * Lm + 120)) with true by (symmetry; apply Z.leb_le; lia).
  reflexivity.
Qed.
Lemma win_size : (4 * N.of_nat (2 * p + 4) + 7 <= 4 ^ N.of_nat (m0 + 5))%N /\ (3 * m0 + 20 <= p)%nat.
Proof.
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21]. pose proof (lev_am m0 l ltac:(lia) HN HL) as Am.
  pose proof (lev_a4 m0 l ltac:(lia) HN HL) as A4. split; [|lia].
  apply N2Z.inj_le. rewrite p4_NZ. replace (Z.of_nat (m0 + 5)) with (Z.of_nat (S m0) + 4) by lia.
  rewrite Z.pow_add_r, <- A4 by lia. change (4 ^ 4) with 256. lia.
Qed.
Theorem landE : land0B M2 p (m0 + 5) G2 = true.
Proof.
  destruct ev_rt as (r & t & Em & Hr & Ek & Ht & Kp & A4).
  destruct (frE m0 l Hm He HN HL) as [EF EC]. destruct (numE m0 l Hm He HN HL) as (_ & _ & _ & _ & _ & _ & EG & _).
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21]. destruct (lvE_L m0 l Hm He HN HL) as (L0 & L1 & L2 & F4 & HL1).
  destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1]. pose proof (lvE_La m0 l Hm He HN HL) as La.
  destruct (z15 m0 l Hm He HN HL) as (Z15 & _). destruct win_size as [WS WP].
  assert (ED : Ev (frW M2) - Z.of_N G2 = - 64 * z - 216 * Lm - 9072 * a - 2712) by lia.
  destruct (txV_ok r) as (GV & LV & EW). destruct (gdb_ok _ GV) as (NV & _ & OB).
  assert (HC : (Z.to_N (Ev (frW M2) - Z.of_N G2) mod 4 ^ N.of_nat (S (2 * r + 6)))%N = Tv (txW r)).
  { apply cong_mod; [lia | apply txW_len |].
    pose proof (txW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : 4 ^ Z.of_nat (S (2 * r + 6)) = 16384 * 16 ^ Z.of_nat r).
    { replace (Z.of_nat (S (2 * r + 6))) with (2 * Z.of_nat r + 7) by lia. rewrite Z.pow_add_r, Z.pow_mul_r by (clear;lia). change (4 ^ 2) with 16. change (4 ^ 7) with 16384. ring. }
    replace (15 * (Ev (frW M2) - Z.of_N G2 - Z.of_N (Tv (txW r)))) with (89088 * E + 840 * 4 ^ Z.of_nat p + (-12) * 4 ^ Z.of_nat (S (2 * r + 6))).
    2: { rewrite EP, F4, ED. set (X := 16 ^ Z.of_nat r) in *. set (TV := Z.of_N (Tv (txW r))) in *. set (EE := E) in *. set (zz := z) in *.
         clearbody X TV EE zz. lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|]; apply Z.divide_mul_r.
    - rewrite p16_4. apply p4_dvd. clear - Em Kp WP;lia.
    - apply p4_dvd. clear - Em WP;lia.
    - apply Z.divide_refl. }
  rewrite EW in HC.
  destruct (win_mod _ _ _ _ _ HC ltac:(lia) NV ltac:(discriminate)) as [WL WD]. rewrite LV in WL, WD.
  replace (m0 + 5)%nat with (S (2 * r + 4)) by (clear - Em;lia).
  unfold land0B. cbv zeta. apply and10.
  - apply Z.leb_le. clear - A21 EF EG Z1;lia.
  - apply (toN_mod4 _ (- 16 * z - 54 * Lm - 2268 * a - 678)); (first [clear - EF EG Pa Z15;lia | clear - A21 EF EG Hm Z0 Z1; lia | lia]).
  - apply toN_lt; [(clear - A21 EF EG Z1;lia)|]. replace (Z.of_nat (S M2)) with (Z.of_nat p + 3) by lia. rewrite Z.pow_add_r, F4 by (clear;lia). change (4 ^ 3) with 64. (clear - EF Pa;lia).
  - reflexivity.
  - apply Nat.leb_le. (clear - Em WP;lia).
  - exact WD.
  - rewrite WL. exact OB.
  - apply N.leb_le. replace (S (2 * r + 4)) with (m0 + 5)%nat by (clear - Em;lia). (clear - WS;lia).
  - reflexivity.
  - apply N.leb_le. (clear - EG La Pa Z0;lia).
Qed.
(* The high digits fix the size. Only the suffix after the leading A
   is inspected by the offset test. *)
Lemma off_word r M T G g w x v :
  m0 = (2*r)%nat -> (p+2<=M<=p+3)%nat ->
  gdb (x::v) = true -> length v = (2*r+5)%nat -> w = [lin3k_phi.pA] ++ x::v -> x <> lin3k_phi.pA ->
  (4 ^ Z.of_nat (S (2*r+7)) | 15 * (T - Z.of_N (Tv w))) ->
  4 ^ Z.of_nat M + 4 ^ Z.of_nat p <= T < 4 ^ Z.of_nat (S M) ->
  (6<=G)%N -> (4100<=g)%N -> offB (p-1) M (m0+5) (m0+6) T G g = true.
Proof.
  intros Em BM GV LV EW X D [L U] B Hg.
  destruct win_size as [WS WP]. destruct (gdb_ok _ GV) as (NV & _ & OB).
  assert (P : 4 ^ Z.of_nat p <= 4 ^ Z.of_nat M) by (apply Z.pow_le_mono_r;lia).
  assert (HT : 0 <= T) by (pose proof (Z.pow_nonneg 4 (Z.of_nat p) ltac:(lia));lia).
  assert (H2 : (2 * 4 ^ N.of_nat p <= Z.to_N T)%N).
  { apply N2Z.inj_le. rewrite N2Z.inj_mul, p4_NZ, Z2N.id by lia. cbn [Z.of_N]. lia. }
  assert (HC : (Z.to_N T mod 4 ^ N.of_nat (S (2*r+7)))%N = Tv w).
  { apply cong_mod; [exact HT|rewrite EW;cbn [app length];lia|exact D]. }
  destruct (off_win _ p _ _ H2 HC ltac:(clear - Em WP;lia)) as [Hx Hx4]. rewrite EW in Hx.
  destruct (win_mod _ _ _ _ _ Hx ltac:(clear - LV;lia) NV X) as [WL WD].
  replace (S (length v)) with (m0+6)%nat in WL,WD by (clear - Em LV;lia).
  clear HC Hx NV D EW GV.
  unfold offB. cbv zeta. replace (S (p-1)) with p by (clear - WP;lia). apply and14.
  - apply Z.leb_le. exact HT.
  - apply N.leb_le. exact H2.
  - apply Nat.leb_le. clear - WP BM. lia.
  - apply Nat.leb_le. clear - WP BM. lia.
  - apply Nat.leb_le. clear - WP BM. lia.
  - apply Nat.leb_le. clear - WP BM. lia.
  - apply N.leb_le. clear - WS WP BM. lia.
  - apply N.eqb_eq. exact Hx4.
  - exact WD.
  - rewrite WL. exact OB.
  - apply N.leb_le. clear - L HT. apply N2Z.inj_le. rewrite N2Z.inj_add, !p4_NZ, Z2N.id by lia.
    assert (4 ^ Z.of_nat (p-1) <= 4 ^ Z.of_nat p) by (apply Z.pow_le_mono_r;lia). lia.
  - exact (toN_lt _ _ HT U).
  - apply N.leb_le. exact B.
  - apply N.leb_le. exact Hg.
Qed.
Lemma offE0 T G g : T = - 256 * z - 870 * Lm - 36288 * a - 10842 -> Z.of_N G = 6 * Lm - 4 -> (4100 <= g)%N ->
  offB (p - 1) (S M2) (m0 + 5) (m0 + 6) T G g = true.
Proof.
  intros ET EG Hg. destruct ev_rt as (r & t & Em & Hr & Ek & Ht & Kp & A4).
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21]. destruct (lvE_L m0 l Hm He HN HL) as (L0 & L1 & L2 & F4 & HL1).
  destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1]. pose proof (lvE_La m0 l Hm He HN HL) as La.
  destruct (z15 m0 l Hm He HN HL) as (Z15 & _).
  destruct (ttV_ok r) as (GV & LV & EW).
  refine (off_word r (S M2) T G g _ _ _ Em ltac:(clear;lia) GV LV EW ltac:(discriminate) _ _ _ Hg).
  - pose proof (ttW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : 4 ^ Z.of_nat (S (2 * r + 7)) = 65536 * 16 ^ Z.of_nat r).
    { replace (Z.of_nat (S (2 * r + 7))) with (2 * Z.of_nat r + 8) by lia. rewrite Z.pow_add_r, Z.pow_mul_r by (clear - A4 Ek Em HT Hm Hr Kp Pa;lia). change (4 ^ 2) with 16. change (4 ^ 8) with 65536. ring. }
    replace (15 * (T - Z.of_N (Tv (ttW r)))) with (356352 * E + 3330 * 4 ^ Z.of_nat p + (-12) * 4 ^ Z.of_nat (S (2 * r + 7))).
    2: { rewrite EP, F4, ET. set (X := 16 ^ Z.of_nat r) in *. set (TV := Z.of_N (Tv (ttW r))) in *. set (EE := E) in *. set (zz := z) in *.
         clearbody X TV EE zz. lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|]; apply Z.divide_mul_r.
    + rewrite p16_4. apply p4_dvd. lia.
    + apply p4_dvd. lia.
    + apply Z.divide_refl.
  - replace (Z.of_nat (S M2)) with (Z.of_nat p + 3) by (clear; lia).
    replace (Z.of_nat (S (S M2))) with (Z.of_nat p + 4) by (clear; lia).
    rewrite !Z.pow_add_r, F4 by (clear; lia).
    change (4 ^ 3) with 64. change (4 ^ 4) with 256. lia.
  - clear - EG HL1 La Pa A21 Z0 Z1. lia.
Qed.
Theorem offAllE g : (4100 <= g)%N -> offAllB M2 p (m0 + 5) (m0 + 5) (m0 + 6) G2 g = true.
Proof.
  intro Hg. destruct (tailE m0 l Hm He HN HL) as (EM & _ & Eq & EMt & ETt & EGt & _).
  pose proof (lvE_p3 m0 l Hm He HN HL) as Hp.
  unfold offAllB. cbv zeta. rewrite EM, landE, Eq, EMt, (offE0 _ _ g ETt EGt Hg).
  replace (Nat.leb 2 p) with true by (symmetry; apply Nat.leb_le; lia). reflexivity.
Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e72_climb.
