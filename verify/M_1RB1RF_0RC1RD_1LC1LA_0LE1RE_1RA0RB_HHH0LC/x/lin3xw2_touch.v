From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d26_debris lin3c2_coll lin3d25_train lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e51_blife lin3e51_wake lin3e51_wakef lin3e54_wake0 lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e93_hd0 lin3e93_frz lin3e98_frz0 lin3e107_frzv lin3e126_frz2 lin3w58_life lin3w58_desc lin3xs8_lad.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xw2_touch: a register on KE at residue 0 in front of ANY object that it touches once (hypothesis TOUCH): the two register laws, head digit h (one digit) and no digit.  They are lin3xi3_desc.coll_law and
   lin3e133_frzb.frozen_tE_g0_law_nil with the object abstract.  touchL: the object `short frozen word fzB p, too little room g1, older word` is such an object at EVERY rung of the ladder:
   the small register that wakes finishes i levels, dies at level q = p - i and refreezes there.  i = 0 is lin3xi3_desc.touchE.  No level, no route, no register margin.
   Not a statement that the machine never halts. *)
Section Touch.
Variables (obj beh : side -> side) (N : nat).
Hypothesis TOUCH : forall D K l n r, sweepE [3] (enc D) = End (stkL K) ->
  cfgR l n (enc (2 :: D)) (tc tE *> obj r) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K ++ [0])) ([S0]^^N *> beh r).
Theorem touch_hd h X : h <= 1 -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf0 (length X)) + 1) + 12 * Z.of_nat (length X) + 16 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf0 (length X) + 1) + 12 * length X + 12 <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * Eh [h] X - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf0 (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> obj r) -[tm]->+ cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof.
  intros Hh HX HS HR. destruct (hd1_string h X Hh HX) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  assert (F1 : (0 <= fst (st (0%nat :: K2)))%Z) by (h01 h; lia).
  destruct (dn_f0 2 ltac:(lia) (Nfz 2) (frz_room0 2) K2 (length X) B1 F1 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (0 :: K2) ++ [0]) <= mf0 (length X)) by (unfold mf0; rewrite LK in I3; nia).
  destruct (finish tE [] (rev (0 :: K2) ++ [0]) (mf0 (length X)) (1 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(h01 h; lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), cf. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_progress_trans; [apply R1|].
  eapply progress_evstep_trans; [exact (TOUCH D' (0 :: K2) l (3 * j + n) r B6)|].
  replace (N) with (cf + (N - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
Theorem touch_nil X : 1 <= length X -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf0 (length X)) + 1) + 32 * Z.of_nat (length X) + 12 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf0 (length X) + 1) + 32 * length X + 8 <= N ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * Eh [] X - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf0 (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> obj r) -[tm]->+ cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof.
  intros LX HE HS HR. pose proof (Inv_dg0 X HE) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  destruct (dn_f0 2 ltac:(lia) (Nfz 2) (frz_room0 2) K2 (length X) B1 ltac:(lia) B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (0 :: K2) ++ [0]) <= mf0 (length X)) by (unfold lin3e98_frz0.mf0; rewrite LK in I3; nia).
  destruct (finish2c tE (rev (0 :: K2) ++ [0]) (mf0 (length X)) (length X) (or_introl eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) LX ltac:(lia)) as (h & Z & k & cf & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + 1 + j), cf. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [] X) with (enc (2 :: dg X ++ [0])). eapply evstep_progress_trans; [apply R1|].
  eapply progress_evstep_trans; [exact (TOUCH D' (0 :: K2) l (3 * j + n) r B6)|].
  replace (N) with (cf + (N - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
End Touch.
(* the ladder: the first blank and what stands behind it *)
Definition lfst (q e i : nat) : nat := match i with O => 3 * e + 20 | S _ => 6 * Lp (q + i) end.
Definition lnxt (q P1 e g i : nat) (r : side) : side := match i with O => lend q P1 e g r | S j => lbeh q P1 e g j r end.
Lemma lbody_eq q P1 e g i r : lbody q P1 e g i r = [S0]^^(lfst q e i) *> lnxt q P1 e g i r.
Proof. destruct i; reflexivity. Qed.
Section Rung.
Variables (q P1 e g i : nat) (Y : list rt).
Hypothesis Hq : 2 <= q.
Hypothesis HE : bandE q e.
Hypothesis HP : q + i + 1 <= P1.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO (q + i) (2 * Lp (q + i) - 1)).
Variable g1 : nat.
Hypothesis Hg1 : g1 + rl (Tp :: T1 :: Y) = E q e i + 4 * (q + i) + 12.
Lemma walk_any D W : D <> [] -> walk (2 :: stk D) (Tp :: W) = Some (enc (inc_head (D ++ [0])) ++ W).
Proof.
  intro HD. change (2 :: stk D) with ((0 + 2) :: stk D). rewrite <- stk_snoc.
  rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity.
Qed.
Lemma life_walkI D l m r : D <> [] ->
  CBr (base l m) (stk D) [] ([S1]^^7 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [0]))) (lbody q P1 e g i r).
Proof.
  intro HD. pose proof (Lp_ge5 (q + i) ltac:(lia)) as HL.
  destruct (conjO (q + i) (2 * Lp (q + i) - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp (q + i) - 1 - 1) with (2 * Lp (q + i) - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1. cbn [tlen tc length] in C1. rewrite <- EY in C1, Hc.
  pose proof (clO_le (q + i) (2 * Lp (q + i) - 2)) as BD. unfold clO in BD.
  pose proof (room_e q e Hq HE i) as PB.
  set (r1 := g1 - c). assert (EN : g1 = c + r1) by (unfold r1; lia).
  eapply evstep_trans; [apply contact7z|].
  rewrite EN, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls (base l m) (2 :: stk D)) 2) Y tE _ tE c _ Hc)|].
  eapply evstep_trans; [exact (deep_life q P1 e g Hq HE i r1 HP ltac:(unfold clO, r1; lia) (base l m) (2 :: stk D) r)|].
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ (walk_any D (lwt q e i) HD) (ex_intro _ _ (or_intror eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app. erewrite rs_lwt by eassumption. apply evstep_refl.
Qed.
Lemma touchL D K l n r : sweepE [3] (enc D) = End (stkL K) ->
  cfgR l n (enc (2 :: D)) (tc tE *> [S1]^^7 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K ++ [0])) ([S0]^^(lfst q e i) *> lnxt q P1 e g i r).
Proof.
  intro HS. rewrite <- lbody_eq. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|]. rewrite stkL_stk.
  eapply evstep_trans; [apply (life_walkI (1 :: rev K) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
End Rung.
