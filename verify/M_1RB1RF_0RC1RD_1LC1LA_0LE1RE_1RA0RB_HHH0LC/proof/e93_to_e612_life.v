(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Streams.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret
 d28_to_d44_partial d40_to_r20_jumpc e12_to_e17_bval e22_to_e122_dig e27_to_xv8_fall e48_to_e88_norm e51_to_e111_item e51_to_e93_frz e54_to_zg_touch
 e82_to_e90_run e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res s_collision_to_shed.
From L3 Require lin3e126_frz2 lin3e90_endv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e107_cons.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump Streams.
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
End lin3e107_cons.

Module lin3e107_frzt.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word
 lin3e88_dec lin3c2_coll lin3e51_blife lin3e51_wake lin3e51_wakef lin3e66_t1w lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0
 lin3e93_frz lin3zg_touch.
Local Open Scope nat_scope.
Section FrzT.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Theorem frozen_t1_g3_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 40 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 18 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 3) - 34 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^3 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc t1 *> [S0]^^(6 * Lp p - 6 - c) *> fbehind p g r).
Proof. exact (touch1_hd 1 _ _ _ _ ltac:(lia) (frozen_dies p N g Hp HN) h X). Qed.
Theorem frozen_t1_g3_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 36 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 14 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 3) - 34 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^3 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc t1 *> [S0]^^(6 * Lp p - 6 - c) *> fbehind p g r).
Proof. exact (touch1_nil 1 _ _ _ _ ltac:(lia) (frozen_dies p N g Hp HN) X). Qed.
End FrzT.
End lin3e107_frzt.

Module lin3e93_nil.
Import lin3r_rules lin3t_round lin3k_phi lin3c3_marker lin3d28_dd lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj lin3e88_dec lin3e90_inv
 lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endd lin3e93_hd0.
Local Open Scope nat_scope.
Theorem marker_V_g1_law_nilc X : 2 <= length X -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mq (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) + 4)%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - 1) + 3 + 2 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mq (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^1 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc t1 *> r).
Proof.
  intros LX HE HS. assert (HX : X <> []) by (intro E; subst X; cbn in LX; lia). destruct (snoc_ex X HX) as (u & y & EX).
  pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  assert (ED : dg X ++ [0] = (dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4.
  destruct (preV_core [] (dg u ++ [phi_ y]) (plo y) 1 (length X) ltac:(constructor) (plo_le y) ltac:(lia) S1 S2)
    as (j & l & K1c & B' & lo' & Hl & B1 & B2 & B3 & B4 & EM & R1).
  assert (LK : length K1c + 1 = 2 * length X).
  { rewrite B3, EX, !length_app, dg_len. cbn [length]. lia. }
  rewrite <- B2 in S3, S4. pose proof (p4pos (length X)) as HP4.
  destruct (dn_v1 l K1c (length X) Hl B1 ltac:(lia) B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K1c ++ [l + 2]) <= mq (length X)) by (unfold mq; nia).
  destruct X as [|x0 X']; [congruence|]. cbn [length] in *. rewrite p4S in *.
  destruct (finish2c t1 (rev K1c ++ [l + 2]) (mq (S (length X'))) (length X') (or_intror eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (h & Z & k & c & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + 1 + j), c. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [lia|].
  split; [unfold Eh, hv; rewrite A3; cbn [length]; rewrite !p4S; lia|]. split; [lia|].
  intros l0 n r. specialize (R1 l0 n ([S0]^^1 *> mk6 *> [S0]^^c *> r)). cbn [app] in R1.
  rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc. eapply evstep_trans; [exact R1|].
  cbn [vdg vT vc] in EM.
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j + n) ([S0]^^c *> r) EM) as RC. cbn [lpow Str_app] in RC.
  eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by (clear;lia). apply (R l0 (3 + (3 * j + n)) r).
Qed.
Theorem endword_t1_Dd_g0_law_nilc X : (0 <= Ew X)%Z ->
  (32 * Ew X + 4 * (Z.of_nat (md (length X)) + 1) + 32 * Z.of_nat (length X) + 124 <= 128 * 4 ^ Z.of_nat (length X))%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh [h] Z + Z.of_nat c = -32 * Eh [] X - 48 + 64 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (md (length X) + 1) + 32 * length X + 76 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc tE *> r).
Proof.
  intros HE HS. pose proof (Inv_dg0 X HE) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) t1 S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (dn_t1Dd0 K2 (length X) B1 ltac:(lia) ltac:(lia) B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K2 ++ [0; 0; 0; 0; 2; 0]) <= md (length X)) by (unfold md; rewrite LK in I3; nia).
  destruct (finish2c tE (rev K2 ++ [0; 0; 0; 0; 2; 0]) (md (length X)) (2 + length X) (or_introl eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia)
              ltac:(lia))
    as (h & Z & k & cf & Hh & A1 & A2 & A3 & A4 & A5 & R).
  rewrite Nat2Z.inj_add, Z.pow_add_r in A4 by lia. change (4 ^ Z.of_nat 2)%Z with 16%Z in A4.
  exists h, Z, (k + 1 + j), (4 + cf). split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3; cbn [length Nat.add]; rewrite !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [] X) with (enc (2 :: dg X ++ [0])). eapply evstep_trans; [apply R1|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l (3 * j + n) ([S0]^^cf *> r) (oc_t1Dd0 D' K2 B6)) as RC. cbn [after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) r).
Qed.
Theorem endword_t1_Dd_g2_law_nilc X : (8 <= Ew X)%Z ->
  (32 * Ew X + 4 * (Z.of_nat (md (length X)) + 1) + 32 * Z.of_nat (length X) + 124 <= 128 * 4 ^ Z.of_nat (length X))%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh [h] Z + Z.of_nat c = -32 * (Eh [] X - 2) - 48 + 64 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (md (length X) + 1) + 32 * length X + 76 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^2 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc tE *> r).
Proof.
  intros HE HS. pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) t1 S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  assert (LX : 1 <= length X) by (destruct X; [cbn in HE; lia|cbn; lia]).
  destruct K2 as [|b K3]; [cbn [length] in LK; lia|]. cbn [length] in LK.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (dn_t1Dd2 b K3 (length X) B1 ltac:(lia) ltac:(lia) B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (S b :: K3) ++ [1; 0; 0; 0; 2; 0]) <= md (length X)) by (unfold md; (clear - HE I3 LK S3 S4;nia)).
  destruct (finish2c tE (rev (S b :: K3) ++ [1; 0; 0; 0; 2; 0]) (md (length X)) (2 + length X) (or_introl eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia)
              ltac:(lia))
    as (h & Z & k & cf & Hh & A1 & A2 & A3 & A4 & A5 & R).
  rewrite Nat2Z.inj_add, Z.pow_add_r in A4 by (clear - LX;lia). change (4 ^ Z.of_nat 2)%Z with 16%Z in A4.
  exists h, Z, (k + 1 + j), (4 + cf). split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3; cbn [length Nat.add]; rewrite !p4S; h01 h; (clear - A4 I2 S3 S4;lia)|]. split; [lia|].
  intros l n r. change (regP [] X) with (enc (2 :: dg X ++ [0])). eapply evstep_trans; [apply R1|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l (3 * j + n) ([S0]^^cf *> r) (oc_t1Dd2 D' b K3 B6)) as RC. cbn [after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) r).
Qed.
End lin3e93_nil.

Module lin3e107_cfold.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d28_dd lin3e50_btrain lin3e15_psi lin3e17_abs
 lin3e17_val lin3e17_law lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj lin3e88_norm lin3e88_dec lin3e88_pure lin3e51_wake lin3e51_wakef lin3e51_vbf
 lin3e51_sweepv lin3e90_mark lin3e90_v1 lin3e90_endw lin3e90_endv lin3e90_endd lin3e90_res lin3e93_hd0 lin3e93_nil lin3e93_frz lin3e93_sweep
 lin3e107_frzt lin3e107_frzv lin3e107_sweep lin3e107_cons.
Local Open Scope nat_scope.
Definition cl (k : kd) (Hd : list nat) (W : list ps) : nat := rl (rin (isV k) Hd W) + tlen (tin (isV k) (kT k) W).
Definition clS (s : sst) (W : list ps) : nat := let '(k, Hd, _, _) := s in cl k Hd W.
Lemma conserve_K k Hd W n (A : list sym) k' Hd' W' n' (B : list sym) :
  (forall l r, cfgK k Hd W l n (A *> r) -[tm]->* cfgK k' Hd' W' l n' (B *> r)) ->
  n' + cl k' Hd' W' + length B = n + cl k Hd W + length A.
Proof.
  intro H.
  assert (H' : forall l r, cfgR l n (rin (isV k) Hd W) ((tc (tin (isV k) (kT k) W) ++ A) *> r) -[tm]->*
                           cfgR l n' (rin (isV k') Hd' W') ((tc (tin (isV k') (kT k') W') ++ B) *> r)).
  { intros l r. rewrite !Str_app_assoc. apply H. }
  apply conserve_R in H'. rewrite !length_app in H'. unfold cl, tlen. change Sym with sym in *. lia.
Qed.
Lemma pure_mk_cl k Hd X g x : inOK (isV k) (kT k) X -> pureC (isV k) (kT k) g = Some x -> cl k Hd (X ++ [x]) = cl k Hd X + g + 6.
Proof.
  intros HI HP.
  assert (CQ : forall l r, cfgK k Hd X l 0 (([S0]^^g ++ mk6) *> r) -[tm]->* cfgK k Hd (X ++ [x]) l 0 ([] *> r)).
  { intros l r. rewrite Str_app_assoc. exact (eq_rect _ (fun c => c -[tm]->* _) (evstep_refl _ _) _ (eq_sym (pure_mk k Hd X g x l 0 r HI HP))). }
  apply conserve_K in CQ. rewrite length_app, len_p1 in CQ. cbn [length mk6] in CQ. change Sym with sym in *. lia.
Qed.
Lemma pure_end_cl Hd X g o S vo : pureO o g = Some (S, vo) ->
  cl (if vo then KV else K1) Hd (X ++ S) = cl KE Hd X + g + length (ocells o).
Proof.
  intro HP.
  assert (CQ : forall l r, cfgK KE Hd X l 0 (([S0]^^g ++ ocells o) *> r) -[tm]->* cfgK (if vo then KV else K1) Hd (X ++ S) l 0 ([] *> r)).
  { intros l r. rewrite Str_app_assoc. unfold cfgK. cbn [isV kT rin tin].
    pose proof (pure_end Hd X g o S vo l 0 r HP) as PP. destruct vo; exact (eq_rect _ (fun c => c -[tm]->* _) (evstep_refl _ _) _ (eq_sym PP)). }
  apply conserve_K in CQ. rewrite length_app, len_p1 in CQ. cbn [length] in CQ. change Sym with sym in *. lia.
Qed.
Fixpoint trainL (Hs : list nat) : list sym := match Hs with [] => [] | H :: t => mk6 ++ [S0]^^H ++ trainL t end.
Lemma trainR_L Hs r : trainR Hs r = trainL Hs *> r.
Proof. induction Hs as [|H t IH]; [reflexivity|]. cbn [trainR trainL]. rewrite IH, !Str_app_assoc. reflexivity. Qed.
Fixpoint tlenN (hs : list N) : nat := match hs with [] => 0 | h :: t => (6 + N.to_nat h) + tlenN t end.
Lemma trainL_len hs : length (trainL (map N.to_nat hs)) = tlenN hs.
Proof. induction hs as [|h t IH]; [reflexivity|]. cbn [map trainL tlenN]. rewrite !length_app, len_p1, IH. reflexivity. Qed.
Definition fzBL (p x : nat) : list sym := [S1]^^7 ++ flat (T1 :: fzr p) ++ [S0]^^x.
Lemma fzB_L p x r : fzB p ([S0]^^x *> r) = fzBL p x *> r.
Proof. unfold fzB, fzBL. rewrite rs_flat, !Str_app_assoc. reflexivity. Qed.
Definition fbL (p g : nat) : list sym := trainL (dts p) ++ Db ++ [S0]^^g.
Lemma fbehind_L p g r : fbehind p g r = fbL p g *> r.
Proof. unfold fbehind, fbL. rewrite trainR_L, !Str_app_assoc. reflexivity. Qed.
Lemma fbL_len p g : length (fbL p g) = tlenN (dtsN p) + (14 + g).
Proof. unfold fbL. rewrite !length_app, len_p1, <- dts_dtsN, trainL_len. reflexivity. Qed.
Lemma landingC k Hd q Iv W G : Rep (k, Hd, q, Iv) W G -> (0 <= lval Hd q Iv)%Z ->
  exists X, X <> [] /\ length X = q /\ (Eh Hd X = Iv + Z.of_nat (bres Iv))%Z /\ (Ew X = lval Hd q Iv)%Z /\ forall l n r, exists n',
    cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd X l n' ([S0]^^(bres Iv) *> r) /\
    n' + cl k Hd X + bres Iv = n + cl k Hd W + N.to_nat G.
Proof.
  intros (Hne & L & HH & HE) HL. unfold lval in *; rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *. destruct (bres_spec Iv) as (d & Ed & Hb). destruct (Eh4 Hd W) as [a Ea].
  set (m := Z.to_nat (a + d)). assert (Em : (Z.of_nat m = a + d)%Z) by (unfold m; lia).
  assert (EG : N.to_nat G = 4 * m + bres Iv) by lia.
  assert (EW : (Ew W = Eh Hd W + hv Hd * 4 ^ Z.of_nat (S q))%Z) by (unfold Eh; rewrite L; lia).
  destruct (jump_any (isV k) (kT k) Hd m W HH (inOK_k k W Hne) Hne ltac:(lia)) as (j & Ej & Lj & _ & R).
  exists (itw j W). split; [exact (ne_len' W _ Hne Lj)|]. split; [lia|]. split; [unfold Eh; rewrite Lj, L; lia|]. split; [lia|].
  assert (RR : forall l n r, cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd (itw j W) l (3 * j + n) ([S0]^^(bres Iv) *> r)).
  { intros l n r. unfold cfgK. rewrite EG, zsplit. apply R. }
  intros l n r. exists (3 * j + n). split; [apply RR|].
  pose proof (conserve_K k Hd W n ([S0]^^(N.to_nat G)) k Hd (itw j W) (3 * j + n) ([S0]^^(bres Iv)) (fun l0 r0 => RR l0 n r0)) as CQ.
  rewrite !len_p1 in CQ. exact CQ.
Qed.
Lemma norm_stepC k Hd (q : nat) (Iv : Z) W G k' Hd' q' F cb (h : N) (mid : side -> side) (M : list sym) (X : list ps) :
  (forall r, mid r = M *> r) ->
  (forall l n r, exists n', cfgK k Hd W l n ([S0]^^(N.to_nat G) *> mid r) -[tm]->* cfgK k Hd X l n' ([S0]^^(bres Iv) *> mid r) /\
                            n' + cl k Hd X + bres Iv = n + cl k Hd W + N.to_nat G) ->
  (Z.of_nat cb <= Z.of_N h)%Z ->
  (exists Z kk c, Z <> [] /\ length Z = q' /\ hok Hd' = true /\ (Eh Hd' Z + Z.of_nat c = F)%Z /\ c <= cb /\
     forall l n r, cfgK k Hd X l n ([S0]^^(bres Iv) *> mid ([S0]^^c *> r)) -[tm]->* cfgK k' Hd' Z l (3 * kk + n) r) ->
  (forall c r, mid ([S0]^^(N.to_nat h) *> r) = mid ([S0]^^c *> [S0]^^(N.to_nat h - c) *> r) \/ N.to_nat h < c) ->
  forall l n r, exists W' G' n', Rep (k', Hd', q', F - Z.of_N h)%Z W' G' /\
    cfgK k Hd W l n ([S0]^^(N.to_nat G) *> mid ([S0]^^(N.to_nat h) *> r)) -[tm]->* cfgK k' Hd' W' l n' ([S0]^^(N.to_nat G') *> r) /\
    n' + cl k' Hd' W' + N.to_nat G' = n + cl k Hd W + N.to_nat G + (length M + N.to_nat h).
Proof.
  intros HM R Hcb (Zw & kk & c & HZne & LZ & HH' & EF & Hc & RL) HMd l n r.
  exists Zw, (h - N.of_nat c)%N. destruct (HMd c r) as [EM|EM]; [|lia]. rewrite EM.
  destruct (R l n ([S0]^^c *> [S0]^^(N.to_nat h - c) *> r)) as (n' & R' & EQ). exists (3 * kk + n'). split; [|split].
  - unfold Rep; cbv beta iota zeta. split; [exact HZne|]. split; [exact LZ|]. split; [exact HH'|]. lia.
  - eapply evstep_trans; [exact R'|]. replace (N.to_nat (h - N.of_nat c)) with (N.to_nat h - c) by lia. apply RL.
  - assert (RC : forall l0 r0, cfgK k Hd X l0 n' (([S0]^^(bres Iv) ++ M ++ [S0]^^c) *> r0) -[tm]->* cfgK k' Hd' Zw l0 (3 * kk + n') ([] *> r0)).
    { intros l0 r0. rewrite !Str_app_assoc, <- HM. apply RL. }
    apply conserve_K in RC. rewrite !length_app, !len_p1 in RC. cbn [length] in RC. change Sym with sym in *. lia.
Qed.
Lemma fin_stepC k Hd (Iv : Z) W G k' Hd' q' (F : Z) (room cb : nat) (X : list ps) (obj beh : side -> side) (Mo Mb : list sym) :
  (forall r, obj r = Mo *> r) -> (forall r, beh r = Mb *> r) ->
  (forall l n r, exists n', cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd X l n' ([S0]^^(bres Iv) *> r) /\
                            n' + cl k Hd X + bres Iv = n + cl k Hd W + N.to_nat G) ->
  cb <= room ->
  (exists Z kk c, Z <> [] /\ length Z = q' /\ hok Hd' = true /\ (Eh Hd' Z + Z.of_nat c = F)%Z /\ c <= cb /\
     forall l n r, cfgK k Hd X l n ([S0]^^(bres Iv) *> obj r) -[tm]->* cfgK k' Hd' Z l (3 * kk + n) ([S0]^^(room - c) *> beh r)) ->
  forall l n r, exists W' G' n', Rep (k', Hd', q', F - Z.of_nat room)%Z W' G' /\
    cfgK k Hd W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgK k' Hd' W' l n' ([S0]^^(N.to_nat G') *> beh r) /\
    n' + cl k' Hd' W' + N.to_nat G' + length Mb = n + cl k Hd W + N.to_nat G + length Mo.
Proof.
  intros HMo HMb R Hcb (Z & kk & c & HZne & LZ & HH' & EF & Hc & RL) l n r.
  destruct (R l n (obj r)) as (n' & R' & EQ).
  exists Z, (N.of_nat (room - c)), (3 * kk + n'). split; [|split].
  - unfold Rep; cbv beta iota zeta. split; [exact HZne|]. split; [exact LZ|]. split; [exact HH'|]. lia.
  - rewrite Nat2N.id. eapply evstep_trans; [exact R'|]. apply RL.
  - assert (RC : forall l0 r0, cfgK k Hd X l0 n' (([S0]^^(bres Iv) ++ Mo) *> r0) -[tm]->* cfgK k' Hd' Z l0 (3 * kk + n') (([S0]^^(room - c) ++ Mb) *> r0)).
    { intros l0 r0. rewrite !Str_app_assoc, <- HMo, <- HMb. apply RL. }
    apply conserve_K in RC. rewrite !length_app, !len_p1 in RC. rewrite Nat2N.id. change Sym with sym in *. lia.
Qed.
Theorem vmkC_ok s h s' W G : vmk s h = Some s' -> Rep s W G ->
  forall l n r, exists W' G' n', Rep s' W' G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
    n' + clS s' W' + N.to_nat G' = n + clS s W + N.to_nat G + (6 + N.to_nat h).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV HR. pose proof HR as (Hne & LW & HH & HE).
  destruct (bres_spec Iv) as (d & Ed & Hb). unfold vmk in HV. cbn [cfgS clS].
  assert (PURE : forall x, pureC (isV k) (kT k) (bres Iv) = Some x -> edg x = (1 - Z.of_nat (bres Iv))%Z -> (0 <= lval Hd q Iv)%Z ->
            s' = (k, Hd, S q, 4 * Iv + 4 - Z.of_N h)%Z ->
            forall l n r, exists W' G' n', Rep s' W' G' /\
              cfgK k Hd W l n ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
              n' + clS s' W' + N.to_nat G' = n + cl k Hd W + N.to_nat G + (6 + N.to_nat h)).
  { intros x HP Hx HL -> l n r. destruct (landingC k Hd q Iv W G HR HL) as (X & HXne & LX & EX & _ & R).
    destruct (R l n (mk6 *> [S0]^^(N.to_nat h) *> r)) as (n' & R' & EQ). exists (X ++ [x]), h, n'. split; [|split].
    - unfold Rep; cbv beta iota zeta. split; [apply snoc_ne|]. split; [rewrite length_app; cbn [length]; lia|]. split; [exact HH|]. rewrite Eh_snoc. clear - EX Hx;lia.
    - cbn [cfgS]. rewrite <- (pure_mk k Hd X (bres Iv) x l n' _ (inOK_k k X HXne) HP). exact R'.
    - cbn [clS]. rewrite (pure_mk_cl k Hd X (bres Iv) x (inOK_k k X HXne) HP). clear - EQ;lia. }
  destruct k; cbn [isV kT] in *.
  -
    destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |lia].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pC); [reflexivity|reflexivity|exact C|reflexivity].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pD); [reflexivity|reflexivity|exact C|reflexivity].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pDp); [reflexivity|reflexivity|exact C|reflexivity].
    + destruct ((4 * Z.of_nat q + 8 <=? lval Hd q Iv) && (16 * Z.of_nat q + 24 <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'.
      destruct (landingC KE Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
      destruct (marker_tE_g3_law Hd X HH ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      apply (norm_stepC KE Hd q Iv W G KE Hd (S q) (4 * Iv + 4)%Z (16 * q + 24) h (fun r => mk6 *> r) mk6 X (fun _ => eq_refl)); rewrite ?EB.
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [exact (len_ne Z X 1 ltac:(lia) HXne)|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
      * mkmid h.
  -
    destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |lia].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pC); [reflexivity|reflexivity|exact C|reflexivity].
    + destruct ((8 * Z.of_nat q + 1 <=? lval Hd q Iv) && (lval Hd q Iv + 8 <=? p4 (S q)) && (32 * Z.of_nat q + 28 <=? Z.of_N h))%Z eqn:C; [|discriminate].
      bools. apply Some_inj in HV; subst s'.
      destruct (landingC K1 Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *. rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
      destruct (marker_t1_g1_law Hd X HH ltac:(rewrite LX, <- p4S; lia) ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      apply (norm_stepC K1 Hd q Iv W G K1 Hd (S q) (4 * Iv + 28)%Z (32 * q + 28) h (fun r => mk6 *> r) mk6 X (fun _ => eq_refl)); rewrite ?EB.
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [exact (len_ne Z X 1 ltac:(lia) HXne)|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
      * mkmid h.
    +
      destruct ((0 <=? lval Hd q Iv) && (4 <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'.
      destruct (Eh4 Hd W) as [a Ea]. unfold lval in *; rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *. rewrite ?EB in *.
      assert (EG : G = (4 * Z.to_N (a + d) + 2)%N) by lia.
      assert (EW : (Ew W = Eh Hd W + hv Hd * 4 ^ Z.of_nat (S q))%Z) by (unfold Eh; rewrite LW; lia).
      assert (HA : AnyOK (Ew W) G [h]).
      { cbn [AnyOK]. split; [rewrite EG; clear; rewrite N.add_comm, N.mul_comm, N.Div0.mod_add; reflexivity|]. split; [lia|]. split; [lia|exact I]. }
      intros l n r. destruct (abs_any Hd (hok_le Hd HH) [h] W G l n r Hne HA) as (Zf & n' & LF & EF & QF & RF).
      cbn [absT lin3e17_law.absG length map trainR] in LF, EF, RF. cbn [absQ] in QF.
      exists Zf, (h - 4)%N, n'. split; [|split; [exact RF|]].
      { unfold Rep; cbv beta iota zeta. split; [exact (len_ne Zf W 1 ltac:(lia) Hne)|]. split; [lia|]. split; [exact HH|].
        unfold Eh. rewrite LF, LW, Nat.add_1_r, (p4S (S q)). lia. }
      cbn [clS]. unfold cl. cbn [isV kT rin tin]. rewrite !rl_regP by exact HH. unfold tlen. cbn [tc length]. lia.
    + destruct ((12 * Z.of_nat q + 6 <=? lval Hd q Iv) && (48 * Z.of_nat q + 40 <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'.
      destruct (landingC K1 Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
      destruct (marker_t1_g3_law Hd X HH ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      apply (norm_stepC K1 Hd q Iv W G K1 Hd (S q) (4 * Iv + 28)%Z (48 * q + 40) h (fun r => mk6 *> r) mk6 X (fun _ => eq_refl)); rewrite ?EB.
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [exact (len_ne Z X 1 ltac:(lia) HXne)|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
      * mkmid h.
  -
    destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |lia].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pC); [reflexivity|reflexivity|exact C|reflexivity].
    + destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
      *
        destruct ((2 <=? Z.of_nat q) && (12 <=? lval [] q Iv) && (lval [] q Iv + 8 * (mqZ (Z.of_nat q) + 1) + 64 * Z.of_nat q <=? p4 (S q) + 4)
                  && (4 * (mqZ (Z.of_nat q) + 1) + 32 * Z.of_nat q <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools.
        destruct (landingC KV [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *. rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
        destruct (marker_V_g1_law_nilc X ltac:(clear - H Hb LX;lia) ltac:(clear - EL H H2 Hb;lia) ltac:(rewrite LX, <- p4S; (clear - EL H H1 Hb;lia))) as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
        rewrite LX in *.
        destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
        assert (ES : s' = (K1, [h'], (q - 1)%nat, (- Iv + 3 + 2 * 4 ^ Z.of_nat q) / 2 - Z.of_N h)%Z).
        { destruct (0 <=? (- Iv + 3 + 2 * 4 ^ Z.of_nat q) / 2 - (4 * (Z.of_nat (mq q) + 1) + 32 * Z.of_nat q))%Z eqn:C2.
          - bools. apply Some_inj in HV; subst s'. rewrite D0 by lia. reflexivity.
          - destruct ((- Iv + 3 + 2 * 4 ^ Z.of_nat q) / 2 <? -5 * Z.of_nat q)%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV; subst s'.
            rewrite D1 by lia. reflexivity. }
        rewrite ES.
        apply (norm_stepC KV [] q Iv W G K1 [h'] (q - 1) ((- Iv + 3 + 2 * 4 ^ Z.of_nat q) / 2)%Z (4 * (mq q + 1) + 32 * q) h (fun r => mk6 *> r) mk6 X (fun _ => eq_refl)); rewrite ?EB.
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
           split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- mkmid h.
      * destruct ((Z.of_nat hd <=? 1) && (12 <=? lval [hd] q Iv) && (lval [hd] q Iv + 8 * (mqZ (Z.of_nat q) + 1) + 24 * Z.of_nat q <=? p4 (S q) * (Z.of_nat hd + 1) + 4)
                  && (4 * (mqZ (Z.of_nat q) + 1) + 12 * Z.of_nat q <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'.
        destruct (landingC KV [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *. rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
        destruct (marker_V_g1_law_hd hd X ltac:(clear - H Hb;lia) HXne ltac:(clear - EL H2 Hb;lia) ltac:(rewrite LX, <- p4S; (clear - EL H1 Hb;lia))) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
        rewrite LX, <- p4S in *.
        apply (norm_stepC KV [hd] q Iv W G K1 [] q ((- Iv + 3 + 4 ^ Z.of_nat (S q)) / 2)%Z (4 * (mq q + 1) + 12 * q) h (fun r => mk6 *> r) mk6 X (fun _ => eq_refl)); rewrite ?EB.
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [exact (len_ne Z X 0 ltac:(lia) HXne)|]. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- mkmid h.
    + destruct ((16 * Z.of_nat q + 44 <=? lval Hd q Iv) && (16 * Z.of_nat q + 28 <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'.
      destruct (landingC KV Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
      destruct (marker_V_g2_law Hd X HH HXne ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      apply (norm_stepC KV Hd q Iv W G KE Hd q (Iv - 14)%Z (16 * q + 28) h (fun r => mk6 *> r) mk6 X (fun _ => eq_refl)); rewrite ?EB.
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [exact (len_ne Z X 0 ltac:(lia) HXne)|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
      * mkmid h.
    + destruct ((16 * Z.of_nat q + 52 <=? lval Hd q Iv) && (16 * Z.of_nat q + 32 <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'.
      destruct (landingC KV Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
      destruct (marker_V_g3_law Hd X HH HXne ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      apply (norm_stepC KV Hd q Iv W G KE Hd q (Iv - 17)%Z (16 * q + 32) h (fun r => mk6 *> r) mk6 X (fun _ => eq_refl)); rewrite ?EB.
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [exact (len_ne Z X 0 ltac:(lia) HXne)|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
      * mkmid h.
Qed.
Definition StepOKC (s : sst) (obj : side -> side) (len : nat) (s' : sst) : Prop :=
  forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s' W' G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
    n' + clS s' W' + N.to_nat G' = n + clS s W + N.to_nat G + len.
Lemma StepOKC_trans s o1 a1 s1 o2 a2 s2 : StepOKC s o1 a1 s1 -> StepOKC s1 o2 a2 s2 -> StepOKC s (fun r => o1 (o2 r)) (a1 + a2) s2.
Proof.
  intros A B W G HR l n r. destruct (A W G HR l n (o2 r)) as (W1 & G1 & n1 & HR1 & R1 & E1).
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & E2). exists W2, G2, n2. split; [exact HR2|]. split; [|lia].
  eapply evstep_trans; [exact R1|exact R2].
Qed.
Lemma StepOKC_mk s h s' : vmk s h = Some s' -> StepOKC s (fun r => mk6 *> [S0]^^(N.to_nat h) *> r) (6 + N.to_nat h) s'.
Proof. intros HV W G HR. exact (vmkC_ok s h s' W G HV HR). Qed.
Lemma vtrainC_ok hs : forall s s', vtrain s hs = Some s' -> StepOKC s (trainR (map N.to_nat hs)) (tlenN hs) s'.
Proof.
  induction hs as [|h t IH]; intros s s' H; cbn [vtrain] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|cbn [tlenN]; lia].
  - destruct (vmk s h) as [s1|] eqn:E; [|discriminate].
    exact (StepOKC_trans s _ _ s1 _ _ s' (StepOKC_mk s h s1 E) (IH s1 s' H)).
Qed.
Ltac endmid g := let c := fresh in let r := fresh in intros c r;
  destruct (Nat.le_gt_cases c (N.to_nat g)) as [?|?]; [left|right; lia];
  replace (N.to_nat g) with (c + (N.to_nat g - c)) at 1 by lia; rewrite zsplit; reflexivity.
Theorem vendC_ok s o g s' : vend s o g = Some s' -> StepOKC s (fun r => endc o *> [S0]^^(N.to_nat g) *> r) (length (endc o) + N.to_nat g) s'.
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. pose proof HR as (Hne & LW & HH & HE).
  destruct (bres_spec Iv) as (d & Ed & Hb). unfold vend in HV. cbn [cfgS clS].
  destruct k; cbn [isV kT] in *.
  -
    destruct ((bres Iv <? 3)%nat && (0 <=? lval Hd q Iv)%Z)%bool eqn:C; [|discriminate]. apply andb_true_iff in C as [C1 C2].
    apply Nat.ltb_lt in C1. apply Z.leb_le in C2. apply Some_inj in HV. subst s'.
    destruct (landingC KE Hd q Iv W G HR C2) as (X & HXne & LX & EX & _ & R). intros l n r.
    destruct (R l n (endc o *> [S0]^^(N.to_nat g) *> r)) as (n' & R' & EQ).
    destruct o; cbn [endc] in *.
    + assert (PE : exists S, pureO ODd (bres Iv) = Some (S, true) /\ length S = 3 /\ (Eh Hd (X ++ S) = 64 * Iv + 80)%Z).
      { destruct (bres Iv) as [|[|[|b]]]; [| | |lia]; eexists; (split; [reflexivity|]); (split; [reflexivity|]); rewrite Eh_app3, EX; cbn [edg]; lia. }
      destruct PE as (S & PO & LS & ES). exists (X ++ S), g, n'. split; [|split].
      * unfold Rep; cbv beta iota zeta. split; [exact (app_ne X S HXne)|]. split; [rewrite length_app; lia|]. split; [exact HH|]. lia.
      * exact (eq_rect _ (fun c => _ -[tm]->* c) R' _ (pure_end Hd X (bres Iv) ODd S true l n' ([S0]^^(N.to_nat g) *> r) PO)).
      * pose proof (pure_end_cl Hd X (bres Iv) ODd S true PO) as PC. cbn iota in PC. change (length (ocells ODd)) with 15 in PC.
        cbn [clS]. change (length Dd) with 15. lia.
    + assert (PE : exists S, pureO ODb (bres Iv) = Some (S, false) /\ length S = 2 /\ (Eh Hd (X ++ S) = 16 * Iv + 16)%Z).
      { destruct (bres Iv) as [|[|[|b]]]; [| | |lia]; eexists; (split; [reflexivity|]); (split; [reflexivity|]); rewrite Eh_app2, EX; cbn [edg]; lia. }
      destruct PE as (S & PO & LS & ES). exists (X ++ S), g, n'. split; [|split].
      * unfold Rep; cbv beta iota zeta. split; [exact (app_ne X S HXne)|]. split; [rewrite length_app; lia|]. split; [exact HH|]. lia.
      * exact (eq_rect _ (fun c => _ -[tm]->* c) R' _ (pure_end Hd X (bres Iv) ODb S false l n' ([S0]^^(N.to_nat g) *> r) PO)).
      * pose proof (pure_end_cl Hd X (bres Iv) ODb S false PO) as PC. cbn iota in PC. change (length (ocells ODb)) with 14 in PC.
        cbn [clS]. change (length Db) with 14. lia.
  -
    destruct (Nat.even (bres Iv)) eqn:EV; [|discriminate].
    assert (EB : bres Iv = 0 \/ bres Iv = 2).
    { destruct (bres Iv) as [|[|[|[|b]]]]; [left; reflexivity|discriminate|right; reflexivity|discriminate|lia]. }
    destruct o; cbn [endc].
    + destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
      * destruct ((4 * Z.of_nat (bres Iv) <=? lval [] q Iv) && (32 * lval [] q Iv + 4 * (mdZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 124 <=? 128 * p4 q)
                  && (4 * (mdZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 76 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools.
        destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
        assert (LAW : exists h' Z kk c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + q /\
                  (Eh [h'] Z + Z.of_nat c = -32 * Iv - 48 + 64 * 4 ^ Z.of_nat q)%Z /\ c <= 4 * (md q + 1) + 32 * q + 76 /\
                  forall l n r, cfgK K1 [] X l n ([S0]^^(bres Iv) *> Dd *> [S0]^^c *> r) -[tm]->* cfgK KE [h'] Z l (3 * kk + n) r).
        { destruct EB as [EB|EB]; rewrite EB in *.
          - destruct (endword_t1_Dd_g0_law_nilc X ltac:(lia) ltac:(rewrite LX; lia)) as (h' & Z & kk & c & A0 & A1 & A2 & A3 & A4 & A5 & RL).
            rewrite LX in *. exists h', Z, kk, c. repeat split; try assumption; try lia.
          - destruct (endword_t1_Dd_g2_law_nilc X ltac:(lia) ltac:(rewrite LX; lia)) as (h' & Z & kk & c & A0 & A1 & A2 & A3 & A4 & A5 & RL).
            rewrite LX in *. exists h', Z, kk, c. repeat split; try assumption; try lia. }
        destruct LAW as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
        destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
        assert (ES : s' = (KE, [h'], (2 + q)%nat, -32 * Iv - 48 + 64 * 4 ^ Z.of_nat q - Z.of_N g)%Z).
        { destruct (0 <=? -32 * Iv - 48 + 64 * 4 ^ Z.of_nat q - (4 * (Z.of_nat (md q) + 1) + 32 * Z.of_nat q + 76))%Z eqn:C2.
          - bools. apply Some_inj in HV. subst s'. rewrite D0 by lia. reflexivity.
          - destruct (-32 * Iv - 48 + 64 * 4 ^ Z.of_nat q <? -5 * (Z.of_nat q + 2))%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s'.
            rewrite D1 by lia. reflexivity. }
        rewrite ES.
        apply (norm_stepC K1 [] q Iv W G KE [h'] (2 + q) (-32 * Iv - 48 + 64 * 4 ^ Z.of_nat q)%Z (4 * (md q + 1) + 32 * q + 76) g (fun r => Dd *> r) Dd X (fun _ => eq_refl)).
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
           split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- endmid g.
      * destruct ((Z.of_nat hd <=? 1) && (4 * Z.of_nat (bres Iv) <=? lval [hd] q Iv)
                  && (32 * lval [hd] q Iv + 4 * (mdZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 88 <=? 128 * p4 q * (Z.of_nat hd + 1))
                  && (4 * (mdZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 40 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV. subst s'.
        destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
        apply (norm_stepC K1 [hd] q Iv W G KE [] (3 + q) (-32 * Iv - 48 + 128 * 4 ^ Z.of_nat q)%Z (4 * (md q + 1) + 12 * q + 40) g (fun r => Dd *> r) Dd X (fun _ => eq_refl)).
        -- intros l n r. apply R.
        -- lia.
        -- destruct EB as [EB|EB]; rewrite EB in *.
           ++ destruct (endword_t1_Dd_g0_law_hd hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
              rewrite LX in *. exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
              split; [lia|]. split; [lia|]. intros l n r. apply RL.
           ++ destruct (endword_t1_Dd_g2_law_hd hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
              rewrite LX in *. exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
              split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- endmid g.
    + destruct ((Z.of_nat q + 4 * Z.of_nat (bres Iv) <=? lval Hd q Iv) && (32 * Z.of_nat q + 72 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools.
      apply Some_inj in HV. subst s'.
      destruct (landingC K1 Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R).
      apply (norm_stepC K1 Hd q Iv W G KV Hd (3 + q) (64 * Iv + 152)%Z (32 * q + 72) g (fun r => Db *> r) Db X (fun _ => eq_refl)).
      -- intros l n r. apply R.
      -- lia.
      -- destruct EB as [EB|EB]; rewrite EB in *.
         ++ destruct (endword_t1_Db_g0_law Hd X HH ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
            exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [exact HH|].
            split; [lia|]. split; [lia|]. intros l n r. apply RL.
         ++ destruct (endword_t1_Db_g2_law Hd X HH ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
            exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [exact HH|].
            split; [lia|]. split; [lia|]. intros l n r. apply RL.
      -- endmid g.
  -
    destruct o; cbn [endc].
    + destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [discriminate| | | |lia].
      * destruct ((12 <=? lval Hd q Iv) && (4 * (mrZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 48 <=? 4 * lval Hd q Iv)
                  && (4 * (mrZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 16 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV. subst s'.
        rewrite ?mr_Z in *. destruct (landingC KV Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
        destruct (endword_V_Dd_g1_law Hd X HH HXne ltac:(lia) ltac:(rewrite LX; lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL). rewrite LX in *.
        apply (norm_stepC KV Hd q Iv W G KE Hd (S q) (4 * Iv - 28)%Z (4 * (mr q + 1) + 12 * q + 16) g (fun r => Dd *> r) Dd X (fun _ => eq_refl)); rewrite ?EB.
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- endmid g.
      * destruct ((Z.of_nat q + 28 <=? lval Hd q Iv) && (16 * Z.of_nat q + 52 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV. subst s'.
        destruct (landingC KV Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
        destruct (endword_V_Dd_g2_law Hd X HH HXne ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
        apply (norm_stepC KV Hd q Iv W G KV Hd (2 + q) (16 * Iv - 208)%Z (16 * q + 52) g (fun r => Dd *> r) Dd X (fun _ => eq_refl)); rewrite ?EB.
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- endmid g.
      * destruct ((Z.of_nat q + 32 <=? lval Hd q Iv) && (16 * Z.of_nat q + 56 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV. subst s'.
        destruct (landingC KV Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
        destruct (endword_V_Dd_g3_law Hd X HH HXne ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
        apply (norm_stepC KV Hd q Iv W G KV Hd (2 + q) (16 * Iv - 256)%Z (16 * q + 56) g (fun r => Dd *> r) Dd X (fun _ => eq_refl)); rewrite ?EB.
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- endmid g.
    + destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [discriminate|discriminate| | |lia].
      * destruct ((4 * Z.of_nat q + 28 <=? lval Hd q Iv) && (16 * Z.of_nat q + 40 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV. subst s'.
        destruct (landingC KV Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
        destruct (endword_V_Db_g2_law Hd X HH HXne ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
        apply (norm_stepC KV Hd q Iv W G K1 Hd (S q) (4 * Iv - 56)%Z (16 * q + 40) g (fun r => Db *> r) Db X (fun _ => eq_refl)); rewrite ?EB.
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- endmid g.
      * destruct ((4 * Z.of_nat q + 33 <=? lval Hd q Iv) && (16 * Z.of_nat q + 44 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV. subst s'.
        destruct (landingC KV Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
        destruct (endword_V_Db_g3_law Hd X HH HXne ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
        apply (norm_stepC KV Hd q Iv W G K1 Hd (S q) (4 * Iv - 68)%Z (16 * q + 44) g (fun r => Db *> r) Db X (fun _ => eq_refl)); rewrite ?EB.
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- endmid g.
Qed.
(* The step through the frozen word on KE at any residue b, from the two machine laws at b (headless: frz_nil, with a head: frz_hd);
   lo, un, uh: the bounds of the test;  Nb: the gap which the word uses up *)
Definition frz_nil (b : nat) (lo un : Z) p Nb := forall g X, 1 <= length X -> (lo <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + un <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - Z.of_nat b) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgK KE [] X l n ([S0]^^b *> fzB p ([S0]^^(Nb + g) *> r)) -[tm]->* cfgK KE [h] Z l (3 * k + n) ([S0]^^(6 * Lp p - c) *> fbehind p g r).
Definition frz_hd (b : nat) (lo uh : Z) p Nb := forall g h X, h <= 1 -> (lo <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + uh <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - Z.of_nat b) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgK KE [h] X l n ([S0]^^b *> fzB p ([S0]^^(Nb + g) *> r)) -[tm]->* cfgK KE [] Z l (3 * k + n) ([S0]^^(6 * Lp p - c) *> fbehind p g r).
Lemma frz_odd b p Nb : 1 <= p -> Nb + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12 -> Nat.odd b = true -> b < 4 ->
  frz_nil b (4 * (Z.of_nat b - 1)) 10 p Nb /\ frz_hd b (4 * (Z.of_nat b - 1)) 14 p Nb.
Proof.
  intros Hp HN O B. destruct b as [|[|[|[|b]]]]; [discriminate| |discriminate| |lia]; split; intros g; intros.
  - apply (frozen_tE_g1_law_nil p Hp Nb g HN); lia.
  - apply (frozen_tE_g1_law_hd p Hp Nb g HN); lia.
  - apply (frozen_tE_g3_law_nil p Hp Nb g HN); lia.
  - apply (frozen_tE_g3_law_hd p Hp Nb g HN); lia.
Qed.
Theorem frz_step lo un uh p nb g2 Hd q Iv s1 : (nb <= g2)%N -> (0 <= lo)%Z -> frz_nil (bres Iv) lo un p (N.to_nat nb) -> frz_hd (bres Iv) lo uh p (N.to_nat nb) ->
  (let L := lval Hd q Iv in let qz := Z.of_nat q in let room := Z.of_N (6 * LpN p) in
   match Hd with
   | [hd] => if ((Z.of_nat hd <=? 1) && (lo <=? L)
                 && (2 * L + 4 * (mfZ (Z.of_nat q) + 1) + 12 * qz + uh <=? 8 * p4 q * (Z.of_nat hd + 1))
                 && (4 * (mfZ (Z.of_nat q) + 1) + 12 * qz + 12 <=? room))%Z
             then Some (KE, [], S q, -2 * Iv - 4 + 8 * p4 q - room)%Z else None
   | _ => let F := (-2 * Iv - 4 + 4 * p4 q)%Z in let cb := (4 * (mfZ (Z.of_nat q) + 1) + 32 * qz + 8)%Z in
          if ((1 <=? qz) && (lo <=? L) && (2 * L + 4 * (mfZ (Z.of_nat q) + 1) + 32 * qz + un <=? 8 * p4 q) && (cb <=? room))%Z
          then (if (0 <=? F - cb)%Z then Some (KE, [0%nat], q, F - room)%Z
                else if (F <? -5 * qz)%Z then Some (KE, [1%nat], q, F - room)%Z else None)
          else None
   end) = Some s1 -> let s := (KE, Hd, q, Iv) in forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN p)) (Db *> [S0]^^(N.to_nat (g2 - nb)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL p (N.to_nat (g2 - nb))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  intros Hg2 Hlo LN LH HV s W G HR. subst s. cbv zeta in HV. pose proof HR as (Hne & LW & HH & HE).
  destruct (bres_spec Iv) as (d & Ed & Hb). cbn [cfgS clS].
  assert (Eg : N.to_nat g2 = N.to_nat (nb) + N.to_nat (g2 - nb)) by lia.
  assert (ER : Z.of_N (6 * LpN p) = Z.of_nat (6 * Lp p)) by (rewrite LpN_eq; lia).
  rewrite dts_dtsN, Eg. change (trainR (dts p) (Db *> [S0]^^(N.to_nat (g2 - nb)) *> ?r)) with (fbehind p (N.to_nat (g2 - nb)) r).
  set (g := N.to_nat (g2 - nb)) in *. set (Nb := N.to_nat (nb)) in *.
  assert (FIN : forall Hd' q' F cb (X : list ps), s1 = (KE, Hd', q', F - Z.of_N (6 * LpN p))%Z -> cb <= 6 * Lp p ->
            (forall l n r, exists n', cfgK KE Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK KE Hd X l n' ([S0]^^(bres Iv) *> r) /\
                                      n' + cl KE Hd X + bres Iv = n + cl KE Hd W + N.to_nat G) ->
            (exists Z kk c, Z <> [] /\ length Z = q' /\ hok Hd' = true /\ (Eh Hd' Z + Z.of_nat c = F)%Z /\ c <= cb /\
               forall l n r, cfgK KE Hd X l n ([S0]^^(bres Iv) *> fzB p ([S0]^^(Nb + g) *> r)) -[tm]->*
                             cfgK KE Hd' Z l (3 * kk + n) ([S0]^^(6 * Lp p - c) *> fbehind p g r)) ->
            forall l n r, exists W' G' n', Rep s1 W' G' /\
              cfgK KE Hd W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(Nb + g) *> r)) -[tm]->* cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> fbehind p g r) /\
              n' + clS s1 W' + N.to_nat G' + length (fbL p g) = n + cl KE Hd W + N.to_nat G + length (fzBL p (Nb + g))).
  { intros Hd' q' F cb X -> Hcb R LAW. rewrite ER.
    exact (fin_stepC KE Hd Iv W G KE Hd' q' F (6 * Lp p) cb X (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _
             (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r) R Hcb LAW). }
  destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
  - destruct ((1 <=? Z.of_nat q) && (lo <=? lval [] q Iv) && (2 * lval [] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + un <=? 8 * p4 q)
              && (4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 8 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
    destruct (landingC KE [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
    assert (LAW : exists h' Z kk c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = q /\
              (Eh [h'] Z + Z.of_nat c = -2 * Iv - 4 + 4 * 4 ^ Z.of_nat q)%Z /\ c <= 4 * (mf q + 1) + 32 * q + 8 /\
              forall l n r, cfgK KE [] X l n ([S0]^^(bres Iv) *> fzB p ([S0]^^(Nb + g) *> r)) -[tm]->*
                            cfgK KE [h'] Z l (3 * kk + n) ([S0]^^(6 * Lp p - c) *> fbehind p g r)).
    { destruct (LN g X ltac:(clear - H LX;lia) ltac:(clear - EL H2;lia) ltac:(rewrite LX; (clear - EL H1;lia)) ltac:(rewrite LX; (clear - ER H0;lia))) as (h' & Z & kk & c & A0 & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *. exists h', Z, kk, c. repeat split; try assumption; try lia. }
    destruct LAW as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
    destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
    assert (ES : s1 = (KE, [h'], q, -2 * Iv - 4 + 4 * 4 ^ Z.of_nat q - Z.of_N (6 * LpN p))%Z).
    { destruct (0 <=? -2 * Iv - 4 + 4 * 4 ^ Z.of_nat q - (4 * (Z.of_nat (mf q) + 1) + 32 * Z.of_nat q + 8))%Z eqn:C2.
      - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. reflexivity.
      - destruct (-2 * Iv - 4 + 4 * 4 ^ Z.of_nat q <? -5 * Z.of_nat q)%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s1.
        rewrite D1 by lia. reflexivity. }
    apply (FIN [h'] q (-2 * Iv - 4 + 4 * 4 ^ Z.of_nat q)%Z (4 * (mf q + 1) + 32 * q + 8) X ES ltac:(lia)).
    + intros l n r. apply R.
    + exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
      split; [lia|]. split; [lia|]. exact RL.
  - destruct ((Z.of_nat hd <=? 1) && (lo <=? lval [hd] q Iv)
              && (2 * lval [hd] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + uh <=? 8 * p4 q * (Z.of_nat hd + 1))
              && (4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 12 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV.
    destruct (landingC KE [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
    apply (FIN [] (S q) (-2 * Iv - 4 + 8 * 4 ^ Z.of_nat q)%Z (4 * (mf q + 1) + 12 * q + 12) X (eq_sym HV) ltac:(lia)).
    + intros l n r. apply R.
    + destruct (LH g hd X ltac:(clear - H;lia) ltac:(clear - EL H2;lia) ltac:(rewrite LX; (clear - EL H1;lia)) ltac:(rewrite LX; (clear - ER H0;lia))) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *. exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
      split; [lia|]. split; [lia|]. exact RL.
Qed.
Theorem vfrzC_ok s p g2 s1 : vfrz s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN p)) (Db *> [S0]^^(N.to_nat (g2 - bneed p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL p (N.to_nat (g2 - bneed p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. unfold vfrz in HV. destruct k; try discriminate.
  destruct (bchk p g2 && Nat.odd (bres Iv))%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CO].
  destruct (bchk_ok p g2 CB) as (Hp & Hg2 & _ & HN).
  destruct (frz_odd (bres Iv) p _ Hp HN CO ltac:(destruct (bres_spec Iv) as (d & _ & Hb); lia)) as [LN LH].
  exact (frz_step (4 * (Z.of_nat (bres Iv) - 1)) 10 14 p (bneed p) g2 Hd q Iv s1 Hg2 ltac:(clear - CO; destruct (bres Iv); [discriminate CO|lia]) LN LH HV W G HR).
Qed.
Theorem vfrzXC_ok s p g2 s1 : vfrzX s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN (pX s p))) (Db *> [S0]^^(N.to_nat (g2 - bnX s p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL (pX s p) (N.to_nat (g2 - bnX s p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. pose proof HR as (Hne & LW & HH & HE).
  destruct (bres_spec Iv) as (d & Ed & Hb). unfold vfrzX in HV. cbv zeta in HV. unfold pX, bnX. cbn [kOf].
  destruct k; cbn [isV].
  -  exact (vfrzC_ok _ p g2 s1 HV W G HR).
  -
    cbn [cfgS clS kT isV] in *.
    destruct (bchk p g2 && Nat.eqb (bres Iv) 3)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CO].
    apply Nat.eqb_eq in CO. destruct (bchk_ok p g2 CB) as (Hp & Hg2 & _ & HN).
    assert (Eg : N.to_nat g2 = N.to_nat (bneed p) + N.to_nat (g2 - bneed p)) by lia.
    assert (ER : Z.of_N (6 * LpN p) = Z.of_nat (6 * Lp p)) by (rewrite LpN_eq; lia).
    rewrite dts_dtsN, Eg. change (trainR (dts p) (Db *> [S0]^^(N.to_nat (g2 - bneed p)) *> ?r)) with (fbehind p (N.to_nat (g2 - bneed p)) r).
    set (g := N.to_nat (g2 - bneed p)) in *. set (Nb := N.to_nat (bneed p)) in *.
    destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
    + destruct ((1 <=? Z.of_nat q) && (8 <=? lval [] q Iv) && (2 * lval [] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 36 <=? 8 * p4 q)
                && (4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 8 + 6 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
      destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
      rewrite CO in *.
      destruct (frozen_t1_g3_law_nil p Hp Nb g HN X ltac:(clear - H LX;lia) ltac:(clear - EL H2;lia) ltac:(rewrite LX; (clear - EL H1;lia)) ltac:(rewrite LX; (clear - ER H0;lia)))
        as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
      assert (ES : s1 = (K1, [h'], q, -2 * Iv - 34 + 4 * 4 ^ Z.of_nat q - Z.of_nat (6 * Lp p - 6))%Z).
      { destruct (0 <=? -2 * Iv - 34 + 4 * 4 ^ Z.of_nat q - (4 * (Z.of_nat (mf q) + 1) + 32 * Z.of_nat q + 8))%Z eqn:C2.
        - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. clear - A5 ER H0;lia.
        - destruct (-2 * Iv - 34 + 4 * 4 ^ Z.of_nat q <? -5 * Z.of_nat q)%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s1.
          rewrite D1 by lia. repeat f_equal. clear - A5 ER H0;lia. }
      rewrite ES.
      apply (fin_stepC K1 [] Iv W G K1 [h'] q (-2 * Iv - 34 + 4 * 4 ^ Z.of_nat q)%Z (6 * Lp p - 6) (4 * (mf q + 1) + 32 * q + 8) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [lia|]. split; [lia|]. rewrite CO. exact RL.
    + destruct ((Z.of_nat hd <=? 1) && (8 <=? lval [hd] q Iv)
                && (2 * lval [hd] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 40 <=? 8 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 18 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV.
      destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
      rewrite CO in *.
      destruct (frozen_t1_g3_law_hd p Hp Nb g HN hd X ltac:(clear - H;lia) ltac:(clear - EL H2;lia) ltac:(rewrite LX; (clear - EL H1;lia)) ltac:(rewrite LX; (clear - ER H0;lia)))
        as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (ES : s1 = (K1, [], S q, -2 * Iv - 34 + 8 * 4 ^ Z.of_nat q - Z.of_nat (6 * Lp p - 6))%Z).
      { subst s1. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC K1 [hd] Iv W G K1 [] (S q) (-2 * Iv - 34 + 8 * 4 ^ Z.of_nat q)%Z (6 * Lp p - 6) (4 * (mf q + 1) + 12 * q + 12) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. rewrite CO. exact RL.
  -
    cbn [cfgS clS kT isV] in *.
    destruct (bchkV p g2 && Nat.eqb (bres Iv) 1)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CO].
    apply Nat.eqb_eq in CO. destruct (bchkV_ok p g2 CB) as (Hp & Hg2 & _ & Y & EY & EF & HN).
    assert (Eg : N.to_nat g2 = N.to_nat (bneedV p) + N.to_nat (g2 - bneedV p)) by lia.
    assert (ER : Z.of_N (6 * LpN (p - 1)) = Z.of_nat (6 * Lp (p - 1))) by (rewrite LpN_eq; lia).
    assert (EZ : forall x, fzB p x = fzV Y x) by (intro x; unfold fzB, fzV; rewrite EF; reflexivity).
    rewrite dts_dtsN, Eg.
    change (trainR (dts (p - 1)) (Db *> [S0]^^(N.to_nat (g2 - bneedV p)) *> ?r)) with (fbehind (p - 1) (N.to_nat (g2 - bneedV p)) r).
    set (g := N.to_nat (g2 - bneedV p)) in *. set (Nb := N.to_nat (bneedV p)) in *.
    assert (Hp' : 2 <= p - 1) by lia.
    destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
    + destruct ((2 <=? Z.of_nat q) && (12 <=? lval [] q Iv) && (lval [] q Iv + 8 * (mvnZ (2 * Z.of_nat q - 1) (Z.of_nat q) + 1) + 64 * Z.of_nat q <=? 4 * p4 q)
                && (4 * (mvnZ (2 * Z.of_nat q - 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q + 3 <=? Z.of_N (6 * LpN (p - 1))))%Z eqn:C; [|discriminate]. bools.
      replace (2 * Z.of_nat q - 1)%Z with (Z.of_nat (2 * q - 1)) in * by lia. rewrite mvn_Z in *.
      destruct (landingC KV [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      rewrite CO in *.
      destruct (frozen_V_g1_law_nil (p - 1) Y Hp' EY Nb g HN X ltac:(clear - H Hb Hp' LX;lia) ltac:(clear - EL H2 Hb Hp';lia) ltac:(rewrite LX; (clear - EL H1 Hb Hp';lia)) ltac:(rewrite LX; (clear - ER H0 Hb Hp';lia)))
        as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (EF2 : (Eh [h'] Z + Z.of_nat c = (- Iv - 1 + 2 * 4 ^ Z.of_nat q) / 2)%Z).
      { assert (E2 : (- Iv - 1 + 2 * 4 ^ Z.of_nat q = 2 * (Eh [h'] Z + Z.of_nat c))%Z) by lia. rewrite E2, Z.mul_comm, Z.div_mul by lia. reflexivity. }
      destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
      assert (LZ : length Z = q - 1) by (clear - A3 H Hb Hp';lia).
      assert (ES : s1 = (KE, [h'], (q - 1)%nat, (- Iv - 1 + 2 * 4 ^ Z.of_nat q) / 2 - Z.of_nat (6 * Lp (p - 1) - 3))%Z).
      { destruct (0 <=? (- Iv - 1 + 2 * 4 ^ Z.of_nat q) / 2 - (4 * (Z.of_nat (mvn (2 * q - 1) q) + 1) + 32 * Z.of_nat q))%Z eqn:C2.
        - bools. apply Some_inj in HV. subst s1. rewrite D0 by (clear - A5 C2 EF2 H Hb Hp';lia). repeat f_equal. clear - A5 ER H H0 Hb Hp' LZ;lia.
        - destruct ((- Iv - 1 + 2 * 4 ^ Z.of_nat q) / 2 <? -5 * (Z.of_nat q - 1))%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s1.
          rewrite D1 by (clear - C3 D1 EF2 H Hb Hp' LZ;lia). repeat f_equal. clear - A5 C2 EF2 ER H H0 Hb Hp' LZ;lia. }
      rewrite ES.
      apply (fin_stepC KV [] Iv W G KE [h'] (q - 1) ((- Iv - 1 + 2 * 4 ^ Z.of_nat q) / 2)%Z (6 * Lp (p - 1) - 3) (4 * (mvn (2 * q - 1) q + 1) + 32 * q) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind (p - 1) g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L (p - 1) g r)).
      * intros l n r. rewrite CO. apply R.
      * clear - ER H H0 Hb Hp' LW LZ;lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; (clear - A3 D0 D1 H Hb Hp' LZ;lia)|]. split; [exact LZ|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [exact EF2|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. rewrite EZ. apply RL.
    + destruct ((Z.of_nat hd <=? 1) && (1 <=? Z.of_nat q) && (12 <=? lval [hd] q Iv)
                && (lval [hd] q Iv + 8 * (mvnZ (2 * Z.of_nat q) (Z.of_nat q) + 1) + 24 * Z.of_nat q <=? 4 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mvnZ (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q + 3 <=? Z.of_N (6 * LpN (p - 1))))%Z eqn:C; [|discriminate]. bools.
      apply Some_inj in HV.
      replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia. rewrite mvn_Z in *.
      destruct (landingC KV [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      rewrite CO in *.
      destruct (frozen_V_g1_law_hd (p - 1) Y Hp' EY Nb g HN hd X ltac:(clear - H Hb;lia) HXne ltac:(clear - EL H2 Hb Hp';lia) ltac:(rewrite LX; (clear - EL H1 Hb Hp';lia)) ltac:(rewrite LX; (clear - ER H0 Hb Hp';lia)))
        as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (EF2 : (Eh [] Z + Z.of_nat c = (- Iv - 1 + 4 * 4 ^ Z.of_nat q) / 2)%Z).
      { assert (E2 : (- Iv - 1 + 4 * 4 ^ Z.of_nat q = 2 * (Eh [] Z + Z.of_nat c))%Z) by lia. rewrite E2, Z.mul_comm, Z.div_mul by lia. reflexivity. }
      assert (ES : s1 = (KE, [], q, (- Iv - 1 + 4 * 4 ^ Z.of_nat q) / 2 - Z.of_nat (6 * Lp (p - 1) - 3))%Z).
      { subst s1. repeat f_equal. clear - A5 ER H0 Hb Hp';lia. }
      rewrite ES.
      apply (fin_stepC KV [hd] Iv W G KE [] q ((- Iv - 1 + 4 * 4 ^ Z.of_nat q) / 2)%Z (6 * Lp (p - 1) - 3) (4 * (mvn (2 * q) q + 1) + 12 * q) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind (p - 1) g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L (p - 1) g r)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [reflexivity|].
        split; [exact EF2|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. rewrite EZ. apply RL.
Qed.
Definition olen1 (o : sobj) : nat :=
  match o with
  | OA gs g => tlenN gs + (15 + N.to_nat g)
  | OB p g2 => length (fzBL p (N.to_nat g2))
  | OT hs g => tlenN hs + (14 + N.to_nat g)
  end.
Fixpoint olen (os : list sobj) : nat := match os with [] => 0 | o :: t => olen1 o + olen t end.
Theorem vobjXC_ok s o s' : vobjX s o = Some s' -> StepOKC s (fun r => objsV [o] r) (olen1 o) s'.
Proof.
  intro H. destruct o as [gs g|p g2|hs g]; cbn [vobjX vobj objsV olen1] in *.
  - destruct (vtrain s gs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKC_trans s _ _ s1 _ _ s' (vtrainC_ok gs s s1 E1) (vendC_ok s1 true g s' H)).
  - destruct (vfrzX s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pX s p))) as [s2|] eqn:E2; [|discriminate].
    pose proof (StepOKC_trans s1 _ _ s2 _ _ s' (vtrainC_ok (dtsN (pX s p)) s1 s2 E2) (vendC_ok s2 false (g2 - bnX s p) s' H)) as B.
    intros W G HR l n r. destruct (vfrzXC_ok s p g2 s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
    destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2, G2, n2. split; [exact HR2|]. split.
    + eapply evstep_trans; [exact R1|exact R2].
    + rewrite fbL_len in Q1. change (length (endc false)) with 14 in Q2. lia.
  - destruct (vtrain s hs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKC_trans s _ _ s1 _ _ s' (vtrainC_ok hs s s1 E1) (vendC_ok s1 false g s' H)).
Qed.
Theorem sweep_lawC os : forall s s', vsweepX s os = Some s' -> StepOKC s (objsV os) (olen os) s'.
Proof.
  induction os as [|o t IH]; intros s s' H; cbn [vsweepX] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|cbn [olen]; lia].
  - destruct (vobjX s o) as [s1|] eqn:E; [|discriminate].
    pose proof (StepOKC_trans s _ _ s1 _ _ s' (vobjXC_ok s o s1 E) (IH s1 s' H)) as B.
    intros W G HR l n r. destruct (B W G HR l n r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2, G2, n2. split; [exact HR2|]. split; [|exact Q2].
    destruct o; exact R2.
Qed.
End lin3e107_cfold.

Module lin3e136_gap.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3s7_blk lin3e15_psi lin3e17_any lin3e82_word
 lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3c1_entry lin3e51_blife lin3e51_wake lin3e93_sweep lin3e107_cons lin3e107_cfold lin3s3_fdesc.
Local Open Scope nat_scope.
Lemma canon_gap k Hd q Iv W G : Rep (k, Hd, q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + hv Hd * p4 (S q))%Z -> 12 * q <= N.to_nat G ->
  exists Z c, okG Z /\ (1 <= idx Z)%N /\ length Z = q /\ (Ew Z = Iv + Z.of_N G + hv Hd * p4 (S q) - Z.of_nat c)%Z /\ c <= 12 * q /\
    forall l n r, exists n', cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd Z l n' ([S0]^^(N.to_nat G - c) *> r) /\
      n' + cl k Hd Z = n + cl k Hd W + c.
Proof.
  intros (Hne & LW & HH & HE) HL HG. rewrite p4_eq in *.
  assert (EW : (Ew W = Eh Hd W + hv Hd * 4 ^ Z.of_nat (S q))%Z) by (unfold Eh; rewrite LW; lia).
  assert (HE12 : (12 * Z.of_nat (length W) <= Ew W)%Z) by (rewrite LW; lia).
  destruct (norm_run (isV k) (kT k) Hd W 0inf 0 0inf HH (inOK_k k W Hne) Hne HE12) as (_ & A & B & C & D & E & F & _).
  set (t := tnorm (3 * length W) W) in *. set (Zf := itw t W) in *.
  exists Zf, (ckW W Zf). split; [exact A|]. split; [exact B|]. split; [lia|]. split; [lia|]. split; [lia|].
  assert (RR : forall l n r, cfgK k Hd W l n ([S0]^^(ckW W Zf) *> r) -[tm]->* cfgK k Hd Zf l (3 * t + n) r).
  { intros l n r. exact (proj1 (norm_run (isV k) (kT k) Hd W l n r HH (inOK_k k W Hne) Hne HE12)). }
  intros l n r. exists (3 * t + n). split.
  - replace (N.to_nat G) with (ckW W Zf + (N.to_nat G - ckW W Zf)) at 1 by lia. rewrite zeros_add. apply RR.
  - pose proof (conserve_K k Hd W n ([S0]^^(ckW W Zf)) k Hd Zf (3 * t + n) [] (fun l0 r0 => RR l0 n r0)) as CQ.
    rewrite len_p1 in CQ. cbn [length] in CQ. lia.
Qed.
Definition sof (q h rho : nat) : nat := if h =? 0 then rho + Lp q + 1 else rho + 1.
Lemma sof_le q h rho : rho < Lp q -> sof q h rho <= 2 * Lp q.
Proof. unfold sof. destruct (h =? 0); lia. Qed.
Lemma phiO_sof q h rho : h <= 1 -> 1 <= rho -> rho < Lp q -> phiO q (sof q h rho) = (2 :: [h]) ++ dg (blk q rho) ++ [0].
Proof.
  intros Hh H1 H2. unfold phiO, sof. destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb].
  - replace (rho + Lp q + 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (rho + Lp q + 1 <=? Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (rho + Lp q + 1 - Lp q - 1) with rho by lia. reflexivity.
  - replace (rho + 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (rho + 1 <=? Lp q) with true by (symmetry; apply Nat.leb_le; lia).
    replace (rho + 1 - 1) with rho by lia. reflexivity.
Qed.
Lemma phiVO_sof q h rho : h <= 1 -> 1 <= rho -> rho < Lp q -> phiVO q (sof q h rho) = (vbody [h] (blk q rho), vtail (blk q rho)).
Proof.
  intros Hh H1 H2. unfold phiVO, phiVO_hw, sof. destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb].
  - replace (rho + Lp q + 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (rho + Lp q + 1 <=? Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (rho + Lp q + 1 - Lp q - 1) with rho by lia. reflexivity.
  - replace (rho + 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (rho + 1 <=? Lp q) with true by (symmetry; apply Nat.leb_le; lia).
    replace (rho + 1 - 1) with rho by lia. reflexivity.
Qed.
Lemma can_blk Z q : okG Z -> length Z = q -> (1 <= idx Z)%N ->
  exists rho, Z = blk q rho /\ 1 <= rho /\ rho < Lp q /\ (3 * Z.of_nat rho = Ew Z + Z.of_N (cellsW Z) + 2 * Z.of_nat q)%Z.
Proof.
  intros HZ HL HI. destruct (okG_blk Z HZ) as (Hf & Hlt & Hb). rewrite HL in Hlt, Hb. rewrite LpN_eq in Hlt.
  exists (N.to_nat (idx Z)). split; [rewrite <- blkN_eq, N2Nat.id; symmetry; exact Hb|]. split; [lia|]. split; [lia|].
  pose proof (idx3 Z Hf) as E3. rewrite Ew_Ev, HL in E3. lia.
Qed.
Lemma p4_Lp q : p4 (S q) = (3 * Z.of_nat (Lp q) + 1)%Z.
Proof. rewrite p4_eq. pose proof (lin3e9_unit.pow4_Lp q) as E. rewrite LpN_eq in E. apply (f_equal Z.of_N) in E. rewrite N2Z.inj_pow in E. lia. Qed.
Definition W0 (p : nat) : list ps := blk p (Lp p - 3).
Lemma W0_facts p : 1 <= p -> okG (W0 p) /\ length (W0 p) = p /\ W0 p <> [] /\
  phiO p (2 * Lp p - 2) = (2 :: [0]) ++ dg (W0 p) ++ [0] /\ phiVO p (2 * Lp p - 2) = (vbody [0] (W0 p), vtail (W0 p)) /\
  (Ew (W0 p) + Z.of_N (cellsW (W0 p)) = p4 (S p) - 2 * Z.of_nat p - 10)%Z.
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as H5. unfold W0.
  assert (HN : (N.of_nat (Lp p - 3) < LpN p)%N) by (rewrite LpN_eq; lia).
  assert (Hok : okG (blk p (Lp p - 3))) by (rewrite <- blkN_eq; apply blk_okG; exact HN).
  assert (HL : length (blk p (Lp p - 3)) = p) by apply blk_len.
  split; [exact Hok|]. split; [exact HL|]. split; [intro E; rewrite E in HL; cbn in HL; lia|].
  pose proof (phiO_sof p 0 (Lp p - 3) ltac:(lia) ltac:(lia) ltac:(lia)) as E1.
  pose proof (phiVO_sof p 0 (Lp p - 3) ltac:(lia) ltac:(lia) ltac:(lia)) as E2.
  unfold sof in E1, E2. cbn [Nat.eqb] in E1, E2. replace (Lp p - 3 + Lp p + 1) with (2 * Lp p - 2) in E1, E2 by lia.
  split; [exact E1|]. split; [exact E2|].
  destruct (okG_blk _ Hok) as (Hf & _ & _). pose proof (idx3 _ Hf) as E3. rewrite Ew_Ev, HL in E3.
  rewrite <- blkN_eq in E3 at 1. rewrite idx_blkN in E3 by exact HN. rewrite p4_Lp. lia.
Qed.
Lemma level_cost_T T q s c : T = tE \/ T = t1 -> 2 <= q -> s <= 2 * Lp q ->
  roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) T = Some (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)), T, c) ->
  usedF (FO q T) s s + usedEnd (FO q T) + c + clO q s = 3 * s + 12 + clO (q - 1) (2 * Lp (q - 1) - 2).
Proof.
  intros HT Hq Hs HR.
  assert (HF : famOK (FO q T)) by exact HT.
  pose proof (usedF_eq (FO q T) s s HF ltac:(cbn [maxS]; lia) (le_n _)) as U.
  rewrite Nat.sub_diag in U. unfold cellsF, encF in U. cbn [phiF fst snd] in U.
  pose proof (roundT_cells _ _ _ _ _ (shedO q T)) as C2.
  assert (UE : usedEnd (FO q T) = 0).
  { unfold usedEnd, cdiff. cbn [phiF endF fst snd]. lia. }
  pose proof (roundT_cells _ _ _ _ _ HR) as C1.
  destruct (shed_out_split (q - 1)) as (Y & HY1 & HY2). replace (S (q - 1)) with q in HY1 by lia.
  rewrite HY1 in C2. rewrite <- HY2 in C1. cbn [rl rtl] in C1, C2.
  unfold clO. rewrite UE. lia.
Qed.
Definition offh (q h : nat) : Z := if h =? 0 then Z.of_nat (Lp q) + 1 else 1.
Definition bk (q h : nat) : Z := 3 * offh q h - Z.of_nat h + 2 * Z.of_nat q + 6 + Z.of_N (cellsW (W0 (q - 1))).
Lemma sof_off q h rho : Z.of_nat (sof q h rho) = (Z.of_nat rho + offh q h)%Z.
Proof. unfold sof, offh. destruct (h =? 0); lia. Qed.
Lemma offh3 q h : h <= 1 -> (3 * offh q h - Z.of_nat h = (1 - Z.of_nat h) * p4 (S q) + 2)%Z.
Proof. intro Hh. rewrite p4_Lp. unfold offh. destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb]; lia. Qed.
Lemma kT_ok k : kT k = tE \/ kT k = t1.
Proof. destruct k; cbn; auto. Qed.
Lemma cfgK_P k Hd W l n r : k <> KV -> cfgK k Hd W l n r = cfgR l n (regP Hd W) (tc (kT k) *> r).
Proof. intro Hk. destruct k; [reflexivity|reflexivity|congruence]. Qed.
Lemma cl_P k Hd W : k <> KV -> hok Hd = true -> cl k Hd W = 6 * length W + N.to_nat (cellsW W) + 8 + hc Hd + tlen (kT k).
Proof. intros Hk HH. unfold cl. destruct k; [| |congruence]; cbn [isV kT rin tin]; rewrite (rl_regP Hd W HH); reflexivity. Qed.
Theorem backoff k h q Iv W G : k <> KV -> 2 <= q -> Rep (k, [h], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * p4 (S q))%Z -> 12 * q <= N.to_nat G ->
  (Iv + Z.of_nat h * p4 (S q) + bk q h <= 0)%Z ->
  let G' := Z.to_nat (- (Iv + Z.of_nat h * p4 (S q) + bk q h)) in
  Rep (k, [0], q - 1, (Iv + 5 * p4 q)%Z) (W0 (q - 1)) (N.of_nat G') /\
  forall l n r, exists X,
    cfgK k [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k [0] (W0 (q - 1)) (ls l [2; X]) 2 ([S0]^^G' *> r) /\
    (Z.of_nat X = Z.of_nat (n + cl k [h] W) + Iv + Z.of_N G + (1 - Z.of_nat h) * p4 (S q) + Z.of_nat h * p4 (S q) - 4 * Z.of_nat q - 3 - Z.of_nat (tlen (kT k)))%Z /\
    (X + 4) + 2 + cl k [0] (W0 (q - 1)) + G' = n + cl k [h] W + N.to_nat G.
Proof.
  intros Hk Hq HR HL HG HB G'.
  destruct (canon_gap k [h] q Iv W G HR ltac:(cbn [hv]; exact HL) HG) as (Z & c & A & B & C & D & E & R).
  cbn [hv] in D.
  destruct (can_blk Z q A C B) as (rho & EZ & H1 & H2 & E3).
  destruct HR as (Hne & LW & HH & HE). pose proof HH as Hh. cbn [hok] in Hh. apply Nat.leb_le in Hh.
  pose proof (kT_ok k) as HT. set (T := kT k) in *.
  set (s := sof q h rho). pose proof (sof_le q h rho H2) as Hs. fold s in Hs.
  pose proof (Lp_ge5 (q - 1) ltac:(clear - Hq;lia)) as H5.
  destruct (conjO (q - 1) (2 * Lp (q - 1) - 1) T HT ltac:(lia)) as [c1 Hc1].
  replace (2 * Lp (q - 1) - 1 - 1) with (2 * Lp (q - 1) - 2) in Hc1 by lia.
  pose proof (level_cost_T T q s c1 HT Hq Hs Hc1) as LC.
  destruct (W0_facts (q - 1) ltac:(lia)) as (Hok0 & HL0 & Hne0 & EP0 & _ & EV0).
  assert (EPs : enc (phiO q s) = regP [h] Z) by (unfold s; rewrite (phiO_sof q h rho Hh H1 H2), EZ; reflexivity).
  assert (EP0' : enc (phiO (q - 1) (2 * Lp (q - 1) - 2)) = regP [0] (W0 (q - 1))) by (rewrite EP0; reflexivity).
  unfold clO in LC. rewrite EPs, EP0' in LC. rewrite (rl_regP [h] Z HH), (rl_regP [0] (W0 (q - 1)) eq_refl), C, HL0 in LC. cbn [hc] in LC.
  pose proof (sof_off q h rho) as ES. fold s in ES. pose proof (offh3 q h Hh) as EO.
  replace (S (q - 1)) with q in EV0 by lia.
  set (b := usedF (FO q T) s s + usedEnd (FO q T) + c1) in *.
  assert (Eb : (Z.of_nat b = Ew Z + bk q h)%Z) by (unfold bk; lia).
  split.
  - split; [exact Hne0|]. split; [exact HL0|]. split; [reflexivity|].
    assert (EP4 : (p4 (S q) = 4 * p4 q)%Z) by (rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r; lia).
    unfold Eh. cbn [hv]. rewrite HL0. unfold G', bk. clear - E3 EO EP4 ES EV0 Eb HB Hq LC b s;lia.
  - intros l n r. destruct (R l n r) as (n' & Rn & Qn).
    destruct (fstep q T s n' (N.to_nat G - c) l r _ _ c1 HT Hq Hs Hc1 ltac:(fold b; lia)) as (_ & _ & Run). fold b in Run.
    exists (6 + 3 * s + n'). split; [|split].
    + eapply evstep_trans; [exact Rn|]. rewrite !cfgK_P by exact Hk. fold T. rewrite <- EPs, <- EP0'.
      replace G' with (N.to_nat G - c - b) by (unfold G'; (clear - D Eb Hq b;lia)). exact Run.
    + rewrite (cl_P k [h] Z Hk HH) in Qn. cbn [hc] in Qn. fold T in Qn. fold T. lia.
    + rewrite (cl_P k [h] Z Hk HH) in Qn. rewrite (cl_P k [0] (W0 (q - 1)) Hk eq_refl). cbn [hc] in *. fold T in Qn. fold T. unfold G'. lia.
Qed.
Definition gdead (q : nat) (Iv : Z) : Z := (- Iv - p4 (S q) - 8 * Z.of_nat (Lp (q - 1)) - 8)%Z.
Lemma cw0_le p : 1 <= p -> (Z.of_N (cellsW (W0 p)) <= 3 * Z.of_nat p)%Z.
Proof. intro Hp. destruct (W0_facts p Hp) as (_ & HL & _). pose proof (lin3e88_pure.cellsW_le (W0 p)) as H. rewrite HL in H. lia. Qed.
Lemma gdead_bk h q Iv : 2 <= q -> h <= 1 -> (0 <= gdead q Iv)%Z ->
  (Iv + Z.of_nat h * p4 (S q) + bk q h <= 0)%Z /\
  (- (Iv + Z.of_nat h * p4 (S q) + bk q h) = gdead q Iv + 8 * Z.of_nat (Lp (q - 1)) - 2 * Z.of_nat (q - 1) - 2 - Z.of_N (cellsW (W0 (q - 1))))%Z.
Proof.
  intros Hq Hh Hg. pose proof (offh3 q h Hh) as EO. pose proof (cw0_le (q - 1) ltac:(lia)) as HC. pose proof (Lp_ge (q - 1)) as HLp.
  unfold gdead, bk in *. split; (clear - EO HC HLp Hg Hq;lia).
Qed.
Theorem death_E h q Iv W G : 2 <= q -> Rep (KE, [h], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * p4 (S q))%Z -> 12 * q <= N.to_nat G -> (0 <= gdead q Iv)%Z ->
  forall l n r, exists X,
    cfgK KE [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->*
    ls l [2; X] {{C}}> [S1; S0] *> [S0] *> [S0]^^(6 * Lp (q - 1)) *> trainR (dts (q - 1)) (Db *> [S0]^^(Z.to_nat (gdead q Iv)) *> r) /\
    (Z.of_nat X = Z.of_nat (n + cl KE [h] W) + Iv + Z.of_N G + p4 (S q) - 4 * Z.of_nat q - 3)%Z.
Proof.
  intros Hq HR HL HG Hg l n r.
  pose proof HR as (_ & _ & HH & _). cbn [hok] in HH. apply Nat.leb_le in HH.
  destruct (gdead_bk h q Iv Hq HH Hg) as (HB & EG).
  destruct (backoff KE h q Iv W G ltac:(discriminate) Hq HR HL HG HB) as (_ & F).
  destruct (F l n r) as (X & R1 & EX & _). cbn [kT tlen tc length] in EX.
  exists X. split; [|lia].
  eapply evstep_trans; [exact R1|].
  set (p := q - 1) in *. assert (Hp : 1 <= p) by (unfold p; lia).
  destruct (W0_facts p Hp) as (_ & HL0 & _ & EP0 & _).
  rewrite cfgK_P by discriminate. cbn [kT].
  assert (EP0' : regP [0] (W0 p) = enc (phiO p (2 * Lp p - 2))) by (rewrite EP0; reflexivity).
  rewrite EP0'.
  set (D := 8 * Lp p + 4 * p + 9 - clO p (2 * Lp p - 2)).
  assert (Ecl : clO p (2 * Lp p - 2) = 6 * p + N.to_nat (cellsW (W0 p)) + 11).
  { unfold clO. rewrite <- EP0', (rl_regP [0] (W0 p) eq_refl), HL0. cbn [hc]. lia. }
  pose proof (cw0_le p Hp) as HC. pose proof (Lp_ge p) as HLp.
  set (g := Z.to_nat (gdead q Iv)).
  replace (Z.to_nat (- (Iv + Z.of_nat h * p4 (S q) + bk q h))) with (D + g) by (unfold D, g; lia).
  eapply evstep_trans; [exact (Bdesc p Hp (ls l [2; X]) D g r ltac:(unfold D; lia))|].
  eapply evstep_trans; [exact (walk_soundr _ _ _ (ls l [2; X]) _ (walk_dstk p) (ex_intro _ [] (or_introl eq_refl)))|].
  unfold CHr. cbn [ls rs rc]. rewrite rs_wtl. apply evstep_refl.
Qed.
End lin3e136_gap.

Module lin3e136_d1.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d26_walk lin3d27_death lin3d40_hp
 lin3m1_shed lin3d44_partial lin3s7_blk lin3e9_inv lin3e12_place lin3e82_word lin3e93_sweep lin3e107_cfold lin3e136_gap.
Local Open Scope nat_scope.
Lemma UKg_W0 p : 1 <= p -> (lin3e108_end.UKg p = 8 * Z.of_nat (Lp p) - 2 * Z.of_nat p - 2 - Z.of_N (cellsW (W0 p)))%Z.
Proof.
  intro Hp. rewrite (lin3e108_end.UKg_gen p Hp). unfold lin3e9_inv.kap, W0. rewrite LpN_eq.
  pose proof (lin3c1_entry.Lp_ge5 p Hp) as H5.
  replace (N.of_nat (Lp p) - 3)%N with (N.of_nat (Lp p - 3)) by lia. rewrite blkN_eq. lia.
Qed.
Theorem death_1 h q Iv W G : 2 <= q -> Rep (K1, [h], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * p4 (S q))%Z -> 12 * q <= N.to_nat G -> (0 <= gdead q Iv)%Z ->
  forall l n r, exists X,
    cfgK K1 [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->+
    ls l [2; X] {{C}}> [S1] *> [S0]^^(6 * Lp (q - 1) + 2) *>
      trainR (dtr (q - 1)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(Z.to_nat (gdead q Iv)) *> r) /\
    (Z.of_nat X = Z.of_nat (n + cl K1 [h] W) + Iv + Z.of_N G + p4 (S q) - 4 * Z.of_nat q - 4)%Z.
Proof.
  intros Hq HR HL HG Hg l n r.
  pose proof HR as (_ & _ & HH & _). cbn [hok] in HH. apply Nat.leb_le in HH.
  destruct (gdead_bk h q Iv Hq HH Hg) as (HB & EG).
  destruct (backoff K1 h q Iv W G ltac:(discriminate) Hq HR HL HG HB) as (_ & F).
  destruct (F l n r) as (X & R1 & EX & _). cbn [kT tlen tc length] in EX.
  exists X. split; [|lia].
  eapply evstep_progress_trans; [exact R1|].
  set (P := q - 1) in *. assert (HP : 1 <= P) by (unfold P; lia).
  destruct (W0_facts P HP) as (_ & HL0 & _ & EP0 & _).
  rewrite cfgK_P by discriminate. cbn [kT].
  assert (EP0' : regP [0] (W0 P) = enc (phiO P (2 * Lp P - 2))) by (rewrite EP0; reflexivity).
  rewrite EP0'.
  pose proof (UKg_W0 P HP) as EU. unfold lin3e108_end.UKg in EU.
  set (G' := Z.to_nat (- (Iv + Z.of_nat h * p4 (S q) + bk q h))) in *.
  set (lb := ls l [2; X]).
  pose proof (train_free_x P (Z.of_nat G' - Uout P) G' lb [] [] 2 r HP (Forall_nil _) ltac:(lia) ltac:(unfold G'; lia)) as T.
  change (fresh P) with (2 * Lp P - 2) in T. cbn [app] in T.
  change (ls lb []) with lb in T.
  unfold wlist in T. cbn [app] in T. rewrite (Mdeath_hd P HP) in T.
  change (fw [] (repeat Tp (S (6 * Lp P - 1)))) with (repeat Tp (S (6 * Lp P - 1))) in T.
  change (tl0 (repeat Tp 7)) with (repeat Tp 6) in T.
  rewrite !rs_rep in T. fold (dtr P) in T.
  pose proof (Lp_pos P) as HLp.
  replace (S (6 * Lp P - 1)) with (6 * Lp P) in T by lia.
  replace (Z.to_nat (Z.of_nat G' - Uout P - Kd P)) with (Z.to_nat (gdead q Iv)) in T by (unfold G'; lia).
  replace ([S1; S0] *> [S0] ^^ (6 * Lp P) *> [S0] *> trainR (dtr P)
             (mk6 *> [S0] ^^ 6 *> Ddeath *> [S0] ^^ Z.to_nat (gdead q Iv) *> r))
    with ([S1] *> [S0] ^^ (6 * Lp P + 2) *> trainR (dtr P)
             (mk6 *> [S0] ^^ 6 *> Ddeath *> [S0] ^^ Z.to_nat (gdead q Iv) *> r)) in T.
  { exact T. }
  rewrite zeros_r. replace (6 * Lp P + 2) with (S (S (6 * Lp P))) by lia. reflexivity.
Qed.
End lin3e136_d1.

Module lin3e201_wake.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d26_walk lin3d27_death lin3d40_hp
 lin3m1_shed lin3s7_blk lin3e12_place lin3e82_word lin3e136_gap lin3d14_kappa lin3d18_frame lin3e101_hand lin3e51_vb lin3d26_debris.
Local Open Scope nat_scope.
Lemma spent P Y N g l r :
 2<=P -> Tp::T1::Y=enc (phiO P (2*Lp P-2)) ->
 N+rl (Tp::T1::Y)=8*Lp P+4*P+9 ->
 CBr (base l 2) [3] Y (tc t1 *> [S0]^^(N+g) *> r) -[tm]->*
 cfgR l (6*Lp P-7) (enc (phiO P 0)) (tc t1 *> [S0]^^(Z.to_nat (Kd P)+g) *> r).
Proof.
 intros HP EY HN. pose proof (lin3c1_entry.Lp_ge5 P ltac:(lia)) as HL.
 destruct (UO_step P t1 (2*Lp P-2) (or_intror eq_refl) ltac:(lia)) as (c & E & _ & C).
 rewrite <- EY in C.
 destruct (W0_facts P ltac:(lia)) as (_ & HL0 & _ & EP0 & _).
 assert (Ecl : rl (enc (phiO P (2 * Lp P - 2))) = 6 * P + N.to_nat (cellsW (W0 P)) + 11).
 { assert (EP0' : regP [0] (W0 P) = enc (phiO P (2 * Lp P - 2))) by (rewrite EP0; reflexivity).
   rewrite <- EP0', (rl_regP [0] (W0 P) eq_refl), HL0. cbn [hc]. lia. }
 rewrite EY,Ecl in HN.
 pose proof (lin3e136_d1.UKg_W0 P ltac:(lia)) as K. unfold lin3e108_end.UKg,Uout in K.
 destruct (jump_UO P (2*Lp P-2-1) 0 (Z.to_nat (Kd P)+g) l 2 r ltac:(lia) ltac:(lia))
    as (D & F & R).
 rewrite UO_zero in F. pose proof (Kd_nonneg P).
 replace (N+g) with (c+(D+(Z.to_nat (Kd P)+g))) by lia. rewrite zeros_add.
 eapply evstep_trans;[exact (lin3c1_entry.after_gadget (base l 2) Y t1 _ t1 c _ C)|].
 replace (6*Lp P-7) with (3*(2*Lp P-2-1-0)+2) by lia. exact R.
Qed.
Lemma shed_short p l n g r : 1<=p ->
 cfgR l n (enc (phiO (S p) 0)) (tc t1 *> [S0]^^(Z.to_nat (Kd (S p))+g) *> r) -[tm]->+
 lin3w_wipe.CHr l (dstk ((3+n)::Mdeath p 2)) (repeat Tp 7) (Ddeath *> [S0]^^g *> r).
Proof.
 intro H. pose proof (Kd_nonneg p).
 assert (HK:(Kd (S p)=Kturn p+Kd p)%Z) by (destruct p;[lia|reflexivity]).
 pose proof (UO_nonneg p t1 (2*Lp p-2) (or_intror eq_refl) ltac:(lia)) as O. fold (Uout p) in O.
 set (G:=Z.to_nat (Uout p+Kd p)+g).
 destruct (shed_margin p t1 G l n r (or_intror eq_refl) H) as (c & J & C).
 assert (E:(Z.of_nat c=Kturn p-Uout p)%Z) by (unfold Uout,UO,Kturn,muZ in *;lia).
 replace (Z.to_nat (Kd (S p))+g) with (c+G) by (unfold G;lia).
 destruct (death_casc_exact p H (lin3s_shed.shed_base l (3+n)) 2 G r ltac:(unfold G;lia))
  as (b & F & R). replace b with g in R by (unfold G in F;lia).
 rewrite shed_base_ls, CHr_ls in R.
 exact (progress_trans _ _ _ _ J R).
Qed.
Lemma fw_back D m : D<>[] ->
 fw (stk D) (repeat Tp (S m)) = enc (inc_head D) ++ repeat Tp m.
Proof.
 intros A. unfold fw. apply lin3d0_closure.fw_walk.
 rewrite walk_stk by (try exact A;reflexivity). reflexivity.
Qed.
Definition back1 p g r := trainR (dtr p) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> r).
Lemma stack1 P Y N g D l m r :
 2<=P -> Tp::T1::Y=enc (phiO P (2*Lp P-2)) ->
 N+rl (Tp::T1::Y)=8*Lp P+4*P+9 -> D<>[] ->
 CBr (base l m) (stk (D++[0])) [] ([S1] *> rs (T1::Y) ([S1] *> [S0]^^(N+g) *> r)) -[tm]->*
 cfgR l m (enc (inc_head D)) ([S0]^^(6*Lp P-3) *> back1 P g r).
Proof.
 intros HP EY HN HD. rewrite stk_snoc. change (0+2) with 2.
 eapply evstep_trans;[apply wake1_r|].
 eapply evstep_trans;[exact (spent P Y N g _ r HP EY HN)|].
 destruct P as [|p]; [lia|].
 eapply evstep_trans;[apply progress_evstep;apply shed_short;lia|].
 rewrite CHr_ls. rewrite <- (app_nil_r (stk D)).
 assert (K:Forall (le 2) (stk D)).
 { unfold stk. apply Forall_rev,Forall_forall. intros x Hx. apply in_map_iff in Hx.
   destruct Hx as (y & <- & _). lia. }
 eapply evstep_trans;[exact (walk_top_dstk_x [] _ _ _ [] _ _ _ (Forall_nil _) K startsPO_7)|].
 rewrite (fw_back _ _ HD). change (tl0 (fw [] (repeat Tp 7))) with (repeat Tp 6).
 rewrite rs_app, !rs_rep, zeros_r.
 pose proof (lin3c1_entry.Lp_ge5 (S p) ltac:(lia)).
 replace (S (3+(6*Lp (S p)-7))) with (6*Lp (S p)-3) by lia.
 unfold back1,dtr. destruct p; [lia|]. apply evstep_refl.
Qed.
End lin3e201_wake.

Module lin3e201_absorb.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e90_dig lin3e90_inv
 lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e107_frzv lin3e126_frz2 lin3e201_wake.
Local Open Scope nat_scope.
Section Frz2.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p' (2 * Lp p' - 2)).
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p' + 4 * p' + 9.
Lemma wake_touch1 D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S1] *> [S0]^^(N + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> back1 p' g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  rewrite stkL_stk. change (1 :: rev (0 :: K3)) with ((1 :: rev K3) ++ [0]).
  eapply evstep_trans; [apply (stack1 p' Y N g (1 :: rev K3) l (3 + n) r Hp EY HN); discriminate|].
  apply evstep_refl.
Qed.
Theorem absorb1 h X : h <= 1 -> X <> [] -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X + 1) (length X)) + 1) + 32 * Z.of_nat (length X) + 46 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h))%Z ->
  4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 43 <= 6 * Lp p' ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [h'] Z + Z.of_nat c = 4 * (Eh [h] X - 2) + 2)%Z /\ c <= 4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^2 *> fzV Y ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> back1 p' g r).
Proof.
 exact (frozen_t1_g2_law_hdN (6 * Lp p') Y (fun r => [S1] *> [S0]^^(N + g) *> r) (fun r => back1 p' g r) (wake_touch1) h X).
Qed.
End Frz2.
End lin3e201_absorb.

Module lin3e612_life.
Import Individual62 lin3e51_blife lin3t_round lin3k_phi lin3b1_jump lin3e136_gap lin3e136_d1 lin3e82_word lin3e108_end lin3d27_death lin3c1_entry
 lin3d25_comp.
Local Open Scope nat_scope.
Lemma level_cost_one q s c : 2 <= q -> s <= 2 * Lp q ->
  roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) t1 = Some (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)), t1, c) ->
  usedF (FO q t1) s s + usedEnd (FO q t1) + c + clO q s = 3 * s + 12 + clO (q - 1) (2 * Lp (q - 1) - 2).
Proof.
  intros Hq Hs HR.
  assert (HF : famOK (FO q t1)) by (right; reflexivity).
  pose proof (usedF_eq (FO q t1) s s HF ltac:(cbn [maxS]; lia) (le_n _)) as U.
  rewrite Nat.sub_diag in U. unfold cellsF, encF in U. cbn [phiF fst snd tlen tc length] in U.
  pose proof (roundT_cells _ _ _ _ _ (shedO q t1)) as C2. cbn [tlen tc length] in C2.
  assert (UE : usedEnd (FO q t1) = 0).
  { unfold usedEnd, cdiff. cbn [phiF endF fst snd tlen tc length]. lia. }
  pose proof (roundT_cells _ _ _ _ _ HR) as C1. cbn [tlen tc length] in C1.
  destruct (shed_out_split (q - 1)) as (Y & HY1 & HY2). replace (S (q - 1)) with q in HY1 by lia.
  rewrite HY1 in C2. rewrite <- HY2 in C1. cbn [rl rtl] in C1, C2.
  unfold clO. rewrite UE. lia.
Qed.
Lemma enough_child p : 1<=p ->
 (Uout p + Kd p + Z.of_nat (clO p (2*Lp p-2))=8*Z.of_nat (Lp p)+4*Z.of_nat p+9)%Z.
Proof.
 intro P. destruct (W0_facts p P) as (_ & L & _ & E & _).
 pose proof (lin3e136_d1.UKg_W0 p P) as U. unfold UKg in U.
 assert (C:regP [0] (W0 p)=enc (phiO p (2*Lp p-2))) by (rewrite E;reflexivity).
 unfold clO. rewrite <-C, (rl_regP [0] (W0 p) eq_refl), L. cbn [hc]. lia.
Qed.
End lin3e612_life.
