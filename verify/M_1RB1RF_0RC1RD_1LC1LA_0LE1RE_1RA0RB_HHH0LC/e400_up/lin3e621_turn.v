From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endd.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e107_frzv lin3e138_life1 lin3e612_core lin3e621_count.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma covers_both a b c : 1<=b -> a<=b*a /\ a<=b*(a+c).
Proof.
 intro H. split;nia.
Qed.
Section FrzV.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p' (2 * Lp p' - 2)).
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p' + 4 * p' + 9.
Lemma count_first B0 lo P0 : lo <= 2 -> Inv (B0 ++ [lo; 0]) -> potD 1 (B0 ++ [lo; 0]) <= P0 ->
  (6 <= fst (fin (B0 ++ [lo; 0%nat])))%Z -> (0 <= snd (fin (B0 ++ [lo; 0%nat])))%Z ->
  exists j K3, j<=P0+2*mvn (length B0) P0+3 /\ Inv (rev K3) /\ (2 * fs (rev K3) = snd (fin (B0 ++ [lo; 0%nat])) + 1)%Z /\ length K3 = length B0 + 1 /\
    potD 1 (rev K3) <= mvn (length B0) P0 /\
    forall l n r, cfgR l n (enc (2 :: B0)) (tc (tailOf lo) *> [S0]^^1 *> lin3e107_frzv.fzV Y ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> fbehind1 p' g r).
Proof.
  intros Hlo HS1 HS2 HS3 HS4.
  destruct (count_preV_core [] B0 lo 1 P0 ltac:(constructor) Hlo ltac:(lia) HS1 HS2)
    as (j & l & K1c & B' & lo' & Bj & Hl & B1 & B2 & B3 & B4 & EM & R1).
  rewrite <- B2 in HS3, HS4.
  destruct (dn_vA l K1c P0 Hl B1 HS3 HS4 B4) as (I1 & I2 & I3).
  set (m1 := 2 * length K1c * P0 + 4 * (length K1c + 1)) in *.
  destruct (count_preV00 (rev K1c ++ [l + 2]) m1 I1 I3) as (j2 & K2c & B2' & lo2' & Bj2 & C1 & C2 & C3 & C4 & EM2 & R2).
  assert (LK2 : length K2c = length K1c + 1) by (rewrite C3, length_app, length_rev; cbn [length]; lia).
  assert (C5 : (6 <= fst (st (0%nat :: 0%nat :: K2c)))%Z) by (rewrite C2, I2; cbn [fst]; clear - HS4; lia).
  destruct (dn_vB K2c m1 C1 C5 C4) as (J1 & [J2 J2'] & J3).
  set (m2 := 2 * length K2c * m1 + 4 * (length K2c + 1)) in *.
  destruct (count_preP2 (rev K2c) m2 t1 J1 J3) as (j3 & K3 & D3 & Bj3 & E1 & E2 & E3 & E4 & E5 & R3).
  destruct (dn_vC K3 m2 E1 E4) as (F1 & F2 & F3).
  exists (j3 + 1 + (1 + j2) + (1 + j)), K3. split.
  { assert (M:m1<=2*length K2c*m1) by (apply (proj1 (covers_both m1 (2*length K2c) 0 ltac:(rewrite LK2;lia)))).
    assert (N0:m2<=mvn (length B0) P0).
    { unfold mvn. rewrite <-B3. fold m1.
      replace (length K1c+2) with (length K1c+1+1) by lia.
      rewrite <-LK2. fold m2. apply (proj2 (covers_both m2 (2*length K2c) 1 ltac:(rewrite LK2;lia))). }
    assert (M2:m1<=m2) by (unfold m2;lia). lia. }
  split; [exact F1|].
  split; [rewrite F2, E2, <- B2; rewrite C2, I2 in J2'; cbn [snd fst] in J2'; lia|].
  split; [rewrite E3, length_rev; lia|].
  split.
  { assert (LK3 : length K3 = length K2c) by (rewrite E3, length_rev; reflexivity).
    unfold mvn. subst m2 m1. rewrite LK3, LK2, B3 in F3. replace (length B0 + 2) with (length B0 + 1 + 1) by lia. exact F3. }
  intros l0 n r. cbn [app] in R1, EM.
  eapply evstep_trans; [apply R1|].
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j + n) ([S1] *> rs (T1 :: T0 :: T1 :: Y) ([S1] *> [S0]^^(N + g) *> r)) EM) as RC.
  cbn [vdg vT vc] in RC.
  eapply evstep_trans; [apply progress_evstep; exact RC|].
  change (tc t1 *> [S1] *> rs (T1 :: T0 :: T1 :: Y) ([S1] *> [S0]^^(N + g) *> r))
    with (tc t11 *> [S0]^^1 *> mk6 *> [S0]^^0 *> rs (T1 :: Y) ([S1] *> [S0]^^(N + g) *> r)).
  eapply evstep_trans; [apply R2|].
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j2 + (3 + (3 * j + n))) (rs (T1 :: Y) ([S1] *> [S0]^^(N + g) *> r)) EM2) as RC2.
  eapply evstep_trans; [apply progress_evstep; exact RC2|].
  eapply evstep_trans; [apply R3|].
  eapply evstep_trans; [apply progress_evstep; exact (wake_touch_one p' Y Hp EY N g HN D3 K3 l0 _ r E5)|].
  replace (3 * (j3 + 1 + (1 + j2) + (1 + j)) + n) with (3 + (3 * j3 + (3 + (3 * j2 + (3 + (3 * j + n)))))) by lia.
  apply evstep_refl.
Qed.
Theorem count_frozen h X : h <= 1 -> X <> [] -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mvn (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mvn (2 * length X) (length X) + 1) + 12 * length X + 3 <= 6 * Lp p' ->
  exists Z k c, k<=6*Lp p' /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - 1) - 1 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mvn (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^1 *> lin3e107_frzv.fzV Y ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehind1 p' g r).
Proof.
  intros Hh HX HE HS HR. destruct (snoc_ex X HX) as (u & y & EX).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4).
  assert (ED : [h] ++ dg X ++ [0] = ([h] ++ dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4. pose proof (p4pos (length X)) as HP4.
  assert (LB : length ([h] ++ dg u ++ [phi_ y]) = 2 * length X).
  { rewrite EX, !length_app, dg_len. cbn [length]. lia. }
  destruct (count_first ([h] ++ dg u ++ [phi_ y]) (plo y) (length X) (plo_le y) S1 S2
              ltac:(h01 h; lia) ltac:(h01 h; lia)) as (j & K3 & Bj & F1 & F2 & F3 & F4 & R1).
  rewrite LB in Bj,F3, F4.
  destruct (count_finish tE [] (rev K3) (mvn (2 * length X) (length X)) (length X) (or_introl eq_refl) eq_refl F1 F4
              ltac:(rewrite length_rev; lia) LX ltac:(h01 h; lia)) as (Z & k & c & Bk & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + j), c. split; [lia|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l0 n r. rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (6 * Lp p' - 3) with (c + (6 * Lp p' - 3 - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
End FrzV.
