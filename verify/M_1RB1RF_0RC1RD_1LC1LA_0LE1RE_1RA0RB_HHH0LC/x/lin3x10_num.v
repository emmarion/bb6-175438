From L3 Require lin3e38_lvk lin3e702_origin lin3e772_res lin3x10_contact lin3x10_even.
From Coq Require Import Lia List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e9_inv.
From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_ucls lin3e17_word lin3e17_abs lin3e17_law lin3e27_merge lin3e28_crit lin3e28_merge lin3e20_zone lin3e35_kap lin3e35_cst.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma Cw_gen n : (1 <= n)%nat ->
  Cw (S n) true = - 12 * Z.of_N (LpN n) - 2 * Z.of_nat n - 13 - Z.of_N (kapG 1 (S n)) - Z.of_N (kapG 3 n) + Z.of_N (kapG 2 n).
Proof.
  intro Hn. unfold Cw, Kc, offR. cbn [isOdd levF baseF tlen tc length regN N.eqb].
  rewrite psiO_gen, uE_zero. pose proof (cQ_gen n Hn) as E. rewrite LpN_S. lia.
Qed.
Theorem offset_gen K z : (1 <= K)%nat ->
  lin3e772_res.offset K false (KR K) z =
  4 * z + 8 * Z.of_nat K + 7 + 4 * Z.of_N (kapG 3 K) + Z.of_N (kapG 1 (S K)) - Z.of_N (kapG 2 K) - 16 * 4 ^ Z.of_nat K.
Proof.
  intro HK. unfold lin3e772_res.offset. rewrite lin3e702_origin.origin_shift, (Cw_gen K HK), (KR_KU K HK), (KU_closed K HK), kap_kapG.
  pose proof (pow4_L K) as E. rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in * by lia. pose proof (LpN_pos K). lia.
Qed.
Lemma land_ev K r Z0 : (2 <= K)%nat -> (r mod 4 = 2)%N -> (9 * N.of_nat K + 110 <= r)%N ->
  Land K (AP K - (Z.of_N r - 2)) Z0 -> lin3x10_even.EvLand K r.
Proof.
  intros HK R4 Rl HL.
  assert (EY : Y1 K r = AP K - (Z.of_N r - 2)) by (unfold Y1; pose proof (N.div_mod r 4 ltac:(lia)); lia).
  destruct HL as [u y Hu Hy Hok Hl HE | u Hu Hok Hl HE].
  - left. exists y. split; [exact Hy|]. exists u, false. unfold LandW, RloG. cbn [ub uvi uvo lin3x10_even.evcls].
    split; [exact R4|]. split; [lia|]. split; [exact Hu|]. split; [exact Hl|]. split; [exact Hok|].
    split; [exact (proj1 (okG_gen u y Hu Hy Hok))|]. rewrite EY, HE. lia.
  - right. exists u, false. unfold LandW, RloG. cbn [ub uvi uvo lin3x10_even.event].
    split; [exact R4|]. split; [lia|]. split; [exact Hu|]. split; [exact Hl|]. split; [exact Hok|].
    split; [exact (proj1 (okG_ent u Hu Hok))|]. rewrite EY, HE. lia.
Qed.
Theorem evland_win K r j : (2 <= K)%nat -> (j <= K)%nat -> (r mod 4 = 2)%N -> (9 * N.of_nat K + 110 <= r)%N ->
  let T := (AP K - (Z.of_N r - 2)) in
  0 <= T < 4 ^ Z.of_nat (S K) -> T mod 4 = 0 -> crB K j (Z.to_N T) = true -> lin3x10_even.EvLand K r.
Proof.
  intros HK Hj R4 Rl T HT T4 W. destruct (crB_spec K j _ W) as [Ok Sl].
  assert (Ok' : okW (lowW (Z.to_N T) K)) by (apply (okW_win _ K j Hj Ok); lia).
  assert (P4 : Z.of_N (4 ^ N.of_nat (S K)) = 4 ^ Z.of_nat (S K)) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (M4 : (Z.to_N T mod 4 = 0)%N).
  { apply N2Z.inj. rewrite N2Z.inj_mod, Z2N.id by lia. exact T4. }
  pose proof (landF_gen K (Z.to_N T) M4 ltac:(lia) Ok') as LF. rewrite Z2N.id in LF by lia.
  exact (land_ev K r _ HK R4 Rl (landF_ok K T _ HK LF)).
Qed.
Theorem cost_small K z : (12 <= K)%nat -> 0 <= z ->
  15 * lin3e772_res.offset K false (KR K) z <= 112 * 4 ^ Z.of_nat K ->
  lin3x10_contact.wordCost K z <= 1200 * (4 ^ Z.of_nat K * 4 ^ Z.of_nat K).
Proof.
  intros HK Hz HD. assert (HK1 : (1 <= K)%nat) by lia.
  rewrite (offset_gen K z HK1) in HD. unfold lin3x10_contact.wordCost, PEc.
  rewrite lin3e702_origin.origin_shift, (Cw_gen K HK1), (KR_KU K HK1), (KU_closed K HK1), kap_kapG.
  pose proof (cK_closed K) as EC. pose proof (pow4_L K) as EL.
  pose proof (kapG_le 1 (S K)) as B1. pose proof (kapG_le 2 K) as B2. pose proof (kapG_le 3 K) as B3.
  replace (PEof K) with (S (2 * K + 3)) by (unfold PEof; lia).
  rewrite psiE_gen. pose proof (cOv_gen (2 * K + 3)) as Eo. pose proof (kapG_le 1 (S (2 * K + 3))) as B4. pose proof (kapG_le 1 (2 * K + 3)) as B5.
  pose proof (lin3e38_lvk.p4_lin K ltac:(lia)) as Pl.
  assert (Big : 16777216 <= 4 ^ Z.of_nat K).
  { change 16777216 with (4 ^ 12). apply Z.pow_le_mono_r; lia. }
  cbn [hdd]. replace (S K - 1)%nat with K by lia.
  replace (2 * S K - 3)%nat with (2 * K - 1)%nat by lia.
  assert (E16 : 16 ^ Z.of_nat K = 4 ^ Z.of_nat K * 4 ^ Z.of_nat K).
  { change 16 with (4 * 4) at 1. rewrite Z.pow_mul_l. reflexivity. }
  assert (E2 : 4 * 4 ^ Z.of_nat (2 * K - 1) = 4 ^ Z.of_nat K * 4 ^ Z.of_nat K).
  { rewrite <- Z.pow_add_r by lia. rewrite <- Z.pow_succ_r by lia. f_equal. lia. }
  rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in * by lia. rewrite E16 in EC.
  set (X := 4 ^ Z.of_nat K) in *. set (Y := 4 ^ Z.of_nat (2 * K - 1)) in *.
  set (l := Z.of_N (LpN K)) in *.
  assert (X2 : 16777216 * X <= X * X) by (clear - Big; nia).
  assert (K0 : 0 <= Z.of_nat K) by lia.
  assert (Kz : 100 * (Z.of_nat K * X) <= X * X) by (clear - Pl Big; nia).
  assert (Zb : 4 * z <= 24 * X) by (clear - HD Pl Big B1 B2 B3 K0; lia).
  assert (Zx : 4 * (X * z) <= 24 * (X * X)) by (clear - Zb Big; nia).
  assert (L3 : 3 * l = 4 * X - 1) by (clear - EL; lia).
  assert (Lx : 3 * (X * l) = 4 * (X * X) - X) by (clear - L3; nia).
  set (k1 := Z.of_N (kapG 1 (S K))) in *. set (k2 := Z.of_N (kapG 2 K)) in *. set (k3 := Z.of_N (kapG 3 K)) in *.
  assert (K1x : 0 <= X * k1 <= 3 * (Z.of_nat K * X) + 3 * X) by (assert (0 <= k1 <= 3 * Z.of_nat K + 3) by (unfold k1; clear - B1; lia); clear - H Big; nia).
  assert (K2x : 0 <= X * k2 <= 3 * (Z.of_nat K * X) + 3 * X) by (assert (0 <= k2 <= 3 * Z.of_nat K + 3) by (unfold k2; clear - B2; lia); clear - H Big; nia).
  assert (K3x : 0 <= X * k3 <= 3 * (Z.of_nat K * X) + 3 * X) by (assert (0 <= k3 <= 3 * Z.of_nat K + 3) by (unfold k3; clear - B3; lia); clear - H Big; nia).
  replace (128 * X * z) with (128 * (X * z)) by ring.
  match goal with |- context [- 32 * (X * ?a - ?c)] => replace (- 32 * (X * a - c)) with
     (- 32 * (12 * (X * l) - 8 * (Z.of_nat K * X) - 11 * X - 4 * (X * k3) - X * k1 + X * k2 + 16 * (X * X)) + 32 * c) by ring end.
  lia.
Qed.
