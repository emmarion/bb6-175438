From L3 Require Import c0_to_c0_closure c3_to_d28_climb d40_to_r20_jumpc e12_to_e17_bval e16_to_e16_chk e19_chain_to_chain e22_aend_to_aend
 e26_to_e485_digits e27_to_e28_merge e28_to_e272_landing e33_to_e36_yz e35_to_e36_word e35_to_e702_cancel.
From BusyCoq Require Import Individual62.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e19_can lin3e35_kap.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e17_law lin3e17_bval lin3e19_head lin3e19_can
 lin3e22_climb lin3e27_merge lin3e28_crit lin3e28_cert lin3e33_lean lin3e35_kap lin3e35_cst lin3e35_hcr lin3e35_wok lin3e35_size lin3e35_mwin
 lin3e36_yz.
From Coq Require Import List Arith Lia NArith ZArith Znumtheory Zpow_facts Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint rep (x : ps) (t : list ps) (m : nat) : list ps := match m with O => t | S m' => x :: rep x t m' end.
Lemma rep_len x t : forall m, length (rep x t m) = (m + length t)%nat.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [rep length]. rewrite IH. lia. Qed.
Lemma rep_NF x t : nfz x = true -> NF t -> forall m, NF (rep x t m).
Proof. intros Hx Ht. induction m as [|m IH]; [exact Ht|]. cbn [rep]. constructor; assumption. Qed.
Lemma rep_app x t v : forall m, rep x t m ++ v = rep x (t ++ v) m.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [rep app]. rewrite IH. reflexivity. Qed.
Lemma rep_shift x t : forall m, rep x (x :: t) m = x :: rep x t m.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [rep]. rewrite IH. reflexivity. Qed.
Lemma rep_Tv x t : forall m, 3 * Tv (rep x t m) + tdg x * p4 (S (length t)) = 3 * Tv t + tdg x * p4 (S (m + length t)).
Proof.
  induction m as [|m IH]; [reflexivity|]. cbn [rep Tv]. rewrite rep_len.
  replace (N.of_nat (S (S m + length t))) with (N.succ (N.of_nat (S (m + length t)))) by lia. rewrite N.pow_succ_r'.
  revert IH. generalize (p4 (S (m + length t))), (Tv (rep x t m)), (p4 (S (length t))), (Tv t). intros a b c d IH. lia.
Qed.
Lemma okS_repB t l s : okS t = Some (l, s) -> forall m, exists s', okS (rep pB t m) = Some (LpN (length (rep pB t m)), s') /\ s <= s'.
Proof.
  intros Ht. induction m as [|m (s1 & E & Hs)].
  - exists s. cbn [rep]. rewrite Ht, (okS_len t l s Ht). split; [reflexivity|lia].
  - cbn [rep okS length]. rewrite E. pose proof (LpN_pos (length (rep pB t m))) as Hp.
    eexists. split; [rewrite !LpN_S; reflexivity|]. lia.
Qed.
Lemma rpu_repB t : forall m, rpu 1 (rep pB t m) = rep pB (rpu 1 t) m.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [rep rpu phi_ plo mk]. rewrite IH. reflexivity. Qed.
Lemma crB4_word n j w : NF w -> length w = j -> okb w = true -> Tv w + 4 * N.of_nat n + 7 <= p4 (S j) -> crB4 n j (Tv w) = true.
Proof. intros Hn Hl Ho Hs. subst j. unfold crB4. rewrite (lowW_Tv w Hn), Ho. apply N.leb_le in Hs. rewrite Hs. reflexivity. Qed.
Lemma crB_word n j w : NF w -> length w = j -> okb w = true -> Tv w + 8 * N.of_nat n + 7 <= p4 (S j) -> crB n j (Tv w) = true.
Proof. intros Hn Hl Ho Hs. subst j. unfold crB. rewrite (lowW_Tv w Hn), Ho. apply N.leb_le in Hs. rewrite Hs. reflexivity. Qed.
Lemma winC_word n k0 j y wa wb wl w1 : (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat -> 8 * N.of_nat n + 7 <= p4 k0 ->
  (3 <= j)%nat -> y mod 4 <> 3 -> y mod 256 = 189 ->
  NF wa -> length wa = j -> okb wa = true -> Tv wa + 4 * N.of_nat n + 7 <= p4 (S j) ->
  (p4 (S j) - (2 * y + 2) mod p4 (S j)) mod p4 (S j) = Tv wa ->
  NF wb -> length wb = j -> okb wb = true -> Tv wb + 8 * N.of_nat n + 7 <= p4 (S j) -> (4 * Tv wa + 8) mod p4 (S j) = Tv wb ->
  NF wl -> length wl = j -> okb wl = true -> Tv wl + 4 * N.of_nat n + 7 <= p4 (S j) -> (y + 3) mod p4 (S j) = Tv wl ->
  NF w1 -> length w1 = j -> y - 1 = Tv w1 -> w3B (4 * N.of_nat n) w1 = true ->
  winC n k0 j 0 y = true.
Proof.
  intros H1 H2 H3 H4 Hj Hy4 Hy256 Na La Oa Sa Ea Nb Lb Ob Sb Eb Nl Ll Ol Sl El N1 L1 E1 HW.
  unfold winC. cbv zeta. rewrite Ea, Eb, El, E1.
  rewrite (proj2 (Nat.leb_le _ _) H1), (proj2 (Nat.leb_le _ _) H2), (proj2 (Nat.leb_le _ _) H3), (proj2 (N.leb_le _ _) H4).
  rewrite (proj2 (N.eqb_neq _ _) Hy4), (proj2 (N.eqb_eq _ _) Hy256), (proj2 (Nat.leb_le _ _) Hj).
  rewrite (crB4_word n j wa Na La Oa Sa), (crB_word n j wb Nb Lb Ob Sb), (crB4_word n j wl Nl Ll Ol Sl).
  rewrite <- L1. rewrite (lowW_Tv w1 N1), HW. reflexivity.
Qed.
Definition wy1 (k : nat) : list ps := pD :: pC :: rep pB [pB; lin3k_phi.pA; lin3k_phi.pA] k.
Definition wyl (k : nat) : list ps := pD :: pC :: rep pB [lin3k_phi.pA; pD; pD] k.
Definition wea (k : nat) : list ps := lin3k_phi.pA :: pD :: rep pB [pB; pD; pC] k.
Definition web (k : nat) : list ps := pD :: rep pB [pB; pD; pC; pB] k.
Definition wRr (k : nat) : list ps := lin3k_phi.pA :: pD :: rep pB [pB; pD; pDp] k.
Definition YcN (k : nat) : N := Tv (wy1 k) + 1.
Section Words.
Variable k : nat.
Let v := p4 k.
Lemma pw e : p4 (S (k + e)) = 4 * p4 e * v.
Proof. unfold v. replace (N.of_nat (S (k + e))) with (N.succ (N.of_nat e + N.of_nat k)) by lia. rewrite N.pow_succ_r', N.pow_add_r. lia. Qed.
Lemma pw2 e : p4 (S (S (k + e))) = 16 * p4 e * v.
Proof. replace (N.of_nat (S (S (k + e)))) with (N.succ (N.of_nat (S (k + e)))) by lia. rewrite N.pow_succ_r', pw. lia. Qed.
Lemma pw3 e : p4 (S (S (S (k + e)))) = 64 * p4 e * v.
Proof. replace (N.of_nat (S (S (S (k + e))))) with (N.succ (N.of_nat (S (S (k + e))))) by lia. rewrite N.pow_succ_r', pw2. lia. Qed.
Lemma wy1_len : length (wy1 k) = (k + 5)%nat. Proof. unfold wy1. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wyl_len : length (wyl k) = (k + 5)%nat. Proof. unfold wyl. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wea_len : length (wea k) = (k + 5)%nat. Proof. unfold wea. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma web_len : length (web k) = (k + 5)%nat. Proof. unfold web. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wRr_len : length (wRr k) = (k + 5)%nat. Proof. unfold wRr. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wy1_NF : NF (wy1 k). Proof. unfold wy1. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma wyl_NF : NF (wyl k). Proof. unfold wyl. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma wea_NF : NF (wea k). Proof. unfold wea. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma web_NF : NF (web k). Proof. unfold web. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma wy1_Tv : 3 * Tv (wy1 k) = 1280 * v + 52.
Proof.
  unfold wy1. cbn [Tv length tdg]. rewrite rep_len. cbn [length]. rewrite pw2, pw.
  pose proof (rep_Tv pB [pB; lin3k_phi.pA; lin3k_phi.pA] k) as T. cbn [Tv tdg length] in T. rewrite pw in T.
  change (p4 4) with 256 in T. change (p4 3) with 64 in *. change (p4 2) with 16 in T. change (p4 1) with 4 in T. lia.
Qed.
Lemma wyl_Tv : 3 * Tv (wyl k) = 1280 * v + 64.
Proof.
  unfold wyl. cbn [Tv length tdg]. rewrite rep_len. cbn [length]. rewrite pw2, pw.
  pose proof (rep_Tv pB [lin3k_phi.pA; pD; pD] k) as T. cbn [Tv tdg length] in T. rewrite pw in T.
  change (p4 4) with 256 in T. change (p4 3) with 64 in *. change (p4 2) with 16 in T. change (p4 1) with 4 in T. lia.
Qed.
Lemma wea_Tv : 3 * Tv (wea k) + 116 = 9728 * v.
Proof.
  unfold wea. cbn [Tv length tdg]. rewrite rep_len. cbn [length]. rewrite pw2, pw.
  pose proof (rep_Tv pB [pB; pD; pC] k) as T. cbn [Tv tdg length] in T. rewrite pw in T.
  change (p4 4) with 256 in T. change (p4 3) with 64 in *. change (p4 2) with 16 in T. change (p4 1) with 4 in T. lia.
Qed.
Lemma web_Tv : 3 * Tv (web k) + 440 = 2048 * v.
Proof.
  unfold web. cbn [Tv length tdg]. rewrite rep_len. cbn [length]. rewrite pw.
  pose proof (rep_Tv pB [pB; pD; pC; pB] k) as T. cbn [Tv tdg length] in T. rewrite pw in T.
  change (p4 5) with 1024 in T. change (p4 4) with 256 in *. change (p4 3) with 64 in T. change (p4 2) with 16 in T. change (p4 1) with 4 in T. lia.
Qed.
Lemma wRr_Tv : 3 * Tv (wRr k) + 128 = 9728 * v.
Proof.
  unfold wRr. cbn [Tv length tdg]. rewrite rep_len. cbn [length]. rewrite pw2, pw.
  pose proof (rep_Tv pB [pB; pD; pDp] k) as T. cbn [Tv tdg length] in T. rewrite pw in T.
  change (p4 4) with 256 in T. change (p4 3) with 64 in *. change (p4 2) with 16 in T. change (p4 1) with 4 in T. lia.
Qed.
Lemma M_v : p4 (S (k + 5)) = 4096 * v.
Proof. rewrite pw. reflexivity. Qed.
Lemma Yc_3 : 3 * YcN k = 1280 * v + 55.
Proof. unfold YcN. pose proof wy1_Tv. lia. Qed.
Lemma wyl_ok : okb (wyl k) = true.
Proof.
  destruct (okS_repB [lin3k_phi.pA; pD; pD] 85 17 eq_refl k) as (s & E & Hs). unfold wyl.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_C _ _ _ E))).
Qed.
Lemma wea_ok : okb (wea k) = true.
Proof.
  destruct (okS_repB [pB; pD; pC] 85 37 eq_refl k) as (s & E & Hs). unfold wea.
  exact (okS_okb _ _ _ (okS_A _ _ _ (okS_D _ _ _ E) ltac:(lia))).
Qed.
Lemma web_ok : okb (web k) = true.
Proof.
  destruct (okS_repB [pB; pD; pC; pB] 341 157 eq_refl k) as (s & E & Hs). unfold web.
  exact (okS_okb _ _ _ (okS_D _ _ _ E)).
Qed.
Lemma wRr_ok : okb (wRr k) = true.
Proof.
  destruct (okS_repB [pB; pD; pDp] 85 39 eq_refl k) as (s & E & Hs). unfold wRr.
  exact (okS_okb _ _ _ (okS_A _ _ _ (okS_D _ _ _ E) ltac:(lia))).
Qed.
Lemma wy1_R : rpu (plo pD) (pC :: rep pB [pB; lin3k_phi.pA; lin3k_phi.pA] k) ++ [pDp] = wRr k.
Proof.
  cbn [plo rpu phi_ mk]. destruct k as [|k'].
  - reflexivity.
  - cbn [rep rpu phi_ plo mk]. rewrite rpu_repB. cbn [rpu phi_ plo mk app]. rewrite rep_app. cbn [app]. unfold wRr. cbn [rep]. rewrite rep_shift. reflexivity.
Qed.
Lemma w3B_y1 n : 3 * (4 * N.of_nat n + 7) + 9728 * v <= 12288 * v + 128 -> w3B (4 * N.of_nat n) (wy1 k) = true.
Proof.
  intro Hs. unfold wy1 at 1. cbn [w3B]. cbv zeta. rewrite wy1_R, wRr_ok, wRr_len, M_v.
  pose proof wRr_Tv as T. apply N.leb_le. lia.
Qed.
Theorem winC_words n : (2 <= k)%nat -> (3 * k + 17 <= n)%nat -> 8 * N.of_nat n + 7 <= 1024 * v ->
  winC n (k + 5) (k + 5) 0 (YcN k) = true.
Proof.
  intros Hk Hn Hs. pose proof wy1_Tv as T1. pose proof wyl_Tv as Tl. pose proof wea_Tv as Ta. pose proof web_Tv as Tb.
  pose proof Yc_3 as TY. pose proof M_v as EM.
  assert (Hv : exists v2, v = 16 * v2 /\ 1 <= v2).
  { exists (p4 (k - 2)). split; [|apply p4_pos]. unfold v. replace k with (2 + (k - 2))%nat at 1 by lia. rewrite p4_add. reflexivity. }
  destruct Hv as (v2 & Ev & Hv2).
  apply (winC_word n (k + 5) (k + 5) (YcN k) (wea k) (web k) (wyl k) (wy1 k)); try lia.
  - replace (k + 5)%nat with (S (k + 4)) by lia. rewrite pw. change (p4 4) with 256. lia.
  - apply wea_NF. - apply wea_len. - apply wea_ok.
  - rewrite EM. rewrite (N.mod_small (2 * YcN k + 2)) by lia.
    replace (4096 * v - (2 * YcN k + 2)) with (Tv (wea k)) by lia. apply N.mod_small. lia.
  - apply web_NF. - apply web_len. - apply web_ok.
  - rewrite EM. symmetry. apply (N.mod_unique _ _ 3); lia.
  - apply wyl_NF. - apply wyl_len. - apply wyl_ok.
  - rewrite EM. replace (YcN k + 3) with (Tv (wyl k)) by lia. apply N.mod_small. lia.
  - apply wy1_NF. - apply wy1_len.
  - apply w3B_y1. lia.
Qed.
End Words.
Local Open Scope Z_scope.
Lemma qK_closed p : 3 * Z.of_N (qK p) = 2 * 4 ^ Z.of_nat (S (S p)) - 32 - 6 * Z.of_nat p.
Proof.
  induction p as [|p IH]; [reflexivity|]. cbn [qK]. pose proof (LpN_Z (S p)) as EL.
  rewrite (Nat2Z.inj_succ (S (S p))), Z.pow_succ_r by lia. lia.
Qed.
Lemma offR_true q : offR (FO q t1) (regN true) = (LpN q + 1)%N.
Proof. reflexivity. Qed.
Lemma mod3 k X T t : 0 <= k -> 3 * (X - T) = 4 ^ k * t -> 0 <= T < 4 ^ k -> X mod 4 ^ k = T.
Proof.
  intros Hk H HT.
  assert (R : rel_prime (4 ^ k) 3).
  { apply rel_prime_sym. apply rel_prime_Zpower_r; [exact Hk|]. apply Zgcd_1_rel_prime. reflexivity. }
  assert (D : (4 ^ k | 3 * (X - T))) by (exists t; rewrite H; ring).
  apply (Gauss _ _ _ D) in R. destruct R as [s Hs].
  symmetry. apply (Zmod_unique X (4 ^ k) s T); [lia|]. lia.
Qed.
Theorem Ez_exact q K : (2 <= q)%nat ->
  PEc q K true + (4 * Z.of_nat (2 * q + 2) + 8) - OGc q K true
  = Cw q true + 3 * Z.of_N (LpN q) - Z.of_N (qK (q - 1)) - 2 * Z.of_nat q - 11.
Proof.
  intro Hq. unfold PEc, OGc, CB. rewrite offR_true. cbn [hdd Z.of_nat].
  generalize (4 ^ Z.of_nat (q - 1)), (4 ^ Z.of_nat (2 * q - 3)), (Cw q true), (lin3e17_law.cK (q - 1)), (Z.of_N (qK (q - 1))).
  intros a b cw ck qk. lia.
Qed.
Definition YcK (ka : nat) : Z := Z.of_N (YcN (ka - 1)).
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := PK ka.
Notation Kv := (KR P).
Notation UKv := (lin3d25_window.UoN P + lin3s6_kd.KdC P).
Notation Avv := (128 * 4 ^ Z.of_nat P).
Notation OGv := (OGc (S P) (KR P) true).
Notation PEv := (PEc (S P) (KR P) true).
Notation PE8v := (4 * Z.of_nat (2 * S P + 2) + 8).
Let mj := 4 ^ Z.of_nat (S (ka + 4)).
Lemma Yc_Z : 3 * YcK ka = 320 * 4 ^ Z.of_nat ka + 55.
Proof.
  unfold YcK. pose proof (Yc_3 (ka - 1)) as E. apply (f_equal Z.of_N) in E.
  rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, nat_N_Z in E. change (Z.of_N 4) with 4 in E.
  replace (Z.of_nat ka) with (Z.succ (Z.of_nat (ka - 1))) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma mj_u : mj = 1024 * 4 ^ Z.of_nat ka.
Proof. unfold mj. replace (Z.of_nat (S (ka + 4))) with (Z.of_nat ka + 5) by lia. rewrite Z.pow_add_r by lia. lia. Qed.
Lemma Yc_range : 0 <= YcK ka < mj.
Proof. pose proof Yc_Z. pose proof mj_u. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat ka) ltac:(lia) ltac:(lia)). lia. Qed.
Lemma mj_mZ : (mj | mZ (hK ka)).
Proof. unfold mj, mZ. apply (pow_divide ka Hk). pose proof (h_bd ka) as H. lia. Qed.
Lemma P_ka : (4 * ka + 30 <= P)%nat.
Proof. pose proof (P_l ka Hk) as EP. fold P in EP. pose proof (LpN_lin (ka - 1)) as Hl. fold (lK ka) in Hl. lia. Qed.
Lemma mj_P : (mj | 4 ^ Z.of_nat P).
Proof. unfold mj. apply (pow_divide ka Hk). pose proof P_ka. lia. Qed.
Theorem Br_K : 3 * (PEv + PE8v - OGv + Kv + UKv + 8) = 96 * 4 ^ Z.of_nat P - 45 * Z.of_nat P - 78.
Proof.
  pose proof P_ka as HPk. pose proof (Ez_exact (S P) Kv ltac:(lia)) as E0. replace (S P - 1)%nat with P in E0 by lia.
  unfold P in E0. rewrite (Cw_K ka Hk) in E0. fold P in E0.
  pose proof (KR_K ka Hk) as EK. pose proof (UK_K ka Hk) as EU. fold P in EK, EU.
  pose proof (qK_closed P) as EQ. pose proof (LpN_Z P) as EL. pose proof (LpN_Z (S P)) as EL'.
  pose proof (pow4S P) as Ep1. pose proof (pow4S (S P)) as Ep2. lia.
Qed.
Theorem Ez_K : (PEv + PE8v - OGv + Kv + UKv + 8 - 5 * clK ka) mod mj = YcK ka.
Proof.
  pose proof P_ka as HPk. pose proof (Ez_exact (S P) Kv ltac:(lia)) as E0. replace (S P - 1)%nat with P in E0 by lia.
  unfold P in E0. rewrite (Cw_K ka Hk) in E0. fold P in E0.
  pose proof (KR_K ka Hk) as EK. pose proof (UK_K ka Hk) as EU. fold P in EK, EU.
  pose proof (qK_closed P) as EQ. pose proof (LpN_Z P) as EL. pose proof (LpN_Z (S P)) as EL'.
  pose proof (clK_15 ka Hk) as Ec. apply Z.mod_divide in Ec; [|pose proof (mZ_pos (hK ka)); lia].
  pose proof (Z.divide_trans _ _ _ mj_mZ Ec) as D1. destruct D1 as [t1 E1].
  destruct mj_P as [t2 E2].
  pose proof (P_l ka Hk) as EP. fold P in EP. pose proof (lK_Z ka ltac:(lia)) as Eu. pose proof Yc_Z as EY.
  pose proof (pow4S P) as Ep1. pose proof (pow4S (S P)) as Ep2.
  apply (mod3 (Z.of_nat (S (ka + 4))) _ _ (96 * t2 - t1)); [lia| |exact Yc_range].
  fold mj. replace (mj * (96 * t2 - t1)) with (96 * (t2 * mj) - t1 * mj) by ring. rewrite <- E2, <- E1.
  lia.
Qed.
Lemma res_mj : (crK ka + 255 * clK ka) mod mj = 0.
Proof.
  pose proof (res_K ka Hk) as H. apply Z.mod_divide in H; [|pose proof (mZ_pos (hK ka)); lia].
  apply Z.mod_divide; [pose proof Yc_range; lia|]. exact (Z.divide_trans _ _ _ mj_mZ H).
Qed.
Theorem YzF_c : YzF (crK ka) Kv UKv Avv OGv PEv PE8v (clK ka) mod mj = YcK ka.
Proof.
  rewrite <- Ez_K. apply YzF_fix; [pose proof Yc_range; lia|exact res_mj|].
  destruct mj_P as [t2 E2]. rewrite E2, Z.mul_assoc. apply Z.mod_mul. pose proof Yc_range; lia.
Qed.
Theorem winC_K : winC (2 * S P + 2) (ka + 4) (ka + 4) 0 (Z.to_N (YzF (crK ka) Kv UKv Avv OGv PEv PE8v (clK ka) mod mj)) = true.
Proof.
  rewrite YzF_c. unfold YcK. rewrite N2Z.id.
  pose proof (winC_words (ka - 1) (2 * S P + 2) ltac:(lia)) as H.
  replace (ka - 1 + 5)%nat with (ka + 4)%nat in H by lia. apply H.
  - pose proof P_ka. lia.
  - pose proof (P_l ka Hk) as EP. fold P in EP. pose proof (lK_4 ka ltac:(lia)) as El.
    replace (N.of_nat ka) with (N.succ (N.of_nat (ka - 1))) in El by lia. rewrite N.pow_succ_r' in El. lia.
Qed.
End Kappa.
