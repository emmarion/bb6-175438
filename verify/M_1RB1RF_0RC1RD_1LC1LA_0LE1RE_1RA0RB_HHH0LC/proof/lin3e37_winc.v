From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e12_to_e12_place e15_to_e17_bval e19_to_e29_pass e22_aend_to_aend e26_to_e34_link
 e28_to_e28_merge e28_to_xs8_can e35_to_e702_origin e9_to_e16_pi r_to_t_count.
From BusyCoq Require Import Individual62.
From Coq Require Import List Arith Lia NArith ZArith Znumtheory Zpow_facts Bool.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk lin3e9_inv lin3e19_can lin3e35_kap.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e17_law lin3e17_bval lin3e19_head lin3e19_can
 lin3e22_climb lin3e27_merge lin3e28_crit lin3e28_cert lin3e35_kap lin3e35_cst lin3e35_hcr lin3e35_wok lin3e35_size.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma word_Tv u x t m a b c : a = p4 (length t) * (3 * Tv u + 4 * tdg x) -> 3 * Tv t + c = b + tdg x * p4 (S (length t)) ->
  3 * Tv (u ++ repeat x m ++ t) + c = a * p4 m + b.
Proof.
  intros -> H. rewrite Tv_app, length_app, repeat_length. pose proof (Tv_rep x m t) as T.
  replace (N.of_nat (S (m + length t))) with (N.succ (N.of_nat m + N.of_nat (length t))) in T by lia.
  rewrite Nat2N.inj_add. rewrite N.pow_succ_r', !N.pow_add_r in *. nia.
Qed.
(* The window for the first merge has residue 189. As at later
   contacts, knowing the two ordinary words suffices to accept it. *)
Definition wyl (k:nat) := pD :: pC :: repeat pB k ++ [lin3k_phi.pA;pD;pD].
Definition wea (k:nat) := lin3k_phi.pA :: pD :: repeat pB k ++ [pB;pD;pC].
Definition YcN k := Tv (wyl k)-3.
Lemma ok_repB t k : okW t -> okW (repeat pB k ++ t).
Proof. intro O. induction k; [exact O|split;auto]. Qed.
Section Words.
Variable k : nat.
Let v := p4 k.
Lemma wyl_Tv : 3*Tv (wyl k)=1280*v+64.
Proof.
 pose proof (word_Tv [pD;pC] pB [lin3k_phi.pA;pD;pD] k 1280 64 0 eq_refl eq_refl) as T.
 unfold wyl. cbn [app] in T. fold v in T. lia.
Qed.
Lemma Yc_3 : 3*YcN k=1280*v+55.
Proof. unfold YcN. pose proof wyl_Tv. lia. Qed.
Theorem winC_words n : (2<=k)%nat -> (3*k+17<=n)%nat -> 8*N.of_nat n+7<=1024*v ->
 winC n (k+5) (k+5) 0 (YcN k)=true.
Proof.
 intros K H B.
 pose proof Yc_3 as Y. pose proof wyl_Tv as L.
 pose proof (word_Tv [lin3k_phi.pA;pD] pB [pB;pD;pC] k 9728 0 116 eq_refl eq_refl) as A.
 cbn [app] in A. fold v in A. fold (wea k) in A.
 assert (M:p4 (S (k+5))=4096*v) by (rewrite pow4_S,p4_add;change (p4 5) with 1024;unfold v;lia).
 assert (V:v=16*p4 (k-2)).
 { unfold v. replace k with (2+(k-2))%nat at 1 by lia. rewrite p4_add. reflexivity. }
 pose proof (p4_pos (k-2)).
 apply lin3e510_cert.by_prices; try lia.
 - rewrite p4_add. change (p4 5) with 1024. unfold v in B. lia.
 - replace (YcN k+3) with (Tv (wyl k)) by lia.
   replace (k+5)%nat with (length (wyl k)) by (unfold wyl;cbn [length];rewrite length_app,repeat_length;cbn;lia).
   rewrite lowW_Tv by (repeat constructor; apply NF_app; split; [apply NF_rep|]; repeat constructor).
   split;[split;[apply ok_repB;repeat split;discriminate|exact I]|exact I].
 - replace (p4 (S (k+5))-(2*YcN k+2)) with (Tv (wea k)) by lia.
   replace (k+5)%nat with (length (wea k)) by (unfold wea;cbn [length];rewrite length_app,repeat_length;cbn;lia).
   rewrite lowW_Tv by (repeat constructor; apply NF_app; split; [apply NF_rep|]; repeat constructor).
   pose proof (ok_repB [pB;pD;pC] k ltac:(repeat split)) as W.
   split; [split;[exact W|exact I]|].
   pose proof (proj1 (okW_blk _ W)). cbn [length valW offp]. rewrite LpN_S. lia.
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
Proof. unfold mj, mZ. apply pow_divide. pose proof (h_bd ka) as H. lia. Qed.
Lemma P_ka : (4 * ka + 30 <= P)%nat.
Proof. pose proof (P_l ka Hk) as EP. fold P in EP. pose proof (LpN_lin (ka - 1)) as Hl. fold (lK ka) in Hl. lia. Qed.
Theorem Br_K : 3 * (PEv + PE8v - OGv + Kv + UKv + 8) = 96 * 4 ^ Z.of_nat P - 45 * Z.of_nat P - 78.
Proof.
  pose proof P_ka as HPk. pose proof (Ez_exact (S P) Kv ltac:(lia)) as E0. replace (S P - 1)%nat with P in E0 by lia.
  unfold P in E0. rewrite (Cw_K ka Hk) in E0. fold P in E0.
  pose proof (KR_K ka Hk) as EK. pose proof (UK_K ka Hk) as EU. fold P in EK, EU.
  pose proof (qK_closed P) as EQ. pose proof (LpN_Z P) as EL. pose proof (LpN_Z (S P)) as EL'.
  pose proof (pow4S P) as Ep1. pose proof (pow4S (S P)) as Ep2. lia.
Qed.
Theorem winC_K : winC (2 * S P + 2) (ka + 4) (ka + 4) 0 (Z.to_N (YcK ka)) = true.
Proof.
  unfold YcK. rewrite N2Z.id.
  pose proof (winC_words (ka - 1) (2 * S P + 2) ltac:(lia)) as H.
  replace (ka - 1 + 5)%nat with (ka + 4)%nat in H by lia. apply H.
  - pose proof P_ka. lia.
  - pose proof (P_l ka Hk) as EP. fold P in EP. pose proof (lK_4 ka ltac:(lia)) as El.
    replace (N.of_nat ka) with (N.succ (N.of_nat (ka - 1))) in El by lia. rewrite N.pow_succ_r' in El. lia.
Qed.
End Kappa.
