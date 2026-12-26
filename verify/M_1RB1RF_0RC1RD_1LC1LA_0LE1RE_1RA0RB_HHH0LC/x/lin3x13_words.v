From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e19_can lin3e20_zone lin3e22_climb lin3e28_crit lin3e28_merge lin3e35_kap lin3e35_wok lin3e35_mwin lin3e37_winc lin3e38_sz.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e38_win.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wxM (k : nat) : list ps := pD :: w4L2 k.
Definition w4M (k : nat) : list ps := pD :: lin3k_phi.pA :: rep pC [pB; pD; pD; pC; pD; pD] k.
Lemma wxM_len k : length (wxM k) = (k + 8)%nat.
Proof. unfold wxM. cbn [length]. rewrite w4_len. lia. Qed.
Lemma w4M_len k : length (w4M k) = (k + 8)%nat.
Proof. unfold w4M. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wxM_NF k : NF (wxM k). Proof. unfold wxM. constructor; [reflexivity|apply w4_NF]. Qed.
Lemma w4M_NF k : NF (w4M k). Proof. unfold w4M. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma wxM_Tv k : 3 * Tv (wxM k) = 40960 * p4 k + 2096.
Proof. unfold wxM. cbn [Tv tdg]. rewrite N.mul_0_l, N.add_0_l. exact (w4_Tv k). Qed.
Lemma w4M_Tv k : 3 * Tv (w4M k) = 163840 * p4 k + 8384.
Proof.
  unfold w4M. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [pB; pD; pD; pC; pD; pD] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 6) in *. set (v := p4 k) in T |- *.
  change (p4 7) with 16384 in T. change (p4 6) with 4096 in *. change (p4 5) with 1024 in T. change (p4 4) with 256 in T. change (p4 3) with 64 in T.
  change (p4 2) with 16 in T. change (p4 1) with 4 in T. lia.
Qed.
Lemma wxM_ok k : okb (wxM k) = true.
Proof.
  destruct (okS_repC [pB; pD; pD; pC; pD] 1365 671 eq_refl k) as (s & E & Hs). unfold wxM, w4L2.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia))))).
Qed.
Lemma w4M_ok k : okb (w4M k) = true.
Proof.
  destruct (okS [pB; pD; pD; pC; pD; pD]) as [[l s0]|] eqn:E0; [|vm_compute in E0; discriminate].
  assert (H2 : 2 <= s0) by (vm_compute in E0; injection E0 as <- <-; vm_compute; discriminate).
  destruct (okS_repC _ l s0 E0 k) as (s & E & Hs). unfold w4M.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia)))).
Qed.
Section Low.
Variables (ka p : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis P1 : (3 * ka + 18 <= p)%nat.
Hypothesis P2 : 8 * N.of_nat p + 11 <= p4 (ka + 5).
Let k := (ka - 1)%nat.
Lemma v16 : 16 <= p4 k.
Proof. replace k with (2 + (k - 2))%nat by (unfold k; lia). rewrite p4_add. pose proof (p4_pos (k - 2)). change (p4 2) with 16. lia. Qed.
Lemma up_pow m : p4 (ka + m) = 4 * p4 m * p4 k.
Proof. replace (ka + m)%nat with (S m + k)%nat by (unfold k; lia). rewrite p4_add. rewrite <- (pow4_S m). reflexivity. Qed.
Theorem mwin_low dm : 3 * dm + (10240 * p4 ka + 2096) = 3 * p4 (ka + 8) -> mwin false p (ka + 5) (ka + 6) dm = true.
Proof.
  intro E. pose proof v16 as V. pose proof (up_pow 0) as U0. rewrite Nat.add_0_r in U0. change (p4 0) with 1 in U0.
  pose proof (up_pow 5) as U5. pose proof (up_pow 6) as U6. pose proof (up_pow 8) as U8.
  change (p4 5) with 1024 in U5. change (p4 6) with 4096 in U6. change (p4 8) with 65536 in U8.
  pose proof (wxM_Tv k) as ETx. pose proof (w4M_Tv k) as ET4.
  assert (Sx : Tv (wxM k) + dm = p4 (ka + 8)) by lia.
  assert (Ej : S (S (ka + 6)) = (ka + 8)%nat) by lia.
  assert (Gd4 : dm mod 4 = 0).
  { pose proof (Tv_mod4 (wxM k)) as Hm4. pose proof (N.div_mod (Tv (wxM k)) 4 ltac:(lia)) as DM. rewrite Hm4 in DM.
    replace dm with ((65536 * p4 k - Tv (wxM k) / 4) * 4) by lia. apply N.Div0.mod_mul. }
  apply (mwinF_word p (ka + 5) (ka + 6) dm (wxM k) (w4M k)); try lia.
  - rewrite Ej. replace (p4 (ka + 8) - dm) with (Tv (wxM k)) by lia. apply N.mod_small. lia.
  - apply wxM_NF.
  - rewrite wxM_len. unfold k. lia.
  - apply wxM_ok.
  - rewrite Ej. lia.
  - apply w4M_NF.
  - rewrite w4M_len. unfold k. lia.
  - apply w4M_ok.
Qed.
Theorem crB_low T : 3 * (T mod p4 (ka + 7)) = 2560 * p4 ka + 524 -> crB p (ka + 6) T = true.
Proof.
  intro E. pose proof v16 as V. pose proof (up_pow 0) as U0. rewrite Nat.add_0_r in U0. change (p4 0) with 1 in U0.
  pose proof (up_pow 5) as U5. pose proof (up_pow 7) as U7. change (p4 5) with 1024 in U5. change (p4 7) with 16384 in U7.
  pose proof (wx_Tv k) as ETx.
  assert (Ew : T mod p4 (ka + 7) = Tv (wxL2 k)) by lia.
  assert (EL : lowW T (ka + 6) = wxL2 k).
  { rewrite lin3r20_jumpc.lowW_mod. replace (S (ka + 6)) with (ka + 7)%nat by lia. rewrite Ew.
    replace (ka + 6)%nat with (length (wxL2 k)) by (rewrite wx_len; unfold k; lia). apply lowW_Tv, wx_NF. }
  unfold crB. rewrite EL, wx_ok. apply N.leb_le. replace (S (ka + 6)) with (ka + 7)%nat by lia. lia.
Qed.
End Low.
Lemma kap3_pred ka : (3 <= ka)%nat -> kapG 3 (Pnx (PK ka) - 1) = N.of_nat (Pnx (PK ka) - 1) + 1.
Proof.
  intro Hk. pose proof (P2_l ka Hk) as E. pose proof (LpN_lin ka) as Hl. pose proof (LpN_ge85 ka Hk) as H85.
  set (P := Pnx (PK ka)) in *. rewrite (kapP_famJ ka 3 (P - 1) 11) by lia. rewrite tail11 by lia. lia.
Qed.
Lemma kap2_pred ka : (3 <= ka)%nat -> kapG 2 (Pnx (PK ka) - 1) = N.of_nat (Pnx (PK ka) - 1).
Proof.
  intro Hk. pose proof (P2_l ka Hk) as E. pose proof (LpN_lin ka) as Hl. pose proof (LpN_ge85 ka Hk) as H85.
  set (P := Pnx (PK ka)) in *. rewrite (kapP_famJ ka 2 (P - 1) 12) by lia. rewrite tail12 by lia. lia.
Qed.
