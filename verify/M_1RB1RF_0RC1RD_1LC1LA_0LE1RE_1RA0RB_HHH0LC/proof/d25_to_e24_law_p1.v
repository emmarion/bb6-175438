(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e24_end.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e24_law.
Import lin3k_phi lin3b1_jump lin3d25_train lin3d27_death lin3d44_partial lin3e24_end.
Local Open Scope Z_scope.
Lemma Kd_S K : (1 <= K)%nat -> Kd (S K) = Kturn K + Kd K.
Proof. intro H. destruct K as [|K]; [lia|reflexivity]. Qed.
Definition frB (K j : nat) : list N := map (fun i => N.of_nat (6 * Lp (K + i) + 2)) (seq 1 j).
Lemma frB_S K j : frB K (S j) = frB K j ++ [N.of_nat (6 * Lp (K + S j) + 2)].
Proof. unfold frB. rewrite seq_S, map_app. reflexivity. Qed.
Lemma fresh_block Q : (6 + 3 * freshN Q + 2)%N = N.of_nat (6 * Lp Q + 2).
Proof. unfold freshN, fresh. pose proof (Lp_pos Q). lia. Qed.
Lemma fresh_le Q : (freshN Q <= 2 * LpN Q)%N.
Proof. unfold freshN, fresh. rewrite LpN_eq. lia. Qed.
End lin3e24_law.

Module lin3e24_coord.
Import lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc lin3d25_comp lin3d25_train lin3d27_death lin3e9_unit lin3e9_inv lin3e24_law lin3d18_frame
 lin3d14_kappa lin3c1_entry.
Local Open Scope Z_scope.
Lemma UO_top p : (1 <= p)%nat -> UO p t1 (2 * Lp p - 1) = Kturn p.
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as Hl. unfold UO.
  assert (HF : famOK (FO p t1)) by (right; reflexivity).
  pose proof (Ul_phi (FO p t1) (2 * Lp p - 1) HF ltac:(cbn [maxS]; lia)) as H1.
  unfold encF, phiF in H1. cbn [fst snd] in H1. rewrite H1.
  pose proof (usedF_eq (FO p t1) (2 * Lp p - 1) (2 * Lp p - 1) HF ltac:(cbn [maxS]; lia) (le_n _)) as E.
  replace (2 * Lp p - 1 - (2 * Lp p - 1))%nat with 0%nat in E by lia.
  rewrite !cellsF_dsum in E. cbn [phiF fst snd] in E. rewrite !len_phiO, dsum_phiO0 in E.
  assert (Hd : (dsum (phiO p (2 * Lp p - 1)) + 1 = 2 + SW (S p))%nat).
  { unfold phiO. replace (2 * Lp p - 1 =? 0)%nat with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp p - 1 <=? Lp p)%nat with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp p - 1 - Lp p - 1)%nat with (Lp p - (1 + 1))%nat by lia.
    change (SW (S p)) with (SW (1 + p)). rewrite (SW_arun 1 p) by lia. cbn [dsum]. rewrite dsum_app. cbn [dsum]. lia. }
  pose proof (Lp_Z p) as L. rewrite pow4_pow2 in L.
  replace (2 * Z.of_nat (S p)) with (Z.of_nat (2 * p + 3) - 1) in L by lia.
  unfold Kturn, muZ.
  replace (2 ^ Z.of_nat (2 * p + 3)) with (2 * 2 ^ (Z.of_nat (2 * p + 3) - 1))
    by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  unfold delta. lia.
Qed.
Lemma cQ_Kturn P : (1 <= P)%nat -> Z.of_nat (cQ (S P)) = Kturn P - Uout P.
Proof.
  intro HP. pose proof (Lp_ge5 P HP) as Hl.
  destruct (UO_step P t1 (2 * Lp P - 1) (or_intror eq_refl) ltac:(lia)) as (c & E & _ & HR).
  replace (2 * Lp P - 1 - 1)%nat with (2 * Lp P - 2)%nat in E, HR by lia.
  rewrite (UO_top P HP) in E. unfold Uout.
  unfold cQ. replace (S P - 1)%nat with P by lia.
  assert (EX : lin3s3_fdesc.phiOF P (2 * lin3e0_fastphi.LpF P - 1) = phiO P (2 * Lp P - 1)).
  { rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (2 * N.of_nat (Lp P) - 1)%N with (N.of_nat (2 * Lp P - 1)) by lia. apply lin3s3_fdesc.phiOF_eq. }
  rewrite EX, HR. lia.
Qed.
Lemma bOf_UO P s : (1 <= P)%nat -> (s <= 2 * LpN (S P))%N ->
  Z.of_N (bOf (S P) s) = UO (S P) t1 (N.to_nat s) + Kturn P - Uout P.
Proof.
  intros HP Hs. rewrite LpN_eq in Hs. unfold bOf. rewrite uE_zero, !N2Z.inj_add, !nat_N_Z, (cQ_Kturn P HP).
  pose proof (usedFN_eq (FO (S P) t1) (N.to_nat s) (N.to_nat s)) as EU. rewrite N2Nat.id in EU. rewrite EU, nat_N_Z.
  assert (HF : famOK (FO (S P) t1)) by (right; reflexivity).
  pose proof (Ul_phi (FO (S P) t1) (N.to_nat s) HF ltac:(cbn [maxS]; lia)) as H1.
  unfold encF, phiF in H1. cbn [fst snd] in H1. unfold UO. rewrite H1. change (Z.of_nat 0) with 0. lia.
Qed.
Lemma Kturn_mod4 K : (1 <= K)%nat -> exists k, Kturn K = 4 * k.
Proof.
  intro HK. pose proof (Lp_ge5 K HK). rewrite <- (UO_top K HK).
  destruct (Ul_phiO_mod4 K t1 (2 * Lp K - 1) (or_intror eq_refl) ltac:(lia)) as [k E]. exists (Z.of_nat k). exact E.
Qed.
Lemma Uout_mod4 K : exists k, Uout K = 4 * k.
Proof.
  pose proof (Lp_pos K). unfold Uout.
  destruct (Ul_phiO_mod4 K t1 (2 * Lp K - 2) (or_intror eq_refl) ltac:(lia)) as [k E]. exists (Z.of_nat k). exact E.
Qed.
Lemma Kd_mod4 K : exists k, Kd K = 4 * k.
Proof.
  induction K as [|K IH]; [exists 0; reflexivity|]. destruct K as [|K]; [exists 2; reflexivity|].
  destruct IH as [k1 E1]. destruct (Kturn_mod4 (S K) ltac:(lia)) as [k2 E2].
  exists (k2 + k1). rewrite (Kd_S (S K) ltac:(lia)). lia.
Qed.
End lin3e24_coord.

Module lin3d25_train_p1.
Import lin3t_round lin3d14_kappa lin3d25_comp lin3d25_train.
Local Open Scope nat_scope.
Lemma muZ_S P : (2 ^ muZ (S P) = 4 * 2 ^ muZ P)%Z.
Proof.
  unfold muZ. replace (Z.of_nat (2 * S P + 3)) with (Z.of_nat (2 * P + 3) + 2)%Z by lia.
  rewrite Z.pow_add_r by lia. lia.
Qed.
Theorem stepB_y P (y : Z) H : (stepm P (y - Kturn P) H + Kturn P = 4 * y + (Z.of_nat H - 2 ^ muZ (S P)) + cA (S P))%Z.
Proof.
  rewrite stepm_eq, muZ_S. unfold Kturn, cA.
  destruct (cA_eq_cB P t1 (or_intror eq_refl)) as [E _]. lia.
Qed.
End lin3d25_train_p1.

Module lin3m1_shed_p1.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_comp lin3d25_comp lin3d26_debris lin3d44_partial lin3m1_shed.
Local Open Scope nat_scope.
Theorem comp_even_x P (e : Z) G H h l0 r : 1 <= P -> (e <= - Tthr P)%Z -> Z.even e = true ->
  Z.of_nat G = (Uout P + e)%Z -> Z.of_nat H = Hblank P e 0 h ->
  cfgR l0 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->+
  cfgR (ls l0 [2; 3 + Z.to_nat (mE P e)]) 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^h *> r).
Proof.
  intros HP Hc Hev HG HH.
  destruct (comp_exact_even P (fresh P) e l0 2 h r HP ltac:(unfold fresh; lia) ltac:(unfold Uout, fresh in *; lia) Hc Hev)
    as (G' & H' & m & HG' & HH' & Hrun & Hm).
  assert (EG : G' = G) by (unfold Uout, fresh in *; lia). subst G'.
  assert (EH : H' = H) by lia. subst H'.
  assert (Em : m = Z.to_nat (mE P e)).
  { pose proof (kap_eq P HP) as K. unfold mE. unfold fresh in Hm. lia. }
  subst m. rewrite shed_base_ls in Hrun. exact Hrun.
Qed.
End lin3m1_shed_p1.

Module lin3e24_end_p1.
Import lin3d25_comp lin3m1_shed lin3e24_end.
Theorem comp_even P (e : Z) G H h : 1 <= P -> (e <= - lin3d16_comp.Tthr P)%Z -> Z.even e = true ->
  Z.of_N G = (Uout P + e)%Z -> Z.of_N H = Hblank P e 0 (N.to_nat h) ->
  Comp P G H (N.of_nat (3 + Z.to_nat (mE P e))) h.
Proof.
  intros HP Hc Hev HG HH. split; [lia|]. intros l0 r. rewrite Nat2N.id.
  exact (lin3m1_shed_p1.comp_even_x P e (N.to_nat G) (N.to_nat H) (N.to_nat h) l0 r HP Hc Hev ltac:(lia) ltac:(lia)).
Qed.
End lin3e24_end_p1.

Module lin3e24_law_p1.
Import lin3d25_comp lin3d25_train lin3d27_death lin3m1_shed lin3e24_law.
Local Open Scope Z_scope.
Lemma cA_S P : cA (S P) = cA P + 3 * lin3d14_kappa.delta P.
Proof.
  pose proof (lin3d25_train_p1.stepB_y P 0 0) as E. rewrite stepm_eq, lin3d25_train_p1.muZ_S in E. unfold Kturn in E. lia.
Qed.
Definition Cdef (K : nat) : Z := 3 * Kd K + cA K - 2 ^ muZ K.
Lemma Cdef_S K : (1 <= K)%nat -> Cdef (S K) = Cdef K.
Proof. intro H. unfold Cdef. rewrite (Kd_S K H), cA_S, lin3d25_train_p1.muZ_S. unfold Kturn. lia. Qed.
Lemma Cdef_1 : Cdef 1 = 12.
Proof. unfold Cdef. rewrite (lin3d39_inst.cAN_eq 1 ltac:(lia)). vm_compute. reflexivity. Qed.
Theorem Cdef_const K : (1 <= K)%nat -> Cdef K = 12.
Proof.
  intro H. destruct K as [|K]; [lia|]. clear H. induction K as [|K IH]; [exact Cdef_1|].
  rewrite Cdef_S by lia. exact IH.
Qed.
Lemma mE_deficit K e : (1 <= K)%nat -> mE K e = 3 * (Kd K - e) - 13.
Proof. intro H. pose proof (Cdef_const K H) as C. unfold Cdef in C. unfold mE. lia. Qed.
End lin3e24_law_p1.
