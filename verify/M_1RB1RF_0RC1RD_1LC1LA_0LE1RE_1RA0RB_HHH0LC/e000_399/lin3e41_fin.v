From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e9_inv lin3e20_zone lin3e27_geo lin3e35_kap lin3e15_inst lin3e40_lvg lin3e38_k2 lin3e39_inst.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e38_lvl lin3e38_fin lin3e39_ncfz lin3e40_l3 lin3e40_w4 lin3e41_tow lin3e41_inv.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma lamT_S i : lamT (S i) = lamNext (lamT i). Proof. reflexivity. Qed.
Lemma kapT_S ka i : kapT ka (S i) = kapLv (lamT i) (kapT ka i) (PL ka (S i)). Proof. reflexivity. Qed.
Lemma PL_S ka i : PL ka (S i) = Pnx (PL ka i). Proof. reflexivity. Qed.
Theorem hresT ka j i : (3 <= ka)%nat -> (2 * S j <= PbK ka)%nat ->
  (kapNL (lamT i) (kapT ka i) (PL ka (S i)) + (lamNext (lamT i) - 1) * (cT ka (S i) mod mZ j)) mod mZ j = 0.
Proof.
  intros Hk Hj. pose proof (res_tower ka j (S i) Hk Hj) as H. rewrite kapT_S, lamT_S, kapLv_unf in H.
  apply res_modc; [apply mZ_pos|exact H].
Qed.
Lemma lam3_T : lam3 = lamT 1. Proof. reflexivity. Qed.
Lemma kap3K_T ka : kap3K ka = kapT ka 1. Proof. reflexivity. Qed.
Lemma lvg3_T ka : (3 <= ka)%nat ->
  LvG (ucz3 lin3k_phi.pA) (PL ka 2) (ka + 7) (c3h ka) (lamT 1) (kapT ka 1) (lo3K ka) (M3K ka) false (ka + 7) (D03K ka).
Proof. intro Hk. pose proof (lvg3_K ka Hk) as H. rewrite lam3_T, kap3K_T in H. exact H. Qed.
Lemma Hj9 ka : (3 <= ka)%nat -> (2 * S (ka + 9) <= PbK ka)%nat.
Proof. intro Hk. unfold PbK, P0K, lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
Lemma c4h_eq ka : c4h ka = cT ka 2 mod mZ (ka + 9). Proof. reflexivity. Qed.
Definition d3K (ka kc jc kk : nat) : ldat :=
  mkLd (ucz3 lin3k_phi.pA) (PL ka 2) (ka + 7) (c3h ka) (lamT 1) (kapT ka 1) (lo3K ka) (M3K ka) false (ka + 7) (D03K ka) kc jc kk.
Definition d4K (ka kc jc kk : nat) : ldat :=
  mkLd ucb3 (PL ka 3) (ka + 9) (c4h ka) (lamT 2) (kapT ka 2) (lo4K ka) (M4K ka) false (ka + 9) (D04K ka) kc jc kk.
Notation d2K ka kc jc kk := (d2T ka (ka + 5) (c2K ka) (kap2K ka) (lo2K ka) (M2K ka) false (ka + 5) (D02K ka) kc jc kk).
Lemma hres3_T ka : (3 <= ka)%nat -> (kapT ka 1 + (lamT 1 - 1) * c3h ka) mod mZ (ka + 7) = 0.
Proof. intro Hk. pose proof (hres3_h ka Hk) as H. rewrite lam3_T, kap3K_T in H. exact H. Qed.
Lemma hres4_T ka : (3 <= ka)%nat -> (kapT ka 2 + (lamT 2 - 1) * c4h ka) mod mZ (ka + 9) = 0.
Proof. intro Hk. rewrite c4h_eq. apply res_modc; [apply mZ_pos|]. exact (res_tower ka (ka + 9) 2 Hk (Hj9 ka Hk)). Qed.
Lemma ch23_K ka kc2 jc2 kk2 kc3 jc3 kk3 : (3 <= ka)%nat -> ChD (d2K ka kc2 jc2 kk2) (d3K ka kc3 jc3 kk3).
Proof.
  intro Hk. unfold ChD, d2T, d3K. cbn [dP dlam dkap dc dh].
  split; [reflexivity|]. split; [exact (lamT_S 0)|]. split; [|exact (hres3_T ka Hk)].
  rewrite <- kapLv_unf. exact (kapT_S ka 0).
Qed.
Lemma ch34_K ka kc3 jc3 kk3 kc4 jc4 kk4 : (3 <= ka)%nat -> ChD (d3K ka kc3 jc3 kk3) (d4K ka kc4 jc4 kk4).
Proof.
  intro Hk. unfold ChD, d3K, d4K. cbn [dP dlam dkap dc dh].
  split; [reflexivity|]. split; [exact (lamT_S 1)|]. split; [|exact (hres4_T ka Hk)].
  rewrite <- kapLv_unf. exact (kapT_S ka 1).
Qed.
Theorem tow34_K ka kc3 jc3 kk3 kc4 jc4 kk4 : (3 <= ka)%nat -> TowD [d3K ka kc3 jc3 kk3; d4K ka kc4 jc4 kk4].
Proof.
  intro Hk. cbn [TowD]. split; [exact (lvg3_T ka Hk)|]. split; [exact (ch34_K ka kc3 jc3 kk3 kc4 jc4 kk4 Hk)|].
  split; [exact (lvg4_K ka Hk)|]. split; exact I.
Qed.
Theorem tow3_K ka kc3 jc3 kk3 : (3 <= ka)%nat -> TowD [d3K ka kc3 jc3 kk3].
Proof. intro Hk. cbn [TowD]. split; [exact (lvg3_T ka Hk)|]. split; exact I. Qed.
