From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e23_seq lin3e65_const lin3e65_lock lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e23_seq.
From L3 Require Import lin3e23_val3 lin3e22_val3.
From L3 Require Import lin3e56_memo lin3e63_step lin3e55_chk lin3e76_num lin3e76_stop lin3e36_res lin3e29_chain lin3e71_step lin3e23_val3 lin3e56_k4 lin3e54_e3end lin3e76_inst lin3e69_inst  lin3e95_even lin3e95_wake lin3e51_vseg lin3e51_wakef.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation F4 := (FbQ 978 c_e3 K_e3 4 gA_e3 gB_e3 0 Fb_e3 486).
Definition VO (m0 : nat) (l : Lv) (Fb0 : N) : Z :=
  16 * absIseg 0 (2 * lp l + 3) (Iw (lp l) (YsZ (lp l) (KfL (lp l)) (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)))
     (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb0 (kOf l))) (GK (m0 + 2) (kOf l - 1))) + 16.
Definition VE (m0 : nat) (l : Lv) (Fb : N) : Z :=
  16 * absIseg 0 (2 * lp l + 3) (Iw (lp l) (YF (S (S (lp l))) (lp l) (G1F (lp l) (ost2 (oE l Fb))) (Fb2F (lp l) (ost3 (oE l Fb))))
     (GK (m0 + 2) (kOf l))) + 16.
Definition VEn (m0 p k : nat) : Z :=
  16 * absIseg 0 (2 * p + 3) (4 * ((61440 * (4 ^ Z.of_nat (p - 1) * 4 ^ Z.of_nat (p - 1)) - 171048960 * (4 ^ Z.of_nat (p - 1) * 16 ^ Z.of_nat (k - 1)) -
     1382400 * (4 ^ Z.of_nat (p - 1) * aL m0) - 448800 * 4 ^ Z.of_nat (p - 1) - 1069056 * 16 ^ Z.of_nat (k - 1) - 6720 * aL m0 - 2184) / 15) +
     6 * Z.of_N (GK (m0 + 2) k) + 36 * Z.of_nat p + 118 - 2 * 4 ^ Z.of_nat (2 * p + 4)) + 16.
Theorem VE_num m0 l Fb : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> FbReal m0 l Fb -> VE m0 l Fb = VEn m0 (lp l) (kOf l).
Proof.
  intros Hm He HR HF. unfold VE, VEn, Iw. pose proof (Yeven_val m0 l Hm He HR Fb HF) as Y15.
  set (Y := YF _ _ _ _) in *. rewrite <- Y15, (Z.mul_comm 15 Y), Z.div_mul by lia. reflexivity.
Qed.
Lemma HF4 : FbReal 2 lv4 F4.
Proof.
  assert (Hk : (0 < kOf lv4)%nat) by (rewrite kOf4; lia).
  pose proof (FbK_real 2 lv4 (le_n 2) eq_refl real4r 0 Hk Fb_e3) as HF.
  destruct f4 as (E1 & E2 & E3 & E4 & _). rewrite Nat.sub_0_r, kOf4, E1, E2, E3, E4, K4 in HF. change (2 + 2)%nat with 4%nat in HF. exact HF.
Qed.
Definition I4 : Z := VE 2 lv4 F4 - Z.of_N (z3_g2 - bneed 1959).
