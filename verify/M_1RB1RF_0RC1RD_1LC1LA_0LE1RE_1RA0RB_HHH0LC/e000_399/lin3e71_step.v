From L3 Require perf04_num.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3d16_seeds lin3e23_seq lin3e31_cert lin3e56_memo lin3e56_k3 lin3e56_k4 lin3e63_inst lin3e65_const lin3e67_step lin3e67_lock lin3e67_inst lin3e69_step lin3e69_inst lin3e68_cert lin3e71_cert lin3e71_f2.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma Pn_lv m0 p : S p = pk (S m0) -> (2 * p + 4)%nat = PnW m0.
Proof. cbn [pk]. unfold PnW. lia. Qed.
Lemma Yg_lv m0 : Z.to_N (80 * aL m0 + 28) = YgW m0.
Proof. unfold YgW, aL. rewrite LpN_eq. lia. Qed.
Theorem certW_lv m0 p Yz : S p = pk (S m0) -> Yz = 80 * aL m0 + 28 ->
  certWB (2 * p + 4) (Z.to_N Yz) (qW m0) (qW m0) (sW m0) (a1W m0) (qW m0) 1 (jW m0) (jW m0) = true.
Proof. intros E ->. rewrite (Pn_lv m0 p E), Yg_lv. apply certW_all. Qed.
Theorem certW_real m0 l : LockedL m0 l ->
  certWB (2 * lp l + 4) (Z.to_N (80 * aL m0 + 28)) (qW m0) (qW m0) (sW m0) (a1W m0) (qW m0) 1 (jW m0) (jW m0) = true.
Proof. intros (E & _). exact (certW_lv m0 (lp l) _ E eq_refl). Qed.
Theorem certF2_real m0 l : LockedL m0 l ->
  certF2B (2 * lp l + 4) (Z.to_N (80 * aL m0 + 28)) (krw (Z.to_N (80 * aL m0 + 28)) (qW m0) (qW m0) (sW m0)) (jW m0) (jW m0) 0
    (r1W (2 * lp l + 4) (a1W m0)) (k2w (a1W m0) 1) = true.
Proof. intro HL. exact (certW_F2B _ _ _ _ _ _ _ _ _ _ (certW_real m0 l HL)). Qed.
Theorem stepO_all m0 l : (1 <= m0)%nat -> Nat.odd m0 = true ->
  lvSt l -> NumL l -> LockedL m0 l -> lNA l <= WB (lp l) ->
  lvSt (nextO (S m0) l) /\ NumL (nextO (S m0) l) /\ LockedL (S m0) (nextO (S m0) l).
Proof.
  intros Hm Ho HS HN HL HNA.
  exact (stepO_real m0 l _ _ _ _ _ _ Hm Ho HS HN HL HNA (certF2_real m0 l HL)).
Qed.
Theorem base3 : lvSt lv3 /\ NumL lv3 /\ LockedL 1 lv3 /\ lNA lv3 <= WB (lp lv3).
Proof.
  split; [exact (proj1 st3_2)|]. split; [exact (side_num lv3 (proj2 st3_2))|]. split; [exact locked3 | exact na3].
Qed.
Theorem st4A : lvSt (nextO 2 lv3) /\ NumL (nextO 2 lv3) /\ LockedL 2 (nextO 2 lv3).
Proof.
  destruct base3 as (HS & HN & HL & HNA). exact (stepO_all 1 lv3 ltac:(lia) eq_refl HS HN HL HNA).
Qed.
Theorem lvSt4A : lvSt lv4.
Proof. exact (stEqb_st _ _ eq34o (proj1 st4A)). Qed.
Definition RealL (m0 : nat) (l : Lv) : Prop := lvSt l /\ NumL l /\ LockedL m0 l /\ lNA l <= WB (lp l).
Theorem stepO_inv m0 l : (1 <= m0)%nat -> Nat.odd m0 = true -> RealL m0 l -> RealL (S m0) (nextO (S m0) l).
Proof.
  intros Hm Ho (HS & HN & HL & HNA). destruct (stepO_all m0 l Hm Ho HS HN HL HNA) as (S' & N' & L').
  split; [exact S'|]. split; [exact N'|]. split; [exact L' | apply next_NA].
Qed.
Theorem real3 : RealL 1 lv3.
Proof. exact base3. Qed.
Lemma na4 : lNA lv4 <= WB (lp lv4).
Proof. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Theorem real4r : RealL 2 lv4.
Proof. split; [exact lvSt4A|]. split; [exact perf04_num.num4|]. split; [exact locked4 | exact na4]. Qed.
