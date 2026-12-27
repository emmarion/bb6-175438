From L3 Require Import b2_to_r6_sym c1_to_c4_cchild c3_to_d28_climb d20_to_d39_inst d40_to_r20_jumpc e16_to_e16_chk e19_to_e21_chk e22_to_e122_dig
 e26_to_e485_digits e55_to_e63_step e56_to_e57_ev e68_to_e71_cert e72_to_e76_stop e79_to_e455_front z04_to_z09_start.
From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e81_rec lin3e36_res lin3z04_num4.
Import lin3e23_val3 lin3s3_ret lin3e21_res lin3e79_eng lin3e81_le lin3e81_gen lin3e81_rec lin3e81_inst lin3e63_step lin3e81_i4 lin3e21_pass
 lin3e35_hcr lin3e36_res lin3z04_start4 lin3z04_lean lin3z04_num4.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Lemma chunksG_eq P C s d L cnt : forall g, chunksG P C s d g cnt L = chunksL P C s d g cnt L.
Proof.
  induction cnt as [|c IH]; intro g; [reflexivity|]. cbn [chunksG chunksL]. rewrite IH. reflexivity.
Qed.
Lemma dstkG_eq Ms : dstkG Ms = dstkNN Ms.
Proof. induction Ms as [|m Ms IH]; [reflexivity|]. cbn [dstkG dstkNN]. rewrite IH. reflexivity. Qed.
Lemma x4G_eq P cnt cn s d g gd L X Z :
  x4G P cnt cn s d g gd L X Z = deathXZ (stackN (dstkNN (MdeathN P 2)) ++ chunksL P cn s d g cnt L) gd X Z.
Proof. unfold x4G, deathXZ, deathR. rewrite dstkG_eq, chunksG_eq, lin3c1_cfast.MdeathN2_eq. reflexivity. Qed.
Lemma x4G_ext P P' cnt cnt' cn cn' s s' d d' g g' gd gd' L L' X Z :
  P = P' -> cnt = cnt' -> cn = cn' -> s = s' -> d = d' -> g = g' -> gd = gd' -> L = L' ->
  x4G P cnt cn s d g gd L X Z = x4G P' cnt' cn' s' d' g' gd' L' X Z.
Proof. intros. subst. reflexivity. Qed.
Lemma n_P : P0K 4 = d_P.                    Proof. vm_cast_no_check (eq_refl d_P). Qed.
Lemma n_cnt : S (kOf lv4c) = d_cnt.         Proof. vm_cast_no_check (eq_refl d_cnt). Qed.
Lemma n_cn : Cn (P0K 4) = d_cn.             Proof. vm_cast_no_check (eq_refl d_cn). Qed.
Lemma n_s : s0N (P0K 4) = d_s.              Proof. vm_cast_no_check (eq_refl d_s). Qed.
Lemma n_d : dK 4 = d_d.                     Proof. vm_cast_no_check (eq_refl d_d). Qed.
Lemma n_g : GK 4 0 = d_g.                   Proof. vm_cast_no_check (eq_refl d_g). Qed.
Lemma n_gd : gDeathG 2 lv4c lin3e23_val3.Fb00_e3 = d_gd.  Proof. vm_cast_no_check (eq_refl d_gd). Qed.
Lemma n_L : LErunsL lv4c (FbsG 2 lv4c) (debG lv4c) = d_L.
Proof. (* each number once, and the faster Kd *)
  assert (H : forall l Fb Dk, LErunsL l Fb Dk =
    let p := lin3e56_memo.lp l in let M := S (S p) in let e := lin3e70_chk.eE p (lin3e56_memo.lc l) (kOf l) (lin3e56_memo.lgA l) (lin3e56_memo.lgB l) in let sN := lin3m3_reent.cstepN (S p) e (6 * lin3e0_fastphi.LpF p) in
    let U := lin3d25_window.UoN M in let cA := lin3d39_inst.cAN M in let w2 := lin3s2_train.pw2 M in
    let g1 := lin3e55_chk.G1F p (lin3s2_train.stepZ U cA w2 sN (6 * lin3e0_fastphi.LpF (p - 1))) in
    let e2 := (Z.of_N (lin3e55_chk.GBF p (lin3e56_memo.lc l) (kOf l) (lin3e56_memo.lgA l) (lin3e56_memo.lgB l) e) - lin3d25_window.UoN p - lin3m2_rcfg.KturnF (p - 1))%Z in
    firstRunsL M p (lin3e55_chk.G1F p (lin3s2_train.stepZ U cA w2 sN (Z.to_N (lin3e55_chk.hMzF p e2))))
      (Z.to_N (lin3s2_train.stepZ (lin3d25_window.UoN (p - 1)) (lin3d39_inst.cAN (p - 1)) (lin3s2_train.pw2 (p - 1)) e2 (Z.to_N (lin3e55_off.aF M (p - 1) g1 - 2)) - lin3s6_kd.KdC (p - 1)))
    ++ stackN [2; 3 + Z.to_N (lin3e55_chk.mRzF p e)] ++ stackN Dk ++ stackN (lin3e56_memo.lTkA l) ++ KAR).
  { intros. cbv zeta. rewrite lin3s6_kd.KdC_eq. reflexivity. }
  rewrite H. vm_cast_no_check (eq_refl d_L).
Time Qed.
Theorem x4_num : x4 far4X far4Z = x4d.
Proof.
  refine (eq_trans (eq_sym (x4F_eq far4X far4Z)) (eq_trans (eq_sym (x4G_eq (P0K 4) (S (kOf lv4c)) (Cn (P0K 4)) (s0N (P0K 4)) (dK 4) (GK 4 0)
    (gDeathG 2 lv4c lin3e23_val3.Fb00_e3) (LErunsL lv4c (FbsG 2 lv4c) (debG lv4c)) far4X far4Z)) _)).
  exact (x4G_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ far4X far4Z n_P n_cnt n_cn n_s n_d n_g n_gd n_L).
Time Qed.
