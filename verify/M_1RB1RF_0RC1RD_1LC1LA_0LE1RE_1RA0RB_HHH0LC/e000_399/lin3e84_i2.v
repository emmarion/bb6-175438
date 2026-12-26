From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e25_memo3 lin3s3_vdesc.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3d24_leftend lin3d38_level0 lin3c3_marker lin3e22_val3 lin3e23_body lin3e23_end lin3e23_val3 lin3e25_body lin3e25_val3 lin3e50_sweep lin3e52_odd lin3e52_e2 lin3e53_link lin3e57_fun lin3e57_d2 lin3e57_e2 lin3e56_memo lin3e65_lock lin3e72_ind lin3e74_rec lin3e74_run lin3e84_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Module M := lin3e25_memo3.
Lemma K2_eq : pinchK 0 = e2_K.
Proof. rewrite (pinchK_odd 0 eq_refl), seq0_eq. apply lN_eqb_true. vm_cast_no_check (eq_refl true). Qed.
Lemma cF2_eq : cFS 0 = Z.of_N h2_cF.
Proof. rewrite (cFS_odd 0 eq_refl), seq0_eq. apply Z.eqb_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma TkA2_eq : lTkA (seqL 1) = M.TkA.
Proof. destruct seq1_fields as (_ & _ & _ & _ & _ & E & _). rewrite E. reflexivity. Qed.
Lemma lp2_eq : lp (seqL 1) = 978%nat.
Proof. destruct seq1_fields as (E & _). rewrite E. reflexivity. Qed.
Lemma G2_eq : Z.to_N (G0Z (lp (seqL 1)) (KfL (lp (seqL 1))) (2 + 2)) = G0e.
Proof. rewrite (G0_seq 1), lp2_eq. apply N.eqb_eq. vm_cast_no_check (eq_refl true). Qed.
Theorem pinch84_e2 (a : N) Y : (h2_cF <= a)%N -> Fin Y ->
  Barr0 (retS (map N.to_nat e2_K) ([S0]^^(N.to_nat a) *> mk6 *> Y)) -[tm]->+ Start 978 M.KAc_E G0e (a - h2_cF) (mk6 *> Y).
Proof.
  intros Ha HY. pose proof (pinch_seq 0 a 0 Y ltac:(rewrite cF2_eq; lia) HY) as R.
  rewrite K2_eq, TkA2_eq, G2_eq, lp2_eq, cF2_eq in R.
  replace (Z.to_N (Z.of_N a - Z.of_N h2_cF)) with (a - h2_cF)%N in R by lia.
  exact R.
Qed.
Local Open Scope N_scope.
Theorem freeO_start84 st P m0 : freeO st e2_K = Some (P, m0) -> h2_cF + 2 <= m0 ->
  rden st (ls 0inf (map N.to_nat e2_K ++ KA)) 0inf -[tm]->+ Start 978 M.KAc_E G0e (m0 - 2 - h2_cF) (FtrO P).
Proof.
  intros HF Hm. eapply progress_trans; [exact (freeO_ok st e2_K P m0 HF)|].
  rewrite toksO_split by lia.
  apply (pinch84_e2 (m0 - 2) (retS (map N.to_nat (lin3s3_vdesc.vKN 1 (P - 2))) (rs (tl0 WdV) 0inf))); [lia|].
  apply Fin_retS. apply Fin_rs.
Qed.
Theorem e2_start84 :
  rden e2_st (ls 0inf (map N.to_nat e2_K ++ KA)) 0inf -[tm]->+
  Start 978 KAc_e3 (Z.to_N (G0Z 978 K_e3 4)) Fb00_e3 (FtrO 63084).
Proof.
  pose proof (freeO_start84 e2_st 63084%nat e2_m0 e2_chk e2_gap57) as R.
  rewrite e2_fb57 in R. rewrite g0_e3. exact R.
Qed.
