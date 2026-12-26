From BusyCoq Require BB62 TM.
From L3 Require lin3b2_sim lin3e52_e2 lin3e52_odd lin3e53_link lin3e76_inst lin3e84_i2 lin3s3_vdesc.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3d24_leftend lin3e23_body lin3e65_lock.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e23_end lin3e23_val3 lin3e25_val3 lin3e22_val3 lin3e50_sweep lin3b2_rle lin3s11_tape lin3s14_ltape lin3b1_jump lin3e0_fastphi lin3e72_ind lin3e74_rec lin3e81_inst.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition far4X : list run := [(S1, 6)].
Definition far4Z : list titem := [TReg 63083 63082; TRun (S0, 30); TRun (S1, 6); TRun (S0, 6); TRun (S1, 3); TRun (S0, 1); TRun (S1, 6)].
Lemma retS_vKN k : forall p v,
  lin3e23_body.retS (map N.to_nat (lin3s3_vdesc.vKN p k)) v = trainS (p + k) k v.
Proof.
  induction k as [|k IH]; intros p v.
  - reflexivity.
  - rewrite lin3s3_vdesc.vKN_snoc, map_app, lin3e23_body.retS_app, IH. cbn [map lin3e23_body.retS].
    replace (p + S k)%nat with (S (p + k)) by lia. cbn [trainS Nat.pred].
    replace (N.to_nat 2 - 2)%nat with 0%nat by reflexivity.
    replace (N.to_nat (6 * lin3e0_fastphi.LpF (S (p + k)) + 2) - 2)%nat with (N.to_nat (6 * LpN (S (p + k)))) by (rewrite lin3e0_fastphi.LpF_eq; lia).
    reflexivity.
Qed.
Lemma WdV_runs : rs (tl0 lin3e52_odd.WdV) 0inf = den [(S0, 30); (S1, 6); (S0, 6); (S1, 3); (S0, 1); (S1, 6)]%N 0inf.
Proof. vm_compute. reflexivity. Qed.
Theorem far4_den : lin3e53_link.FtrO 63084 = den far4X (den (matI far4Z) 0inf).
Proof.
  unfold lin3e53_link.FtrO, far4X, far4Z. change (63084 - 2)%nat with 63082%nat.
  rewrite (retS_vKN 63082 1). change (1 + 63082)%nat with 63083%nat. rewrite WdV_runs.
  cbn [matI]. rewrite lin3b2_sim.den_app, regRuns_den. reflexivity.
Qed.
Lemma start4_form R :
  lin3e23_end.Start (lp (seqL 1)) (map N.to_nat (lTkA (seqL 1))) (Z.to_N (lin3e23_end.G0Z (lp (seqL 1)) (KfL (lp (seqL 1))) (1 + 1 + 2))) lin3e23_val3.Fb00_e3 R =
  lin3e23_end.Start 978 KAc_e3 (Z.to_N (lin3e23_end.G0Z 978 K_e3 4)) lin3e23_val3.Fb00_e3 R.
Proof.
  rewrite seq1_eq, !setM_lp, setM_lTkA.
  destruct lin3e76_inst.f4 as (E1 & _ & _ & _ & E5). rewrite E5, E1, lin3e76_inst.K4. reflexivity.
Qed.
Theorem e2_x4 :
  rden lin3e52_e2.e2_st (ls 0inf (map N.to_nat lin3e52_e2.e2_K ++ lin3d24_leftend.KA)) 0inf -[tm]->+ sdenL (x4 far4X far4Z).
Proof.
  eapply progress_trans; [exact lin3e84_i2.e2_start84|]. rewrite far4_den, <- start4_form. exact (start_x4 far4X far4Z).
Qed.
