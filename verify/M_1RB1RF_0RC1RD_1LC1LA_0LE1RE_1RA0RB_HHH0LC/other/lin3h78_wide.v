From L3 Require lin3b1_jump lin3d25_window lin3e127_toti lin3e227_upper lin3e305_room lin3e318_ratio lin3e318_three lin3e38_lvl lin3e38_sz lin3e658_general lin3e9_unit lin3h36_four lin3s6_kd.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d25_window.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3e227_upper lin3e38_lvl lin3e38_sz.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h36_four.
Local Open Scope Z_scope.
Lemma toll_form n : RegSz n -> 3*tollL n=32*4^Z.of_nat n-9*Z.of_nat n-20.
Proof.
 intro R. unfold tollL. pose proof (lin3e38_sz.UK_R n R) as U. pose proof (lin3e38_sz.L_A n R) as A.
 revert U A. generalize (lin3d25_window.UoN n) (lin3s6_kd.KdC n) (Z.of_N (LpN n)) (4^Z.of_nat n). intros. lia.
Qed.
Lemma ap_form n : RegSz n -> AP n=8*4^Z.of_nat n-3*Z.of_nat n-12.
Proof.
 intro R. rewrite (lin3e127_toti.AP_R n R). pose proof (lin3e38_sz.L_A n R) as A.
 revert A. generalize (Z.of_N (LpN n)) (4^Z.of_nat n). intros. lia.
Qed.
Lemma rapid_e4 ka w : (3<=ka)%nat -> lin3e318_three.rapid (e4 ka w).
Proof.
 intro K. exact (conj (lin3e658_general.quick_scale 1) (conj (lin3e305_room.kap_all ka 2 K)
   (lin3e318_ratio.toll_ratio (PL ka 3) (lin3e38_lvl.regPL ka 3 K)))).
Qed.
