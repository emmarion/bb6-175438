(* lin3xs6_z_h84_ice: lin3h84_ice WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3h84_ice. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3c3_marker lin3d24_leftend lin3d25_comp lin3d25_train lin3d27_death lin3d38_level0 lin3e0_fastphi lin3e111_int lin3e126_foldz lin3e17_val lin3e23_body lin3e25_body lin3e35_kap lin3e50_btrain lin3e51_wake lin3e52_even lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e740_end lin3xs6_z_e740_end lin3e84_seq lin3e91_chain lin3e93_sweep lin3e96_ind lin3f10_guard lin3xs6_z_f10_guard lin3f43_vend lin3xs6_z_f43_vend lin3k_phi lin3r_round lin3r_rules lin3w_episodes lin3w_wipe.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e0_fastphi lin3e17_val lin3e35_kap lin3e91_chain lin3e111_int lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d27_death lin3e17_val.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e0_fastphi lin3e35_kap lin3e96_ind lin3e91_chain lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_cost lin3e126_foldz lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e707_cost lin3e714_train lin3xs6_z_e714_train lin3e714_step lin3xs6_z_e714_step.
From L3 Require Import lin3e740_end lin3xs6_z_e740_end lin3e707_train lin3e707_cost lin3e111_int lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3f10_guard lin3xs6_z_f10_guard lin3e52_even lin3e126_foldz lin3f43_vend lin3xs6_z_f43_vend lin3e93_sweep.
From L3 Require Import lin3h84_ice.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Lemma vtrain_ice r P q1 p a :
 rOK r -> 128<=P -> p<=P -> 64<=q1 -> q1+p+3<=limit P ->
 margin r (p4 P) KE 0 q1 4 a ->
 exists d h I b',vobjZ a (ZV (dtsN (S p)) (N.of_nat (finishPay P)))=Some d /\
 d=(KE,[h],q1+p+2,I) /\ h<=1 /\ margin r (p4 P) KE 1 (q1+p+2) b' d.
Proof.
 intros R0 L LP Q Y F. pose proof R0 as [R1 _].
 pose proof (big_price P L) as B.
 destruct (bank_marker r (p4 P) KE 0 q1 4 a (6*LpF p) R1
   (small_cost P q1 L ltac:(unfold limit in Y;lia)) B Q ltac:(discriminate)
   F (N2Z.is_nonneg _) (proj2 (six_bound p P LP))) as (d0 & E & H).
 rewrite six_res in H.
 destruct (scale_six r P KE 0 p R1 L ltac:(discriminate) LP (S q1) d0 ltac:(lia) ltac:(lia) H)
   as (u & Train & Next).
 pose proof (small_cost P (S q1+p) L ltac:(unfold limit in Y;lia)) as C.
 assert (G:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 destruct (vend_e r (p4 P) 0 (S q1+p) 2 u (N.of_nat (finishPay P)) R0 B ltac:(lia) ltac:(lia) Next)
    as (d & h' & q' & O & Good & Sz).
 destruct u as [[[ku Hu] qu] Iu]. destruct Next as [(-> & Len & -> & _) _].
 destruct Hu;[|discriminate Len].
 destruct (vend_shape _ _ _ _ O) as (h & I' & -> & Hh).
 destruct Good as [Fit Mar]. pose proof Fit as (_ & Lh & Lq & _). cbn [length] in Lh. subst h' q'.
 exists (KE,[h],S (S q1+p),I'),h,I'. eexists.
 replace (q1+p+2) with (S (S q1+p)) by lia.
 split;[|split;[reflexivity|split;[exact Hh|exact (conj Fit Mar)]]].
 cbn [vobjZ dtsN vtrain]. rewrite E,Train. exact O.
Qed.
