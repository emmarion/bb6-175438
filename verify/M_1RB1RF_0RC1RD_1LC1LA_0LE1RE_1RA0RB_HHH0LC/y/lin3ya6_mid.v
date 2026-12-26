(* lin3ya6_mid (stage lin3ya6): THE OCCUPIED ROOT AT C = 1 mod 4 IN THE MIDDLE BAND (112 X < 15 A, A < 8 X + 3 P + 12), over any rows.
   The visit is the ordinary merge visit; only the exact count comes from the digits of the contact value (lin3e774_merge.merges) and not from the test mergeB.
     mid_merge : lin3v09_scan.over_merge for lin3v12_mid.midScan, as a walk over any rest z;   Level a variable. *)
From BusyCoq Require TM.
From L3 Require lin3d40_bridge lin3e0_fastphi.
From L3 Require Import lin3e15_ucls.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e237_value lin3e257_div lin3e30_e2c lin3e276_trail lin3e35_cst lin3e276_value lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3m3_child lin3r13_psi lin3s7_blk lin3e9_unit lin3e9_inv lin3e9_ret lin3e11_inv lin3e17_valb lin3e17_ret lin3e19_cert lin3e20_asc lin3e20_zone lin3e27_merge lin3e27_law lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e276_enter lin3e525_tick lin3e257_gate lin3e582_route lin3e277_balance lin3e525_pass lin3e40_cross lin3e772_bounds lin3e767_cross lin3e767_merge lin3e772_merge lin3e38_sz lin3c9_glue lin3e103_asc lin3e223_place lin3e280_gap lin3e672_lean lin3v12_ends lin3e774_merge lin3e774_inside lin3e774_residue lin3e774_land lin3e230_enter.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require Import lin3v12_mid lin3e280_gap lin3e20_asc lin3e30_carry lin3e103_asc lin3e672_lean.
From L3 Require Import lin3m2_ahalf lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3e12_climb lin3e12_inv2 lin3e12_place lin3e12_ret lin3e17_val lin3e20_carry lin3k_phi lin3r19_jump lin3s3_ret lin3w_wipe.
Theorem mid_merge d r vs g z R :
 let P:=dP d in let x:=lastPaid P r vs in
 let A:=128*4^Z.of_nat P in let PE:=(2*S P+2)%nat in
 let OG:=OGc (S P) (KR P) true in let PEv:=PEc (S P) (KR P) true in
 midScan d r vs -> (4100<=g)%N -> 0<=(A+1)*x+OG ->
 A*x+PEv-psi (FE PE tE) 0+Z.of_nat (cOv PE)<=Z.of_N g-4 ->
 walks P r (lvOf P (vs,sixGap P,Some g,None)::z) R
  (lvOf P (removelast (newL P r vs),Z.to_N ((A+1)*x+OG),None,
     Some (Z.to_N (Z.of_N g-4-(A*x+PEv-psi (FE PE tE) 0)-Z.of_nat (cOv PE))))::z) R.
Proof.
 intros P x A PE OG PEv Scan Hg Hown Hroom X G s n Hs EX EG l0 _.
 pose proof (proj1 (proj1 Scan)) as HP. fold P in HP.
 assert (Er:Z.of_N G-Z.of_N (bOf (S P) s)=r) by (clear - EG;lia).
 destruct (mid_labels d r vs s n G Scan Hs Er) as (Bs & s1 & n1 & h & rho & m & (HB & Hs1 & RunX) & (Hr & RM) & EBl & OGe & PEe).
 fold P in RunX,Hr,RM,EBl,OGe,PEe. fold PE in PEe. change (last (newL P r vs) 0) with x in OGe,PEe.
 fold A OG in OGe. fold A PEv in PEe.
 assert (EP:PEof P=PE) by (unfold PEof,PE;lia). rewrite EP in Hr,RM.
 pose proof (used_psi (FE PE tE) rho rho (or_introl eq_refl)
               ltac:(change (maxSN (FE PE tE)) with (LpN PE-1)%N;clear - Hr;lia) ltac:(clear;lia)) as EU.
 rewrite N.sub_diag in EU.
 set (g':=(g-4-usedFN (FE PE tE) rho rho-N.of_nat (cOv PE))%N).
 assert (Hg':(usedFN (FE PE tE) rho rho+N.of_nat (cOv PE)+g'=g-4)%N).
 { unfold g'. revert Hroom EU PEe Hg. generalize (psi (FE PE tE) rho),(psi (FE PE tE) 0),(A*x),PEv,
     (usedFN (FE PE tE) rho rho),(cOv PE). clear. intros. lia. }
 pose proof (RM g (ls l0 (btoks Bs)) (den (runsZ (Pnx P) z R) 0inf) Hg) as R1.
 pose proof (phiFN_eq (FE PE tE) (N.to_nat rho)) as EF. rewrite N2Nat.id in EF. rewrite EF in R1. cbn [phiF fst] in R1.
 pose proof (usedFN_eq (FE PE tE) (N.to_nat rho) (N.to_nat rho)) as EV. rewrite N2Nat.id in EV.
 assert (Hr':(N.to_nat rho<Lp PE)%nat) by (rewrite LpN_eq in Hr;lia).
 pose proof (bc_ovf_x PE (N.to_nat rho) l0 (btoks Bs) (N.to_nat m) (N.to_nat g') (den (runsZ (Pnx P) z R) 0inf) Hr') as R2.
 replace (usedF (FE PE tE) (N.to_nat rho) (N.to_nat rho)+cOv PE+N.to_nat g')%nat with (N.to_nat (g-4)) in R2 by (clear - Hg' EV;lia).
 exists Bs,(5+3*rho+m)%N,(sRuns (WOv PE)++(S0,g')::runsZ (Pnx P) z R). split;[|split;[exact HB|split;[clear;lia|]]].
 - unfold Arr. cbn [btoks ls]. unfold denZ. cbn [runsZ lvOf]. rewrite trailRuns_den,denA_some by lia.
   eapply evstep_progress_trans;[apply RunX|]. eapply progress_trans;[exact R1|]. eapply progress_evstep_trans;[exact R2|].
   unfold Walk,lin3w_wipe.CHr. cbn [runsB]. rewrite sRuns_den,lin3d40_bridge.den_cons1.
   rewrite <-(app_nil_r (repeat Tp _)),rs_repP. cbn [rs].
   replace (N.to_nat (5+3*rho+m)) with (S (S (3+(3*N.to_nat rho+N.to_nat m))))%nat by lia. apply evstep_refl.
 - rewrite (restore_row P r vs s n Bs (5+3*rho+m)%N (sRuns (WOv PE)++(S0,g')::runsZ (Pnx P) z R) EBl).
   unfold bigToken. rewrite <-EX,N2Z.id. f_equal.
   assert (E1:(5+3*rho+m-2)%N=Z.to_N ((A+1)*x+OG)) by (revert OGe;generalize ((A+1)*x),OG;clear;intros;lia).
   assert (E2:g'=Z.to_N (Z.of_N g-4-(A*x+PEv-psi (FE PE tE) 0)-Z.of_nat (cOv PE))).
   { revert EU PEe Hg'. generalize (psi (FE PE tE) rho),(psi (FE PE tE) 0),(A*x),PEv,(usedFN (FE PE tE) rho rho),(cOv PE). clear. intros. lia. }
   rewrite <-E1,<-E2. unfold denZ,restored. cbn [runsZ lvOf]. unfold runsB. rewrite EP. reflexivity.
Qed.
