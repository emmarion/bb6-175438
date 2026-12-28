(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require TM.
From L3 Require Import c6_to_z09_h2 e112_to_e216_room e121_to_e202_path e122_to_i44_rear e137_to_e293_walk e17_to_e54_endl e21_to_e196_balance
 e227_to_e373_lift e22_to_e57_ev e478_to_f03_fits e59_to_f07_parent e61_to_e112_gap e74_to_e96_ind e78_to_e89_e83 e84_to_e734_frozen
 e93_to_e191_boundary e9_to_e16_pi f01_to_f03_head.
From L3 Require lin3f40_gap.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3f28_entry.
Import Znumtheory Zpow_facts lin3r_rules lin3k_phi lin3e9_unit lin3e84_seq lin3e91_sweep lin3e101_hand lin3e107_cfold lin3e112_cls lin3e112_join
 lin3e121_ind lin3e706_join lin3f02_child lin3e51_blife lin3e23_body lin3f07_parent lin3e93_sweep lin3f07_class lin3f40_gap.
Local Open Scope nat_scope.
Theorem child_gap0 m Fb t g R c obj (len:nat) (st:sst) :
 Nat.even m=false -> atChild m Fb t g R c ->
 StepOKC (scE m Fb) obj len st -> obj 0inf=incoming m t g R 0inf -> endOK st ->
 (costL m Fb<=ggR m Fb len st)%Z ->
 exists dst,c -[tm]->+ dst /\
 DeathGap m Fb (Z.to_nat (ggR m Fb len st-costL m Fb)) (endTail st) dst.
Proof.
 intros Em (s' & np & B1 & B2 & B4 & B5 & HRp & ->) HS E0 HE Hcost.
 pose proof (costL_pos m Fb Em) as Hc0.
 assert (Hq:1<=qE m) by lia.
 destruct (parent_law (qE m) s' Hq ltac:(lia) B4) as (HKp & HU & EFw & _ & _ & _ & sp & Hsp & Esp & EP).
 pose proof (eb_gap m Fb s' np sp Em B1 B2 B4 B5 Esp) as Ea.
 pose proof (eb_cells m Fb s' sp Em B1 B2 B4 Esp EP) as Ek.
 pose proof (lin3e51_blife.clO_le (S (qE m)) sp) as Hcl.
 pose proof (lin3e51_blife.Lp_ge (qE m)) as HLp.
 unfold ggR in Hcost. unfold ggR.
 set (CC:=(Z.of_nat (2+clS (scE m Fb) (WcE m)+GE m Fb+len)+endGap st)%Z) in *.
 set (gg:=Z.to_nat (CC-3+kEB m Fb-21-8*Z.of_nat (Lp (qE m))-4*Z.of_nat (qE m))).
 set (GG:=Z.to_nat (CC-3)).
 assert (OK:parentOK (Kpar (qE m) s') (S (qE m)) sp (hdd (hbS (qE m) s')::dg (blkS (qE m) s')++[0;1])).
 { split;[exact HKp|]. split;[lia|]. split;[exact Hsp|]. split;[exact HU|]. split;[exact EFw|exact EP]. }
 assert (HG:gapEq (S (qE m)) sp GG gg).
 { unfold gapEq,GG,gg. replace (S (qE m)-1) with (qE m) by lia. lia. }
 pose proof (end_return (scE m Fb) obj len st (WcE m) (N.of_nat (GE m Fb)) 2
   (Kpar (qE m) s') (S (qE m)) sp np _ (map N.to_nat (pinchK m)) GG gg
   HRp HS HE OK (pinchK_ge2 m) HG ltac:(rewrite Nat2N.id;unfold GG;fold CC;(clear - CC Ek Esp HLp Hc0 Hcl Hcost;lia))) as R1.
 rewrite E0 in R1. unfold pinched in R1. rewrite !retS_app in R1. cbn [retS] in R1.
 replace (6+3*sp+(3+np)-2) with (N.to_nat (aE sp np)) in R1 by (unfold aE;(clear - CC Ek Esp HLp Hc0 Hcl Hcost;lia)).
 assert (EaN:aE sp np=aEBN m Fb) by (rewrite <-Ea,N2Z.id;reflexivity).
 rewrite EaN in R1.
 destruct (pinch_irr_tail m (aEBN m Fb) (S (qE m)) gg _
   (eb_IrrL m Fb _ 1 gg Em eq_refl ltac:(unfold gg;(clear - B1 B5 CC Ea EaN Ek Esp HLp Hc0 Hcl Hcost;lia))) (Fin_endTail st)) as (gd & Eg & R2).
 eexists. split;[exact (progress_trans _ _ _ _ R1 R2)|].
 exists gd. split;[exact Eg|].
 replace (Z.to_nat (CC-3+kEB m Fb-21-8*Z.of_nat (Lp (qE m))-4*Z.of_nat (qE m)-costL m Fb))
   with (N.to_nat (Z.to_N (Z.of_nat gg-costL m Fb))) by (unfold gg;(clear - Hc0;lia)).
 reflexivity.
Qed.
End lin3f28_entry.

Module lin3f02_last.
Import lin3r_rules lin3e221_loop lin3e36_res lin3e108_l1s lin3e79_pop lin3e137_cnt lin3e368_origin lin3e451_pairs lin3e705_end lin3e96_ind
 lin3e706_shape lin3e706_single lin3f01_trail lin3f02_child.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem tail_child n Fb h a t g R c :
 let m:=S n in let k:=level n in
 Nat.even m=false -> leftCount m=1 ->
 firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 tailAt n (Lres m Fb) h a t g R c ->
 exists dst,c -[tm]->+ dst /\
 atChild m Fb (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) dst.
Proof.
 intros m k E One I N Start. unfold tailAt in Start. cbv zeta in Start.
 pose proof (terminal_index n h a I N) as Z.
 pose proof (final_exp m) as Exp. cbv zeta in Exp.
 fold m in Z. unfold endIndex in Z,Exp. rewrite One in Z,Exp.
 replace (nnL m+1-1) with (nnL m) in Z,Exp by lia.
 fold k m in Start. rewrite Z,One in Start.
 unfold lin3e451_pairs.residual in Start. cbn [seq map] in Start.
 rewrite (proj1 (lin3e79_pop.chk_shift k (nnL m) ltac:(unfold k,level;lia))) in Start.
 exact (singleton_child m Fb (tailSeed m+1) _ _ c E ltac:(lia) Exp Start).
Qed.
End lin3f02_last.
