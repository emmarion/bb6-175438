From BusyCoq Require TM.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e9_unit lin3e84_seq lin3e91_sweep lin3e101_hand lin3e107_cfold lin3e112_cls lin3e112_join lin3e121_ind lin3e706_join lin3f02_child lin3e51_blife lin3e23_body lin3f07_parent lin3e93_sweep lin3f07_class lin3f40_gap.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
   HRp HS HE OK (pinchK_ge2 m) HG ltac:(rewrite Nat2N.id;unfold GG;fold CC;lia)) as R1.
 rewrite E0 in R1. unfold pinched in R1. rewrite !retS_app in R1. cbn [retS] in R1.
 replace (6+3*sp+(3+np)-2) with (N.to_nat (aE sp np)) in R1 by (unfold aE;lia).
 assert (EaN:aE sp np=aEBN m Fb) by (rewrite <-Ea,N2Z.id;reflexivity).
 rewrite EaN in R1.
 destruct (pinch_irr_tail m (aEBN m Fb) (S (qE m)) gg _
   (eb_IrrL m Fb _ 1 gg Em eq_refl ltac:(unfold gg;lia)) (Fin_endTail st)) as (gd & Eg & R2).
 eexists. split;[exact (progress_trans _ _ _ _ R1 R2)|].
 exists gd. split;[exact Eg|].
 replace (Z.to_nat (CC-3+kEB m Fb-21-8*Z.of_nat (Lp (qE m))-4*Z.of_nat (qE m)-costL m Fb))
   with (N.to_nat (Z.to_N (Z.of_nat gg-costL m Fb))) by (unfold gg;lia).
 reflexivity.
Qed.
