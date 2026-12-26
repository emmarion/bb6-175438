(* lin3xs6_z_xk0_exit: lin3xk0_exit WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xk0_exit. *)
From BusyCoq Require Individual62.
From L3 Require lin3xk0_walk lin3xs6_z_xk0_walk lin3e332_append lin3e478_moves lin3e331_unit lin3e83_law lin3v21_three lin3xs6_z_v21_three lin3v21_tight lin3v21_walk lin3xs6_z_v21_walk lin3v21_cthree lin3xs6_z_v21_cthree lin3v21_four lin3xs6_z_v21_four lin3v09_site lin3f10_entry lin3xs6_z_f10_entry lin3f11_walk lin3xs6_z_f11_walk lin3f14_child lin3xs6_z_f14_child lin3f14_frozen lin3xs6_z_f14_frozen lin3e105_skel lin3e51_sweepv lin3e368_origin lin3e36_res lin3e91_chain lin3f01_enter lin3f01_sweep lin3f02_last lin3f02_site lin3x04_site lin3x05_child lin3xs6_z_x05_child lin3x05_site lin3e787_visit lin3e706_single lin3e706_join lin3e112_join.
From L3 Require lin3b2_rle lin3e136_foldv lin3e17_law lin3e20_zone lin3e213_train lin3e216_room lin3e220_choice lin3e221_loop lin3e223_place lin3e223_token lin3e35_kap lin3e699_guard lin3e700_space lin3e705_end lin3e707_cost lin3e707_token lin3e709_walk lin3e712_rest lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e731_render lin3e787_stop lin3e93_sweep lin3f01_guard lin3f01_site lin3f10_guard lin3xs6_z_f10_guard lin3f11_child lin3f15_child lin3f79_base lin3v16_three lin3xs6_z_v16_three lin3v16_threes lin3xs6_z_v16_threes lin3x04_exits lin3xs6_z_x04_exits lin3x04_pass lin3xs6_z_x04_pass.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e220_choice lin3e223_token lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e709_walk lin3f01_site lin3f01_guard lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_cost lin3e213_train lin3e216_room lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f11_child lin3e93_sweep lin3x04_pass lin3xs6_z_x04_pass lin3x04_exits lin3xs6_z_x04_exits.
From L3 Require Import lin3xk0_exit.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem three_exit_lean n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossThree -> lin3v21_cthree.leanBandThree n -> 4<=turnsLeft (S n) (20+4*q) ->
 trailExit n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 Stop (Gd & Lh & Lr) U4. cbv zeta in Lh,Lr. fold k q in Gd,Lh,Lr. unfold trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 set (p:=2*PK k+3).
 pose proof (room_to_cross n K7) as Room. fold k q in Room.
 pose proof (last_room n K7) as Room2. fold k q in Room2.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (lin3v16_threes.three_price n q s mm K7 eq_refl Stop CD) as (Rg & Cg & Bc & Cr & Res).
 cbv zeta in Rg,Cg,Bc,Cr,Res. fold k in Rg,Cg,Bc,Cr,Res.
 set (d:=3+2*(q+2)) in *. set (j:=lin3e368_origin.firstIndex false (18+4*q)) in *.
 set (w:=lowerGap k j d (bigToken s mm)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 assert (Eh:h=18+4*q+2) by lia. assert (Eh2:h=20+4*q) by lia. subst t.
 rewrite <-Hg in Lr. change (S (2+d)) with (2+S d) in Hg. rewrite <-Hg in Rg,Cg.
 assert (HI:den R 0inf=itemV (Bword (PK k) (N.of_nat (residueM k (j+2) (2+S d) w))) (den O 0inf)).
 { rewrite HR. exact (lin3f15_child.older_item k _ O). }
 set (cr:=N.of_nat (residueM k (j+2) (2+S d) w)) in *.
 rewrite <-Eh2 in U4.
 destruct (lin3v21_three.three_series_lean n q g Room Room2 Stop Gd Lh Pay) as ((Ser & T14) & U1 & Sm & A4 & Xa & N0).
 fold k d in Ser,T14,Sm,Xa,A4. rewrite <-Eh in Ser,T14,Sm,Lr. rewrite <-Ea in Ser,T14,Lr.
 set (gl:=lin3v21_three.leanGap k (lin3e36_res.i0K k+(a-2)) (S d) g) in *.
 set (u:=turnsLeft (S n) h) in *. set (b:=lin3e709_walk.lastSide false u).
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (count_small n) as Cs. fold k in Cs.
 assert (K:3<=k) by lia.
 destruct (lin3xs6_z_f10_entry.child_entry (S n) Fb ltac:(unfold k,level in K7;lia) Ev Lc) as (d0 & P0 & D0).
 change (S (S n)+2) with k in P0,D0.
 assert (Ts:tailSeed (S n)=1) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in *.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Ub:u<=P0K k) by lia. assert (Tb:S d<=P0K k) by lia.
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (OM:lin3f11_walk.offM false u=if b then 2 else 1).
 { unfold b,lin3e709_walk.lastSide,lin3f11_walk.offM. destruct (Nat.even u);reflexivity. }
 destruct (lin3xs6_z_xk0_walk.series_walkTM 17 k gl (S d) _ u _ ltac:(unfold rOK;lia) K Ser false (PK k+4) d0
   ltac:(lia) ltac:(rewrite OM;destruct b;lia) D0) as (d1 & w1 & obj & len & Step & Ph & W0 & Eq).
 fold b in Ph. rewrite OM in W0. clear OM.
 assert (Gl:(Z.of_N gl<=Z.of_N g)%Z /\ lin3e105_skel.rN gl=3).
 { assert (Pg:(0<Z.of_N gl)%Z) by lia.
   unfold gl,lin3v21_three.leanGap in Pg |- *.
   pose proof (Z.mul_div_le (lin3e83_law.tokJ k (lin3e36_res.i0K k+(a-2)+2) (S d+2)-14) 3 ltac:(lia)) as Dv.
   assert (D0':(0<=(lin3e83_law.tokJ k (lin3e36_res.i0K k+(a-2)+2) (S d+2)-14)/3)%Z) by (apply Z.div_pos;lia).
   split;[lia|]. rewrite lin3v21_tight.gap_res by lia. exact Rg. }
 destruct Gl as (Gl1 & Gl2).
 assert (Lim:w1+p+5<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. clear -W0 Mu Mv Tb Sq. destruct b;nia. }
 assert (Qc:w1+p+5<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. clear -W0 Mu Mv Tb Sq. destruct b;nia. }
 assert (W66:66<=w1) by (clear -W0 Mu4 PKe Big;destruct b;lia).
 assert (Bq:forall x,x<=w1+p+5 -> (lin3e111_marg.BQ x<=p4 (P0K k))%Z).
 { intros x Hx. exact (small_cost (P0K k) x ltac:(lia) ltac:(lia)). }
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
 pose proof (compare_p4 (PK k) (upperP k) ltac:(lia)) as Up.
 destruct Cr as (Clo & Chi). change (2*PK k+3) with p in Bc,Clo,Chi,Res.
 pose proof (Bq w1 ltac:(lia)) as V0. pose proof (Bq (3+w1) ltac:(lia)) as V1.
 pose proof (Bq (3+w1-1+p) ltac:(lia)) as V2. pose proof (Bq (3+w1+p) ltac:(lia)) as V3.
 assert (R18:rOK 18) by (unfold rOK;lia).
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 pose proof (lin3xs6_z_f14_child.lift_ok 17 (upperP k) w1 ltac:(unfold rOK;lia) ltac:(clear -W0 Mu4 PKe UPe Big;destruct b;lia)) as Lf.
 assert (Fin:exists d2 e,lin3e93_sweep.vend d1 true gl=Some d2 /\ vitemV d2 (Bword (PK k) cr)=Some e /\
   margin 18 (p4 (upperP k)) K1 1 (w1+p+(if b then 4 else 5)) 3 e).
 { destruct b;cbn [lin3xs6_z_f11_walk.phaseM] in Ph;unfold snugR in Ph.
   - pose proof (lift_reserve 17 _ (p4 (upperP k)) _ _ _ _ _ ltac:(lia) X0 ltac:(lia) Lf Ph) as P18.
     destruct (end_r (17+1) (p4 (upperP k)) KE 0 w1 d1 gl KV 0 (3+w1) R18
       ltac:(lia) ltac:(lia) ltac:(discriminate) P18 ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
     rewrite Gl2 in M2.
     destruct (lin3xs6_z_f14_frozen.frozen_word 18 (upperP k) (PK k) false (3+w1) d2 cr R18
       ltac:(lia) ltac:(fold p;lia) ltac:(lia) ltac:(fold p;lia) ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) M2) as (e & E & Mf).
     exists d2,e. split;[exact E2|]. split;[exact E|]. cbv zeta in Mf. fold p in Mf. rewrite Res in Mf.
     replace (w1+p+4) with (3+w1-1+p+2) by lia. exact Mf.
   - pose proof (lift_reserve 17 _ (p4 (upperP k)) _ _ _ _ _ ltac:(lia) X0 ltac:(lia) Lf Ph) as P18.
     destruct (end_r (17+1) (p4 (upperP k)) K1 1 w1 d1 gl KE 0 (3+w1) R18
       ltac:(lia) ltac:(lia) ltac:(discriminate) P18 ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
     rewrite Gl2 in M2.
     destruct (lin3xs6_z_f14_frozen.frozen_word 18 (upperP k) (PK k) true (3+w1) d2 cr R18
       ltac:(lia) ltac:(fold p;lia) ltac:(lia) ltac:(fold p;lia) ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) M2) as (e & E & Mf).
     exists d2,e. split;[exact E2|]. split;[exact E|]. cbv zeta in Mf. fold p in Mf. rewrite Res in Mf.
     replace (w1+p+5) with (3+w1+p+2) by lia. exact Mf. }
 destruct Fin as (d2 & e & E2 & E & Mf).
 assert (E2':lin3e93_sweep.vobj d1 (lin3e51_sweepv.OA [] gl)=Some d2) by exact E2.
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ P0)
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Step
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ E2') (lin3f79_base.vitemVC_okL _ _ _ E)))) as Run.
 split;[exact Eh2|].
 exists e,(w1+p+(if b then 4 else 5)),3,XK. do 2 eexists. split;[exact Run|].
 split;[exact Mf|]. split;[left;reflexivity|].
 split;[clear -W0 Tb PKe;unfold p;destruct b;lia|].
 assert (J:lin3e706_single.finalPlan n h<>[]).
 { unfold lin3e706_single.finalPlan. intro X. apply (f_equal (@length _)) in X.
   rewrite lin3e478_moves.plan_length in X. discriminate. }
 change (lin3e478_moves.plan k (tailOffset (S n)) (u-1)) with (lin3e706_single.finalPlan n h) in Eq.
 unfold lin3e706_join.incoming,lin3e706_single.rearRuns. fold k. change (S (S n)+2) with k.
 rewrite (lin3e332_append.reset_G k g _ J). rewrite (Eq R),!lin3e331_unit.markers,HI. reflexivity.
Qed.
