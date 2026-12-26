(* lin3xs6_z_xk0_walk: lin3xk0_walk WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xk0_walk. *)
From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3d28_dd lin3d31_child lin3e0_fastphi lin3e105_skel lin3e108_l1 lin3e108_l1s lin3e111_int lin3e111_marg lin3e12_ret lin3e17_val lin3e20_zone lin3e331_unit lin3e35_kap lin3e707_cost lin3e707_token lin3e707_train lin3e709_body lin3e709_render lin3e709_stage lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e93_sweep lin3f10_body lin3xs6_z_f10_body lin3f10_cycle lin3xs6_z_f10_cycle lin3f10_guard lin3xs6_z_f10_guard lin3f10_stage lin3xs6_z_f10_stage lin3f13_dead lin3xs6_z_f13_dead lin3h96_walk lin3xs6_z_h96_walk lin3i03_meter lin3v21_tight.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require lin3f79_base lin3f11_walk lin3xs6_z_f11_walk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3d28_dd lin3e12_ret lin3e17_val lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e93_sweep.
From L3 Require Import lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3f10_guard lin3xs6_z_f10_guard lin3f10_body lin3xs6_z_f10_body lin3f10_stage lin3xs6_z_f10_stage lin3f10_cycle lin3xs6_z_f10_cycle lin3f13_dead lin3xs6_z_f13_dead lin3h96_walk lin3xs6_z_h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep.
From L3 Require Import lin3f11_walk lin3xs6_z_f11_walk.
From L3 Require Import lin3xk0_walk.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem series_walkTM r k G n t u os :
 rOK r -> 3<=k -> seriesT k G n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+1+offM f u<=lin3e707_train.ceiling k+t ->
 phaseM r k f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  lin3f79_base.StepOKL s obj len d /\ phaseM r k b w d /\
  w+3+t=q+u*(PK k+3)+n+offM f u /\
  (forall R,den (runsL k os R) 0inf=obj (Dd *> [S0]^^(N.to_nat G) *> den R 0inf)).
Proof.
 intros R0 K H. induction H as [m p tt M N Pp Bt | t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *. change (offM f 1) with 1 in *.
   assert (J:forall j h,j<>KV -> snugR r k j h q 2 s ->
     exists d,vtrain s (fast_lean p (PK k-p-1) tt++dtsN p)=Some d /\ snugR r k j h (q+PK k+1) 2 d).
   { intros j h Jv Fj. exact (lean_read_r r k p tt j h q s R0 K Jv Q ltac:(lia) Pp Bt Fj). }
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   assert (X:exists d,vtrain s (fast_lean p (PK k-p-1) tt++dtsN p)=Some d /\ phaseM r k f (q+PK k+1) d).
   { destruct f;cbn [phaseM] in *;apply J;[discriminate|exact F|discriminate|exact F]. }
   destruct X as (d & V & A).
   exists d,(q+PK k+1). do 2 eexists. split;[exact (lin3f79_base.vtrainC_okL _ _ _ V)|].
   split;[exact A|]. split;[lia|].
   pose proof (proj1 (large_scale k K)) as U0.
   intro R. cbn [runsL trailRuns]. unfold leanRuns.
   rewrite trailRuns_den,trRuns_den,endRuns_den.
   rewrite lean_fast,markers,map_app,lin3d31_child.trainR_app,dts_train by lia. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (seriesT_bound _ _ _ _ _ _ H) as (Bd & U1).
   pose proof (offM_step f u U1) as OS.
   assert (G3:gainM f<=3) by (unfold gainM;destruct f;lia).
   assert (G1:1<=gainM f) by (unfold gainM;destruct f;lia).
   assert (Ub:PK k+3<=u*(PK k+3)) by (rewrite <-(Nat.mul_1_l (PK k+3)) at 1;apply Nat.mul_le_mono_r;exact U1).
   destruct (whole_readM r k t m o f q s R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+(t-m)+gainM f) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & obj & len & L & Uu & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.word_lawL _ _ _ _ E)
    (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ V) L)) as P.
   exists e,w. do 2 eexists. split;[exact P|].
   split;[exact Uu|]. split;[unfold q1 in I;lia|].
   intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
