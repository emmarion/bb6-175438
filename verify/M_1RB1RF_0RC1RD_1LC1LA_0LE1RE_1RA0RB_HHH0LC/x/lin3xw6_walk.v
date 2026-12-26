From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3d28_dd lin3d31_child lin3e0_fastphi lin3e105_skel lin3e108_l1 lin3e108_l1s lin3e111_int lin3e111_marg lin3e12_ret lin3e17_val lin3e20_zone lin3e331_unit lin3e35_kap lin3e707_cost lin3e707_token lin3e707_train lin3e709_body lin3e709_render lin3e709_stage lin3e709_walk lin3e714_reserve lin3e93_sweep lin3f10_body lin3f10_cycle lin3f10_guard lin3f10_stage lin3f13_dead lin3h96_walk lin3i03_meter lin3v21_tight.
From Coq Require Import List Arith Lia ZArith NArith.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
From L3 Require lin3e24_law lin3e0_fastphi lin3e51_sweepv lin3e9_inv lin3e20_den lin3f14_child lin3xe0_num.
From L3 Require Import lin3e111_marg lin3v21_walk lin3e37_lean lin3f10_train lin3k_phi lin3b1_jump lin3e92_inv lin3e83_law lin3xd2_trunc lin3xe0_step lin3xe0_trail lin3xe0_walk lin3xv3_ltr lin3xv3_lstep lin3xv8_ftr lin3xv8_fstep.
From L3 Require lin3xv8_fwalk.
Import ListNotations.
(* lin3xw6_walk: THE REGISTER READING OF A NESTED LATE OBJECT OF ANY NESTING DEPTH m (lin3xv8_fwalk.series_walkFE with the size length bs + Lf + 1 = PK + m;
   m = 1 is lin3xv8, m = 0 the late object of lin3xv3).  Head digit 1.  Mentions the old base: rOK (and snugR / phase_r). *)
Theorem series_walkME x r k n t u os T b0 bs Lf g R2 :
 rOK r -> 3<=k -> lin3xe0_trail.seriesL k n t u os -> 1<=Lf -> S Lf<=PK k -> length bs+Lf+1=PK k+x ->
 Forall (broad k) ([Z.to_N (T-2)]++List.map (fun b=>(b-2)%N) (rev bs)) -> broad k (b0-2)%N -> rN (b0-2)%N=2 ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+2+x<=lin3e707_train.ceiling k+t ->
 phase_r r k f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepM s obj len d /\ phase_r r k b w d /\
  w+2+t=q+u*(PK k+3)+n+1+x /\
  den (runsL k os (lin3xv8_fstep.fallObjE k T (b0::bs) Lf g [] R2)) 0inf=
   obj (Dd *> [S0]^^(N.to_nat g) *> den R2 0inf).
Proof.
 intros R0 K H L1 Lp1 Lb FB B0 Rs. induction H as [N|t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *.
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   assert (X:exists d,vtrain s (lin3xv8_fwalk.fallTrain T (b0::bs) Lf)=Some d /\ phase_r r k f (q+length bs+3+Lf) d).
   { destruct f;cbn [phase_r] in *;[apply (lin3xv8_fwalk.fall_readE r k T b0 bs Lf KE 1)|apply (lin3xv8_fwalk.fall_readE r k T b0 bs Lf K1 0)];try assumption;try discriminate;lia. }
   destruct X as (d & V & A).
   exists d,(q+length bs+3+Lf). do 2 eexists. split;[exact (trainM_ok _ _ _ V)|].
   split;[exact A|]. split;[lia|]. cbn [runsL]. exact (lin3xv8_fwalk.fall_denE k T (b0::bs) Lf g R2 L1).
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (lin3xe0_walk.lateL_bound _ _ _ _ _ H) as (Bd & U1).
   destruct (whole_read_r r k t m o f q s R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+2+(t-m)) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & obj & len & L & Uu & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepM_trans _ _ _ _ _ _ _ (wordM_law _ _ _ _ E)
    (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V) L)) as P.
   exists e,w. do 2 eexists. split;[exact P|].
   split;[exact Uu|]. split;[unfold q1 in I;lia|].
   rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
