(* lin3xs6_z_v21_walk: lin3v21_walk WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v21_walk. *)
From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3d28_dd lin3d31_child lin3e0_fastphi lin3e105_skel lin3e108_l1 lin3e108_l1s lin3e111_int lin3e111_marg lin3e12_ret lin3e17_val lin3e20_zone lin3e331_unit lin3e35_kap lin3e707_cost lin3e707_token lin3e707_train lin3e709_body lin3e709_render lin3e709_stage lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e93_sweep lin3f10_body lin3xs6_z_f10_body lin3f10_cycle lin3xs6_z_f10_cycle lin3f10_guard lin3xs6_z_f10_guard lin3f10_stage lin3xs6_z_f10_stage lin3f13_dead lin3xs6_z_f13_dead lin3h96_walk lin3xs6_z_h96_walk lin3i03_meter lin3v21_tight.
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
From L3 Require Import lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3f10_guard lin3xs6_z_f10_guard lin3f10_body lin3xs6_z_f10_body lin3f10_stage lin3xs6_z_f10_stage lin3f10_cycle lin3xs6_z_f10_cycle lin3f13_dead lin3xs6_z_f13_dead lin3h96_walk lin3xs6_z_h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3v21_walk.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem series_walkT r k G n t u os :
 rOK r -> 3<=k -> seriesT k G n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+2<=lin3e707_train.ceiling k+t ->
 phase_r r k f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepM s obj len d /\ phase_r r k b w d /\
  w+2+t=q+u*(PK k+3)+n /\
  (forall R,den (runsL k os R) 0inf=obj (Dd *> [S0]^^(N.to_nat G) *> den R 0inf)).
Proof.
 intros R0 K H. induction H as [m p tt M N Pp Bt | t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *.
   assert (J:forall j h,j<>KV -> snugR r k j h q 2 s ->
     exists d,vtrain s (fast_lean p (PK k-p-1) tt++dtsN p)=Some d /\ snugR r k j h (q+PK k+1) 2 d).
   { intros j h Jv Fj. exact (lean_read_r r k p tt j h q s R0 K Jv Q ltac:(lia) Pp Bt Fj). }
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   assert (X:exists d,vtrain s (fast_lean p (PK k-p-1) tt++dtsN p)=Some d /\ phase_r r k f (q+PK k+1) d).
   { destruct f;cbn [phase_r] in *;apply J;[discriminate|exact F|discriminate|exact F]. }
   destruct X as (d & V & A).
   exists d,(q+PK k+1). do 2 eexists. split;[exact (trainM_ok _ _ _ V)|].
   split;[exact A|]. split;[lia|].
   pose proof (proj1 (large_scale k K)) as U0.
   intro R. cbn [runsL trailRuns]. unfold leanRuns.
   rewrite trailRuns_den,trRuns_den,endRuns_den.
   rewrite lean_fast,markers,map_app,lin3d31_child.trainR_app,dts_train by lia. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (seriesT_bound _ _ _ _ _ _ H) as (Bd & U1).
   destruct (whole_read_r r k t m o f q s R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+2+(t-m)) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & obj & len & L & Uu & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepM_trans _ _ _ _ _ _ _ (wordM_law _ _ _ _ E)
    (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V) L)) as P.
   exists e,w. do 2 eexists. split;[exact P|].
   split;[exact Uu|]. split;[unfold q1 in I;lia|].
   intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
Lemma rejoin_two r X h q s g :
 (1<=r)%Z -> (64<=X)%Z -> (BQ q<=X)%Z -> 2<=q ->
 margin r X KV h q 2 s -> (BQ q<=Z.of_N g)%Z -> (Z.of_N g+17<=224*X)%Z ->
 exists d,vmk s g=Some d /\ margin r X KE h q (rN g) d.
Proof.
 intros R Y D Q F A B.
 destruct (bounds _ _ _ _ _ _ _ R Y D F) as (m & M & H & C).
 destruct F as (F & _). destruct s as [[[j hd] p] I].
 pose proof F as (-> & _ & -> & E).
 assert (J:bres I=2) by (unfold bokP in E;lia).
 destruct (vmk_mgR KV hd q I g m ltac:(lia) M H
     ltac:(rewrite J;change (BQ q<=Z.of_N g)%Z;lia)) as (d & X0 & V & W).
 exists d. split;[exact X0|]. split.
 - eapply vmk_sk;[exact X0|exact F|]. reflexivity.
 - eexists. split;[exact V|]. rewrite J in W |- *.
   change (2*zl d=2*zl (KV,hd,q,I))%Z in W.
   change (lin3xs6_rel.dn r*zl (KV,hd,q,I)<=lin3xs6_rel.nu r*(m-256*X))%Z in C.
   change (lin3xs6_rel.dn r*zl d<=lin3xs6_rel.nu r*(m-Z.of_N g-17-32*X))%Z.
   lin3xs6_rel.resc.
Qed.
Theorem dead_liftV r k q g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> q+PK k+1<=lin3e707_train.ceiling k ->
 (64<=Y)%Z -> (lin3xs6_rel.liftR r (Y) (q+(PK k-1))) ->
 (BQ (q+(PK k-1))<=Z.of_N g<=64*Y)%Z -> snugR r k KV 1 q 2 s ->
 exists d,vobj s (view k (OFull (g,[])))=Some d /\
 deadR (r+1) Y false (q+PK k+2) (rN g) d.
Proof.
 intros R0 R1 K Q C Y0 Lf (Lo & Hi) F.
 destruct (large_scale k K) as (P & A & B).
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 assert (Ex:exists x,PK k=S (S x)) by (exists (2*P0K k);unfold PK;lia).
 destruct Ex as (x & Ex).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as Sc.
 pose proof (inner_gap k (S x) ltac:(lia)) as (G1 & G2).
 replace (PK k-1) with (S x) in * by lia.
 unfold view. cbn [vobj core lastG].
 replace (dtsN (PK k)) with (dtsN (S (S x))) by (rewrite Ex;reflexivity).
 change (dtsN (S (S x))) with ((6*LpF (S x))%N::dtsN (S x)). cbn [vtrain].
 destruct (rejoin_two r (p4 (PK k)) 1 q s _ ltac:(unfold rOK in R0;lia) ltac:(lia) ltac:(lia) ltac:(lia)
   F ltac:(exact (Z.le_trans _ _ _ Sc G1)) ltac:(lia)) as (a & E & Fa).
 rewrite E.
 assert (R2:rN (6*LpF (S x))=2) by apply lin3e111_int.six_res.
 rewrite R2 in Fa.
 destruct (units_any r k KE 1 q 2 a (S x) R0 K ltac:(discriminate) ltac:(lia) Q ltac:(left;reflexivity) Fa)
   as (c & Ec & Gc).
 rewrite Ec. unfold deadR.
 pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf Gc) as G3.
 replace (q+PK k+2) with (3+(q+S x)) by lia.
 apply (end_r (r+1)%Z) with (k:=KE) (h:=1) (q:=q+S x);try assumption;try discriminate;try lia;reflexivity.
Qed.
