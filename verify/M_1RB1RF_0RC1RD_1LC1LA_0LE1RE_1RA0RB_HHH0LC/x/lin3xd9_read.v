From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e134_tok lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e223_token lin3e224_class lin3e227_relay lin3e35_kap lin3e368_origin lin3e395_band lin3e699_guard lin3e699_pin lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e787_stop lin3e83_law lin3e91_chain lin3f01_enter lin3f01_guard lin3f01_site lin3f02_child lin3f27_link lin3h05_origin lin3h94_fold lin3h94_tail lin3h96_gap lin3h97_link lin3i03_fold lin3i03_front lin3i03_lead lin3i03_meter lin3i08_root lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e712_rest lin3e134_tok lin3e137_cnt lin3e223_token lin3e223_cycle lin3e223_place lin3e221_blocks lin3e368_origin lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e224_class lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3f01_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits measured.
From L3 Require Import lin3e705_end lin3f01_site lin3f01_guard lin3f02_child lin3e707_token lin3e714_train lin3e715_saved lin3e699_guard lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require Import lin3e20_zone lin3e223_place lin3e705_end lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3e712_rest lin3e714_train lin3e715_saved lin3f02_child lin3i03_meter lin3i03_front lin3i08_root lin3i03_fold lin3i03_lead lin3h05_origin lin3h94_tail lin3h94_fold.
Local Open Scope nat_scope.
From L3 Require lin3e92_inv lin3h96_series lin3w24_room lin3e36_res lin3e79_pop lin3e451_pairs lin3e330_five lin3e760_fold lin3e332_append lin3h94_lead lin3e758_meter lin3e51_sweepv lin3e20_den lin3e707_train lin3e707_cost lin3f14_child lin3h96_gap lin3i16_three.
From L3 Require Import lin3e36_res lin3e108_l1s lin3e96_ind lin3e331_unit lin3e707_train lin3e707_cost lin3f10_guard lin3f10_stage lin3e709_walk lin3h96_walk lin3e93_sweep lin3e37_lean lin3e17_val lin3f14_child lin3e707_start lin3e111_marg.
From L3 Require Import lin3e216_room lin3e105_skel lin3e714_reserve lin3e0_fastphi lin3b1_jump.
Local Open Scope nat_scope.
From L3 Require Import lin3e709_render lin3e709_stage lin3e108_l1 lin3v21_tight lin3f10_body lin3f10_cycle lin3e709_body lin3v21_walk lin3f10_train.
From L3 Require Import lin3e126_foldz lin3v07_marg lin3v07_zero lin3e51_wakef lin3e17_law lin3e213_train lin3i39_walk lin3e17_ret lin3m2_ahalf.
From L3 Require lin3e774_residue lin3e77_real.
From L3 Require Import lin3xd9_head lin3xd9_merge lin3xd9_step lin3xd9_band lin3xd9_tail lin3xd9_site.
Local Open Scope nat_scope.
(* lin3xd9_read: FROM THE TAIL OF A FULL-MERGE CrossTwo STOP TO THE FRONT K1 0 OF SIZE qeCrossF + [u even] (fold, metered). *)
Theorem met_final_merged n Fb h a (objs:list obL) R c :
 let m:=S n in let k:=level n in
 Nat.even m=true -> leftCount m=1 ->
 firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 TrL k (a+2*turnsLeft m h) (tailSeed m+1) (L6K k) objs R (lin3e451_pairs.residual k (a+2*turnsLeft m h) (leftCount m) (Lres m Fb)) c ->
 exists dst,c -[tm]->+ dst /\ lin3e760_fold.metFold m Fb (tailSeed m+1) (L6K k) (runsL k objs R) dst.
Proof.
 intros m k E One I N Start.
 pose proof (terminal_indexO false n h a I N One) as Z.
 pose proof (final_expO false m E One) as Exp. cbv zeta in Exp.
 fold m in Z. change (turnsLeftO false m h) with (turnsLeft m h) in Z. fold k m in Start. rewrite Z,One in Start.
 unfold lin3e451_pairs.residual in Start. cbn [seq map] in Start.
 rewrite (proj1 (lin3e79_pop.chk_shift k (nnL m) ltac:(unfold k,level;lia))) in Start.
 pose proof (lin3e330_five.retain_single m Fb (tailSeed m+1) (L6K k) (runsL k objs R) c E ltac:(lia) Start) as H.
 exact (lin3e760_fold.met_singleton_fold m Fb (tailSeed m+1) _ _ _ E Exp H).
Qed.
Theorem met_front_merged n Fb Rr src :
 let m:=S n in let k:=level n in
 Nat.even m=true -> leftCount m=1 ->
 lin3e760_fold.metFold m Fb (tailSeed m+1) (L6K k) Rr src ->
 exists dst,src -[tm]->* dst /\ frontM (lin3e395_band.initial_width m Fb) m Fb Rr dst.
Proof.
 intros m k E L F.
 unfold tailSeed in F. rewrite E,L in F.
 destruct F as (W & u0 & A & -> & Mt).
 destruct (lin3h94_lead.lead_passO false m Fb E L) as (d & P & D).
 destruct (trainM_ok _ _ _ P) as [H Cost].
 destruct (H _ _ A (Lpin m) u0 (den Rr 0inf)) as (W' & G' & u & V & Y & Eq).
 unfold front in Y. rewrite <- markers in Y.
 eexists. split;[exact Y|].
 exists d,W',G',u. split;[exact (conj P D)|]. split;[exact V|]. split;[reflexivity|].
 exact (lin3e758_meter.meter_move _ _ _ _ _ _ _ _ _ _ Mt (Cost (ex_intro _ W (ex_intro _ _ A))) Eq).
Qed.

Lemma seriesM_bound k n t u os : seriesM k n t u os -> t<=n /\ 1<=u.
Proof. induction 1;lia. Qed.

(* the ordinary units behind a merged head, then any marker train gs read by the base at a size >= L *)
Theorem series_walkM r k n t u os gs W L (Qb:bool->nat->sst->Prop) :
 rOK r -> 3<=k -> seriesM k n t u os ->
 (forall f q s,64<=q -> L<=q -> q+PK k+5<=lin3e707_train.ceiling k -> phase_r r k f q s -> exists d,vtrain s gs=Some d /\ Qb f q d) ->
 forall f q s,64<=q -> L+PK k+3+t<=q+u*(PK k+3)+n -> q+u*(PK k+3)+n+2<=lin3e707_train.ceiling k+t ->
 phase_r r k f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepM s obj len d /\ Qb b w d /\
  w+PK k+3+t=q+u*(PK k+3)+n /\
  den (runsL k os (trailRuns gs W)) 0inf=obj (den W 0inf).
Proof.
 intros R0 K H Base. induction H as [N|t u os m o H IH M N D];intros f q s Q Lq C F b.
 - rewrite Nat.mul_1_l in Lq,C |- *.
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   destruct (Base f q s Q ltac:(lia) ltac:(lia) F) as (d & V & A).
   exists d,q. do 2 eexists. split;[exact (trainM_ok _ _ _ V)|].
   split;[exact A|]. split;[lia|]. cbn [runsL]. rewrite trailRuns_den,markers. reflexivity.
 - rewrite Nat.mul_succ_l in Lq,C |- *.
   destruct (seriesM_bound _ _ _ _ _ H) as (Bd & U1).
   destruct (whole_read_r r k t m o f q s R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+2+(t-m)) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & obj & len & Lw & Uu & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepM_trans _ _ _ _ _ _ _ (wordM_law _ _ _ _ E)
    (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V) Lw)) as P.
   exists e,w. do 2 eexists. split;[exact P|].
   split;[exact Uu|]. split;[unfold q1 in I;lia|].
   rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
Definition mergedSize k u nt := 2*PK k+6+u*(PK k+3)+nt+(if Nat.even u then 1 else 0).
Lemma merged_den k t x w O : let rest:=Z.to_nat (Z.of_nat w-4-mergePaid k x) in
 exists W,mergedR k t x (N.of_nat w) O=trailRuns [(Z.to_N t-2)%N;(Z.to_N (mergeStart k x)-2)%N] W /\
  den W 0inf=fzB (2*PK k+1) ([S0]^^(N.to_nat (N.of_nat rest)) *> den O 0inf).
Proof.
 intro rest. eexists. split;[reflexivity|].
 rewrite lin3e17_ret.sRuns_den,lin3d40_bridge.den_cons1. replace (2*PK k+2) with (S (2*PK k+1)) by lia.
 rewrite lin3e77_real.WOv_fzB by lia. unfold rest. rewrite Nat2N.id,nat_N_Z,Z_N_nat. reflexivity.
Qed.
Theorem merged_trail n Fb nt u os t x w O :
 let k:=level n in let m:=S n in
 7<=k -> Nat.even m=true -> leftCount m=1 ->
 seriesM k nt (tailSeed m+1) u os -> 7<=u<=P0K k -> nt<=P0K k ->
 mergedPrice k t x w ->
 forall d0,frontP m Fb d0 ->
 exists obj len e,StepM d0 obj len e /\
  margin 9 (p4 (upperP k)) K1 0 (mergedSize k u nt) 3 e /\
  den (runsL k os (mergedR k t x (N.of_nat w) O)) 0inf=obj (den O 0inf).
Proof.
 intros k m K7 Ev Lc Ser (U7 & Ub) Tb Pr d0 [P D0].
 change (S m+2) with k in D0.
 assert (K:3<=k) by lia.
 assert (Ts:tailSeed m=2) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser.
 destruct (merged_den k t x w O) as (W & -> & DW).
 unfold mergedPrice in Pr. cbv zeta in Pr. destruct Pr as ((A1 & A2) & (B1 & B2) & B4 & _ & _ & Bc & (C1 & C2) & Rc & Zc & (E1 & E2) & Re).
 set (rest:=Z.to_nat (Z.of_nat w-4-mergePaid k x)) in *. set (cr:=N.of_nat rest) in *.
 set (p:=2*PK k+1) in *.
 destruct (large_scale k K) as (Big & L1 & L2).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Mu4:7*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U7).
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z) by (apply compare_p4;lia).
 set (Y:=p4 (upperP k)) in *.
 assert (X0:(0<=p4 (PK k))%Z) by lia. assert (R81:(1<=8)%Z) by lia.
 set (g1:=(Z.to_N t-2)%N) in *. set (g2:=(Z.to_N (mergeStart k x)-2)%N) in *.
 assert (G1:Z.of_N g1=(t-2)%Z) by (unfold g1;lia).
 assert (G2:Z.of_N g2=(mergeStart k x-2)%Z) by (unfold g2;lia).
 assert (Rg:rN g2=0).
 { apply Nat2Z.inj. unfold lin3e105_skel.rN. rewrite N_nat_Z,N2Z.inj_mod,G2. change (Z.of_N 4) with 4%Z.
   pose proof (Z.div_mod (mergeStart k x) 4 ltac:(lia)) as D. rewrite B4 in D.
   replace (mergeStart k x-2)%Z with (mergeStart k x/4*4)%Z by lia. apply Z.mod_mul. lia. }
 set (Qb:=fun (f:bool) q s=>margin 9 Y (if f then KE else K1) (if f then 1 else 0) (q+2) 0 s).
 assert (Base:forall f q s,64<=q -> 5*PK k<=q -> q+PK k+5<=lin3e707_train.ceiling k -> phase_r 8 k f q s -> exists d,vtrain s [g1;g2]=Some d /\ Qb f q d).
 { intros f q s Q Big5 C F.
   assert (Lf:(8*(8+1)*(256*Y)<=2*p4 q)%Z) by (apply (lift_ok 8 (upperP k) q R8);lia).
   assert (Bd:forall y,q<=y<=q+length [g1] -> (BQ y<=p4 (P0K k))%Z).
   { intros y Hy. cbn [length] in Hy. apply small_cost;[lia|]. unfold lin3e707_train.ceiling in C. lia. }
   assert (Fa:Forall (fun g=>(p4 (P0K k)<=Z.of_N g<=64*Y)%Z) ([g1]++[g2])).
   { constructor;[lia|constructor;[lia|constructor]]. }
   unfold Qb. replace (q+2) with (q+length [g1]+1) by (cbn [length];lia).
   destruct f;cbn [phase_r] in F;unfold snugR in F.
   - pose proof (lift_reserve 8 _ Y _ _ _ _ _ R81 X0 (Z.le_trans _ _ _ X0 Up) Lf F) as F1.
     destruct (markers_Y (8+1) Y KE 1 (p4 (P0K k)) [g1] g2 R9 ltac:(lia) ltac:(discriminate) q 2 s Q Bd Fa F1) as (d & V & M).
     exists d. split;[exact V|]. rewrite Rg in M. exact M.
   - pose proof (lift_reserve 8 _ Y _ _ _ _ _ R81 X0 (Z.le_trans _ _ _ X0 Up) Lf F) as F1.
     destruct (markers_Y (8+1) Y K1 0 (p4 (P0K k)) [g1] g2 R9 ltac:(lia) ltac:(discriminate) q 2 s Q Bd Fa F1) as (d & V & M).
     exists d. split;[exact V|]. rewrite Rg in M. exact M. }
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 destruct (series_walkM 8 k nt _ u os [g1;g2] W (5*PK k) Qb R8 K Ser Base false (PK k+7) d0 ltac:(lia) ltac:(lia) ltac:(lia) D1)
  as (e1 & w1 & obj & len & Step & Me & I & Eq).
 change (lastSide false u) with (Nat.even u) in Me. unfold Qb in Me. clear Base Qb.
 set (qe:=w1+2) in *.
 assert (Qe:qe=u*(PK k+3)+nt+3) by (unfold qe;lia).
 assert (Lim:qe+p+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. nia. }
 assert (Qc:qe+p+1<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. lia. }
 pose proof (small_cost (P0K k) qe ltac:(lia) ltac:(lia)) as V0.
 pose proof (small_cost (P0K k) (qe+p) ltac:(lia) ltac:(lia)) as V1.
 pose proof (small_cost (P0K k) (qe+p+1) ltac:(lia) ltac:(lia)) as V2.
 assert (Fin:exists o2 l2 e,StepM e1 o2 l2 e /\ margin 9 Y K1 0 (mergedSize k u nt) 3 e /\
   (forall r,o2 r=fzB p ([S0]^^(N.to_nat cr) *> r))).
 { unfold mergedSize. destruct (Nat.even u);cbv iota in Me.
   - pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
     pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
     pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu. fold Y in Cu.
     destruct (zero_word 9 (upperP k) p qe e1 cr
       ltac:(unfold rOK;lia) ltac:(lia) ltac:(unfold p;lia) ltac:(lia) Lim
       ltac:(lia) ltac:(fold Y;lia) Zc ltac:(fold Y;lia) Me) as (e & E & Mf).
     do 2 eexists. exists e. split;[exact (zero_motion _ _ _ _ E)|]. split;[|intro r;reflexivity].
     rewrite Re in Mf. replace (2*PK k+6+u*(PK k+3)+nt+1) with (qe+p+3) by (unfold p;lia). exact Mf.
   - pose proof (LpN_Z (p-1)) as Lz. rewrite <-p4_eq,fourS in Lz.
     pose proof (compare_p4 (P0K k) (p-1) ltac:(unfold p;lia)) as Cp.
     pose proof (compare_p4 (p-1) (upperP k) ltac:(unfold p;lia)) as Cu. fold Y in Cu.
     destruct (short_word 9 (upperP k) p 0 qe 0 e1 cr
       ltac:(unfold rOK;lia) ltac:(lia) ltac:(unfold p;lia) ltac:(lia) Lim
       ltac:(lia) ltac:(fold Y;lia) Bc ltac:(fold Y;lia) ltac:(left;reflexivity) Me) as (e & E & Mf).
     do 2 eexists. exists e. split;[exact (short_motion _ _ _ _ E)|]. split;[|intro r;reflexivity].
     rewrite Rc in Mf. replace (2*PK k+6+u*(PK k+3)+nt+0) with (qe+p+2) by (unfold p;lia). exact Mf. }
 destruct Fin as (o2 & l2 & e & S2 & Mf & Eo).
 do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ Step S2)|]. split;[exact Mf|].
 rewrite Eq,DW. cbv beta. rewrite Eo. reflexivity.
Qed.
