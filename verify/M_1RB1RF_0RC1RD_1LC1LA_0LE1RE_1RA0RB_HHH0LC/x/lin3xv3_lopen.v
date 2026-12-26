From BusyCoq Require BB62 Helper TM.
From L3 Require lin3v21_three.
From L3 Require lin3e105_skel lin3e111_marg lin3e17_law lin3e51_sweepv lin3e714_train lin3e757_bound lin3i08_pass lin3v09_head lin3v09_site lin3v16_word.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d28_dd lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e223_place lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e92_crossz lin3e96_ind lin3e224_class lin3e787_stop lin3f01_tight lin3f01_trail lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
From L3 Require Import lin3e478_moves lin3e331_unit lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk.
Local Open Scope nat_scope.
Local Transparent lin3f01_trail.headFits.
From L3 Require lin3i05_law lin3i16_three lin3e112_join lin3e224_class lin3xt6_core lin3f79_base lin3f10_entry lin3f02_site lin3f11_child lin3e706_single lin3e706_join lin3e395_band lin3e368_origin lin3h94_tail lin3h94_fold lin3i03_fold lin3i03_lead lin3v20_room.
From L3 Require Import lin3xt6_core.
Local Open Scope nat_scope.
From L3 Require Import lin3e452_place lin3e453_spec lin3e453_join lin3e455_front lin3e477_index lin3e477_pair lin3e706_shape lin3i05_pinch.
From L3 Require lin3xt6_route lin3xe0_read lin3e760_fold lin3e451_pairs.
Local Open Scope nat_scope.
(* lin3xv3_lopen (by hand): THE OPENINGS OF PINCH AND FOLD FOR A TRAIL WITH ANY OBJECTS (a late head is no trail object: lin3xt6_route.rt_open is stated on tailAtO and does not take it).
   pinch_open_any: lin3i05_pinch.pair_pinch + lin3xt6_route.open_pinch with the objects and the right side as variables, closing gap 6 L_P.
   fold_open_any: lin3xe0_read.met_final_late + met_front_late.  Child and line: not written (child: x = 0, StepOKL; line: origin true). *)
Theorem pinch_open_any n Fb h a objs R (Q:sst->Prop) Rr : let k:=level n in let m:=S n in
 Nat.even m=false -> leftCount m=2 -> 4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 (forall d0,phaseX 8 k 1 true (sweep_size m+PK k+7) d0 -> exists obj len e,StepM d0 obj len e /\ Q e /\ den (runsL k objs R) 0inf=obj (den Rr 0inf)) ->
 forall src,TrL k (a+2*turnsLeft m h) (tailSeed m+1) (L6K k) objs R (lin3e451_pairs.residual k (a+2*turnsLeft m h) (leftCount m) (Lres m Fb)) src ->
 exists dst,src -[tm]->+ dst /\ metAt (lin3i08_pass.startMeter m Fb) m Q (den Rr) dst.
Proof.
 intros k m Ev Two A4 Xa N Go src Start.
 destruct (pair_index n h a A4 Xa N Two) as (Ea & N5 & Li). fold m k in Ea,N5,Li.
 rewrite Ea,Two in Start. unfold tailSeed in Start. rewrite Ev,Two in Start.
 change (2*2-1+1) with 4 in Start.
 pose proof (last_pair_split m false) as (Z & _). cbv zeta in Z. rewrite Ev in Z.
 replace (m+3) with k in Z by (unfold k,level,m;lia). rewrite <-Li in Z.
 destruct (zero_to_pinch m Fb (nnL m-1) 4 (L6K k) (runsL k objs R) src
   ltac:(lia) ltac:(lia)) as (mid0 & P0 & TZ).
 - unfold expOK. lia.
 - replace (nnL m-1-2) with (nnL m-3) by lia. exact Z.
 - exact Start.
 - assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ev;reflexivity).
   destruct (sweep_zero m Fb (nnL m-1) 4 _ _ mid0 O TZ) as (gz & Gz & Sw).
   replace (nnL m-1-2) with (nnL m-3) in Gz,Sw by lia. change (S m+2) with k in Gz,Sw.
   pose proof (residue_one m Fb) as Res.
   assert (K:3<=k) by (unfold k,level;lia).
   destruct Sw as (W0 & G0 & n0 & Rp0 & Span & Run0).
   rewrite Li in Gz.
   pose proof (gap_broad m gz Ev) as Gb. cbv zeta in Gb.
   replace (m+3) with k in Gb by (unfold m,k,level;lia). specialize (Gb Gz).
   destruct (pair_cap m Ev Two) as (X5 & T5). change (S m+2) with k in X5,T5.
   set (i:=i0K k+(nnL m-3)) in *.
   assert (R8:rOK 8) by (unfold rOK;lia).
   pose proof (snugR_mono 5 8 k KV 1 _ 1 _ ltac:(lia) (swept_start m Fb O Res)) as D0.
   pose proof (pinch_size m) as Sz. change (S m+2) with k in Sz.
   set (q0:=sweep_size m) in *.
   destruct (large_scale k K) as (Big & B1 & B2).
   assert (PKe:PK k=2*P0K k+2) by reflexivity.
   assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
   { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
   destruct (first_unit 8 k q0 (sweptC m Fb) (N.of_nat gz) R8 K ltac:(lia) ltac:(lia) D0 Gb) as (d1 & E1 & F1).
   destruct (marks_read 8 k i (q0+PK k+2) _ d1 R8 K X5 T5 ltac:(lia) ltac:(lia) F1) as (d2 & V2 & F2).
   destruct (Go d2) as (obj & len & e & Step & Qe & Eq).
   { cbn [phaseX]. replace (q0+PK k+7) with (q0+PK k+2+5) by lia. exact F2. }
   pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E1:StepM _ (lin3e51_sweepv.objsV [lastA k gz]) _ _)
     (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V2) Step)) as [Run Cost].
   destruct (Run _ _ Rp0 (Lpin m) n0 (den Rr 0inf)) as (W' & G' & t' & Rp' & X & EqM).
   cbv beta in X.
   rewrite <-!markers,<-Eq in X.
   rewrite <-(read_full k i 4 (L6K k) _ K X5),<-as_A in X.
   exists (cfgS e W' (Lpin m) t' ([S0]^^(N.to_nat G') *> den Rr 0inf)).
   split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
   exists e,W',G',t'. split;[exact Qe|]. split;[exact Rp'|]. split;[reflexivity|].
   refine (meter_move _ _ _ _ _ _ _ _ _ _ _ (Cost (ex_intro _ W0 (ex_intro _ G0 Rp0))) EqM).
   unfold meter,lin3e757_bound.span,lin3i08_pass.startMeter,m. unfold m in Span. rewrite Span. lia.
Qed.
Theorem fold_open_any n Fb h a objs R (Q:sst->Prop) Rr : let k:=level n in let m:=S n in
 Nat.even m=true -> leftCount m=1 -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 (forall d0,phaseX 8 k 1 false (PK k+7) d0 -> exists obj len e,StepM d0 obj len e /\ Q e /\ den (runsL k objs R) 0inf=obj (den Rr 0inf)) ->
 forall src,TrL k (a+2*turnsLeft m h) (tailSeed m+1) (L6K k) objs R (lin3e451_pairs.residual k (a+2*turnsLeft m h) (leftCount m) (Lres m Fb)) src ->
 exists dst,src -[tm]->+ dst /\ metAt (lin3e395_band.initial_width m Fb) m Q (den Rr) dst.
Proof.
 intros k m Ev One Xa N Go src Start.
 destruct (lin3xe0_read.met_final_late n Fb h a objs R src Ev One Xa N Start) as (c2 & R2 & F).
 destruct (lin3xe0_read.met_front_late n Fb _ c2 Ev One F) as (mid & R3 & Fr).
 assert (St:forall s0,lin3i03_lead.frontP m Fb s0 -> exists ob len e,StepM s0 ob len e /\ Q e /\ den (runsL k objs R) 0inf=ob (den Rr 0inf)).
 { intros s0 [_ D0]. destruct (Go s0) as (obj & len & e & Step & Qe & Eq);[exact (snug_r _ _ _ _ _ _ D0)|]. exists obj,len,e. exact (conj Step (conj Qe Eq)). }
 destruct (met_step _ m (lin3i03_lead.frontP m Fb) Q _ (den Rr) mid St Fr) as (dst & R4 & Md).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
