(* lin3ya8_z_xt6_route: lin3xt6_route over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e51_sweepv lin3e757_bound lin3i08_pass.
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
From L3 Require Import lin3e478_moves lin3e331_unit lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3xs6_z_f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e787_stop lin3e700_space lin3f10_guard lin3xs6_z_f10_guard lin3i05_pinch lin3i05_unit lin3xs6_z_i05_unit lin3i05_res lin3e758_meter lin3xs6_z_e758_meter lin3i03_meter lin3e714_reserve lin3xs6_z_e714_reserve lin3f14_child lin3xs6_z_f14_child lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk lin3xs6_z_v21_walk.
From L3 Require lin3i05_law lin3f79_base lin3xs6_z_f10_entry lin3e706_single lin3e706_join lin3h94_fold.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core.
From L3 Require Import lin3xt6_route lin3ya3_z_xt6_route.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
Local Open Scope nat_scope.
Local Transparent lin3f01_trail.headFits.
Local Open Scope nat_scope.
Theorem open_pinch n : let k:=level n in let m:=S n in Nat.even m=false -> leftCount m=2 -> forall Fb h a t g R (Q:sst->Prop) Rr,
  4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
  (forall d0,phaseX 8 k 1 true (sweep_size m+PK k+7) d0 -> exists obj len e,StepB d0 obj len e /\ Q e /\ den (lin3h94_fold.rearRunsO false n h a t g R) 0inf=obj (den Rr 0inf)) ->
  metLand false n (wP n) Fb h a t g R Q Rr.
Proof.
 intros k m Ev Two Fb h a t g R Q Rr A4 Xa N Go src Start.
 pose proof (residue_one m Fb) as Res.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ev;reflexivity).
 destruct (pair_pinch n Fb h a t g R src Ev Two A4 Xa N Start)
   as (mid & gz & P0 & Gz & W0 & G0 & n0 & Rp0 & Span & Run0).
 fold m k in Gz,Run0.
 destruct (pair_index n h a A4 Xa N Two) as (_ & _ & Li). fold m k in Li.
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
 destruct (Go d2) as (obj & len & e & (Step & _) & Qe & Eq).
 { cbn [phaseX]. replace (q0+PK k+7) with (q0+PK k+2+5) by lia. exact F2. }
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E1:StepM _ (lin3e51_sweepv.objsV [lastA k gz]) _ _)
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V2) Step)) as [Run Cost].
 destruct (Run _ _ Rp0 (Lpin m) n0 (den Rr 0inf)) as (W' & G' & t' & Rp' & X & EqM).
 cbv beta in X.
 rewrite <-!markers,<-Eq in X.
 rewrite <-(read_full k i 4 (L6K k) _ K X5),<-as_A in X.
 assert (J:plan k (tailOffset m) (turnsLeft m h-1)<>[]).
 { intro C. apply (f_equal (@length _)) in C. rewrite plan_length in C. discriminate. }
 rewrite (reset_G k _ _ J) in Run0.
 exists (cfgS e W' (Lpin m) t' ([S0]^^(N.to_nat G') *> den Rr 0inf)).
 split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
 exists e,W',G',t'. split;[exact Qe|]. split;[exact Rp'|]. split;[reflexivity|].
 refine (meter_move _ _ _ _ _ _ _ _ _ _ _ (Cost (ex_intro _ W0 (ex_intro _ G0 Rp0))) EqM).
 unfold meter,lin3e757_bound.span,lin3i08_pass.startMeter,m. rewrite Span. lia.
Qed.
Theorem open_child n : let k:=level n in let m:=S n in 7<=k -> Nat.even m=false -> leftCount m=1 -> forall Fb h a t g R (Q:sst->Prop) Rr,
  4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
  (forall d0,phaseX 17 k 0 false (PK k+4) d0 -> exists obj len e,StepB d0 obj len e /\ Q e /\ den (lin3h94_fold.rearRunsO false n h a t g R) 0inf=obj (den Rr 0inf)) ->
  kidLand n Fb h a t g R Q Rr.
Proof.
 intros k m K7 Ev Lc Fb h a t g R Q Rr A4 Xa N Go. unfold kidLand. cbv zeta. fold k m.
 destruct (lin3xs6_z_f10_entry.child_entry m Fb ltac:(unfold m,k,level in *;lia) Ev Lc) as (d0 & P0 & D0).
 change (S m+2) with k in P0,D0.
 destruct (Go d0 D0) as (obj & len & e & (_ & Step) & Qe & Eq).
 exists e. do 2 eexists. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ P0) Step)|]. split;[exact Qe|].
 assert (J:lin3e706_single.finalPlan n h<>[]).
 { unfold lin3e706_single.finalPlan. intro X. apply (f_equal (@length _)) in X. rewrite plan_length in X. discriminate. }
 change (den (lin3e706_single.rearRuns n h a t g R) 0inf=obj (den Rr 0inf)) in Eq.
 assert (Ts:tailSeed m=1) by (unfold tailSeed;rewrite Ev,Lc;reflexivity). rewrite Ts.
 unfold lin3e706_join.incoming. change (S m+2) with k.
 rewrite (reset_G k g _ J). rewrite Eq,!markers. reflexivity.
Qed.
Definition route_odd n (Ev:Nat.even (S n)=false) (Two:leftCount (S n)=2) : Route false n.
Proof.
 assert (K:3<=level n) by (unfold level;lia).
 refine (mkRoute false n 8 1 true (sweep_size (S n)+PK (level n)+7) (metLand false n (wP n)) _ _ _ _ (open_pinch n Ev Two)).
 - split;[lia|discriminate].
 - unfold rOK;lia.
 - pose proof (pinch_size (S n)) as Sz. change (S (S n)+2) with (level n) in Sz. assert (PKe:PK (level n)=2*P0K (level n)+2) by reflexivity. destruct (large_scale (level n) ltac:(lia)) as (Big & _). lia.
 - change (tailSeed (S n)<=7). unfold tailSeed. rewrite Ev,Two. clear. lia.
Defined.
Definition route_pinch n (M:level n mod 4=2) : Route false n :=
 route_odd n (proj1 (lin3i05_law.two_left n M)) (proj2 (lin3i05_law.two_left n M)).
Definition route_kid n (K:7<=level n) (Ev:Nat.even (S n)=false) (Lc:leftCount (S n)=1) : Route false n.
Proof.
 refine (mkRoute false n 17 0 false (PK (level n)+4) (kidLand n) _ _ _ _ (open_child n K Ev Lc)).
 - split;[lia|reflexivity].
 - unfold rOK;lia.
 - destruct (large_scale (level n) ltac:(lia)) as (Big & _). assert (PKe:PK (level n)=2*P0K (level n)+2) by reflexivity. lia.
 - change (tailSeed (S n)<=7). unfold tailSeed. rewrite Ev,Lc. clear. lia.
Defined.
