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
(* lin3xt6_route: THE ROUTE INTERFACE.  A route, as far as the last turn's pass through the trail is concerned, is four numbers and one lemma:
     rt_r  the residue bound of the register,  rt_x  its head digit (1 pinch, fold, line; 0 child),  rt_f  the side it starts on (true: KE, false: K1),  rt_w  its size when it reaches the trail;
     rt_open  from the finished trail to that register: whatever the register then does (StepB, any exit Q) is a pass of the route (rt_land).
   o = the origin of the pairs: false on pinch, fold, child; true on the line.  Instances: route_pinch (2 mod 4), route_fold (3 mod 4), route_child (0 mod 4), route_line (1 mod 4); fold and line are ONE proof (route_even). *)
Definition landing : Type := N -> nat -> nat -> nat -> N -> list run -> (sst->Prop) -> list run -> Prop.
Record Route (o:bool) (n:nat) : Type := mkRoute {
 rt_r : Z; rt_x : nat; rt_f : bool; rt_w : nat;
 rt_land : landing;
 rt_bit : rt_x<=1 /\ (rt_x=0 -> rt_f=false);
 rt_res : rOK rt_r /\ rOK (rt_r+1);
 rt_size : 64<=rt_w<=3*PK (level n)+20;
 rt_tag : lin3h94_tail.tailSeedO o (S n)<=7;
 rt_open : let k:=level n in let m:=S n in forall Fb h a t g R (Q:sst->Prop) Rr,
  4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
  (forall d0,phaseX rt_r k rt_x rt_f rt_w d0 -> exists obj len e,StepB d0 obj len e /\ Q e /\ den (lin3h94_fold.rearRunsO o n h a t g R) 0inf=obj (den Rr 0inf)) ->
  rt_land Fb h a t g R Q Rr }.
Arguments rt_r {o n}. Arguments rt_x {o n}. Arguments rt_f {o n}. Arguments rt_w {o n}. Arguments rt_land {o n}.
Arguments rt_bit {o n}. Arguments rt_res {o n}. Arguments rt_size {o n}. Arguments rt_tag {o n}. Arguments rt_open {o n}.
(* what a pass is: with the machine and the meter (pinch, fold, line) ... *)
Definition metLand (o:bool) n (M:N->Z) : landing := fun Fb h a t g R Q Rr =>
 forall src,lin3h94_tail.tailAtO o n (Lres (S n) Fb) h a t g R src -> exists dst,src -[tm]->+ dst /\ metAt (M Fb) (S n) Q (den Rr) dst.
(* ... and on the child: the register alone, from the child's start (the machine's run is put in front by the site law, lin3f02_last.tail_child) *)
Definition kidLand n : landing := fun Fb h a t g R Q Rr => let k:=level n in let m:=S n in
 exists e obj len,lin3f79_base.StepOKL (lin3e112_join.scE m Fb) obj len e /\ Q e /\
  lin3e706_join.incoming m (tailSeed m+1) (trlG k g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) 0inf=obj (den Rr 0inf).
(* the meters are notations, not constants: a constant here makes Qed unfold the meter itself (minutes) *)
Notation wP n := (fun Fb:N=>lin3i08_pass.startMeter (S n) Fb).
Notation wF n := (fun Fb:N=>lin3e395_band.initial_width (S n) Fb).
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
Theorem open_even o n : let k:=level n in let m:=S n in Nat.even m=true -> lin3h94_tail.leftCountO o m=1 -> forall Fb h a t g R (Q:sst->Prop) Rr,
  4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
  (forall d0,phaseX 8 k 1 false (PK k+7) d0 -> exists obj len e,StepB d0 obj len e /\ Q e /\ den (lin3h94_fold.rearRunsO o n h a t g R) 0inf=obj (den Rr 0inf)) ->
  metLand o n (wF n) Fb h a t g R Q Rr.
Proof.
 intros k m Ev One Fb h a t g R Q Rr A4 Xa N Go src Start.
 destruct (lin3i03_fold.met_final_foldO o n Fb h a t g R src Ev One Xa N Start) as (c2 & R2 & F).
 destruct (lin3i03_lead.met_pass_frontO o n Fb h a t g R c2 Ev One F) as (mid & R3 & Fr).
 assert (St:forall s0,lin3i03_lead.frontP m Fb s0 -> exists ob len e,StepM s0 ob len e /\ Q e /\ den (lin3h94_fold.rearRunsO o n h a t g R) 0inf=ob (den Rr 0inf)).
 { intros s0 [_ D0]. destruct (Go s0) as (obj & len & e & (Step & _) & Qe & Eq);[exact (snug_r _ _ _ _ _ _ D0)|]. exists obj,len,e. exact (conj Step (conj Qe Eq)). }
 destruct (met_step _ m (lin3i03_lead.frontP m Fb) Q _ (den Rr) mid St Fr) as (dst & R4 & Md).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|exact Md].
Qed.
Theorem open_child n : let k:=level n in let m:=S n in 7<=k -> Nat.even m=false -> leftCount m=1 -> forall Fb h a t g R (Q:sst->Prop) Rr,
  4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
  (forall d0,phaseX 17 k 0 false (PK k+4) d0 -> exists obj len e,StepB d0 obj len e /\ Q e /\ den (lin3h94_fold.rearRunsO false n h a t g R) 0inf=obj (den Rr 0inf)) ->
  kidLand n Fb h a t g R Q Rr.
Proof.
 intros k m K7 Ev Lc Fb h a t g R Q Rr A4 Xa N Go. unfold kidLand. cbv zeta. fold k m.
 destruct (lin3f10_entry.child_entry m Fb ltac:(unfold m,k,level in *;lia) Ev Lc) as (d0 & P0 & D0).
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
(* THE FOUR INSTANCES *)
Definition route_odd n (Ev:Nat.even (S n)=false) (Two:leftCount (S n)=2) : Route false n.
Proof.
 assert (K:3<=level n) by (unfold level;lia).
 refine (mkRoute false n 8 1 true (sweep_size (S n)+PK (level n)+7) (metLand false n (wP n)) _ _ _ _ (open_pinch n Ev Two)).
 - split;[lia|discriminate].
 - unfold rOK;lia.
 - pose proof (pinch_size (S n)) as Sz. change (S (S n)+2) with (level n) in Sz. assert (PKe:PK (level n)=2*P0K (level n)+2) by reflexivity. destruct (large_scale (level n) ltac:(lia)) as (Big & _). lia.
 - change (tailSeed (S n)<=7). unfold tailSeed. rewrite Ev,Two. clear. lia.
Defined.
Definition route_even o n (Ev:Nat.even (S n)=true) (One:lin3h94_tail.leftCountO o (S n)=1) : Route o n.
Proof.
 assert (K:3<=level n) by (unfold level;lia).
 refine (mkRoute o n 8 1 false (PK (level n)+7) (metLand o n (wF n)) _ _ _ _ (open_even o n Ev One)).
 - split;[lia|discriminate].
 - unfold rOK;lia.
 - destruct (large_scale (level n) ltac:(lia)) as (Big & _). assert (PKe:PK (level n)=2*P0K (level n)+2) by reflexivity. lia.
 - unfold lin3h94_tail.tailSeedO. rewrite Ev,One. clear. lia.
Defined.
Definition route_pinch n (M:level n mod 4=2) : Route false n :=
 route_odd n (proj1 (lin3i05_law.two_left n M)) (proj2 (lin3i05_law.two_left n M)).
Definition route_fold n (M:level n mod 4=3) : Route false n :=
 route_even false n (proj1 (lin3i16_three.three_left n M)) (proj2 (lin3i16_three.three_left n M)).
Definition route_line n (M:level n mod 4=1) : Route true n :=
 route_even true n (proj1 (lin3v20_room.left_irr n M)) (proj2 (lin3v20_room.left_irr n M)).
Definition route_kid n (K:7<=level n) (Ev:Nat.even (S n)=false) (Lc:leftCount (S n)=1) : Route false n.
Proof.
 refine (mkRoute false n 17 0 false (PK (level n)+4) (kidLand n) _ _ _ _ (open_child n K Ev Lc)).
 - split;[lia|reflexivity].
 - unfold rOK;lia.
 - destruct (large_scale (level n) ltac:(lia)) as (Big & _). assert (PKe:PK (level n)=2*P0K (level n)+2) by reflexivity. lia.
 - change (tailSeed (S n)<=7). unfold tailSeed. rewrite Ev,Lc. clear. lia.
Defined.
Definition route_child n (K:7<=level n) (M:level n mod 4=0) : Route false n :=
 route_kid n K (proj1 (lin3f02_site.four_single n M)) (proj2 (lin3f02_site.four_single n M)).
