(* lin3ya3_z_xt6_route: lin3xt6_route over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Helper TM.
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
From L3 Require lin3h94_tail lin3h94_fold lin3i03_fold lin3i03_lead.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core.
From L3 Require Import lin3xt6_route.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
Local Open Scope nat_scope.
Local Transparent lin3f01_trail.headFits.
Local Open Scope nat_scope.
Record Route (o:bool) (n:nat) : Type := mkRoute {
 rt_r : Z; rt_x : nat; rt_f : bool; rt_w : nat;
 rt_land : landing;
 rt_bit : rt_x<=1 /\ (rt_x=0 -> rt_f=false);
 rt_res : rOK rt_r /\ (rOK (rt_r+1) /\ (rt_r<=536870911)%Z);
 rt_size : 64<=rt_w<=3*PK (level n)+20;
 rt_tag : lin3h94_tail.tailSeedO o (S n)<=7;
 rt_open : let k:=level n in let m:=S n in forall Fb h a t g R (Q:sst->Prop) Rr,
  4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
  (forall d0,phaseX rt_r k rt_x rt_f rt_w d0 -> exists obj len e,StepB d0 obj len e /\ Q e /\ den (lin3h94_fold.rearRunsO o n h a t g R) 0inf=obj (den Rr 0inf)) ->
  rt_land Fb h a t g R Q Rr }.
Arguments rt_r {o n}. Arguments rt_x {o n}. Arguments rt_f {o n}. Arguments rt_w {o n}. Arguments rt_land {o n}.
Arguments rt_bit {o n}. Arguments rt_res {o n}. Arguments rt_size {o n}. Arguments rt_tag {o n}. Arguments rt_open {o n}.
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
Definition route_even o n (Ev:Nat.even (S n)=true) (One:lin3h94_tail.leftCountO o (S n)=1) : Route o n.
Proof.
 assert (K:3<=level n) by (unfold level;lia).
 refine (mkRoute o n 8 1 false (PK (level n)+7) (metLand o n (wF n)) _ _ _ _ (open_even o n Ev One)).
 - split;[lia|discriminate].
 - unfold rOK;lia.
 - destruct (large_scale (level n) ltac:(lia)) as (Big & _). assert (PKe:PK (level n)=2*P0K (level n)+2) by reflexivity. lia.
 - unfold lin3h94_tail.tailSeedO. rewrite Ev,One. clear. lia.
Defined.
