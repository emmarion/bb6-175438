From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e101_to_i18_meter e111_conv_to_int e112_to_e216_room e122_to_i44_rear
 e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance
 e221_to_e308_gate e227_to_e373_lift e270_to_e615_leaf e331_to_e709_stage e37_to_e127_toti e445_to_i49_final e450_to_xw2_fold e453_to_e453_pinch
 e456_to_i05_res e478_to_e478_gen e478_to_f03_fits e708_to_v21_tight e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen e89_to_e493_accept
 e89_to_e701_range f01_to_f03_head f01_to_xw2_walk f02_to_f02_last f10_to_f10_stage i38_to_x03_budget.
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e105_skel lin3v09_head lin3h94_tail.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules.
Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e108_l1s lin3e134_tok lin3e35_kap lin3e93_sweep lin3e707_cost lin3e456_mar lin3e705_end.
Import lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind lin3e478_moves lin3e331_unit lin3e93_sweep lin3e707_token lin3e456_mar
 lin3e332_append lin3e705_end lin3f10_guard lin3i05_unit lin3i03_meter lin3xt6_core.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The route interface.  A route, as far as the last turn's pass through the trail is concerned, is four numbers and one lemma:
     rt_r  the residue bound of the register,  rt_x  its head digit (1 pinch, fold, line; 0 child),  rt_f  the side it starts on (true: KE, false: K1),  rt_w  its size when it reaches the trail;
     rt_open  from the finished trail to that register: whatever the register then does (StepM, any exit Q) is a pass of the route (rt_land).
   o = the origin of the pairs: false on pinch, fold, child; true on the line.  Instances: route_odd for the pinch (2 mod 4), route_even for the fold (3 mod 4) and the line (1 mod 4), route_kid for the child (0 mod 4). *)
Definition landing : Type := N -> nat -> nat -> nat -> N -> list run -> (sst->Prop) -> list run -> Prop.
Record Route (o:bool) (n:nat) : Type := mkRoute {
 rt_r : Z; rt_x : nat; rt_f : bool; rt_w : nat;
 rt_land : landing;
 rt_bit : rt_x<=1 /\ (rt_x=0 -> rt_f=false);
 rt_res : rOK rt_r /\ (rOK (rt_r+1) /\ (rt_r<=536870911)%Z);
 rt_size : 64<=rt_w<=3*PK (level n)+20;
 rt_tag : lin3h94_tail.tailSeedO o (S n)<=7;
 rt_open : let k:=level n in let m:=S n in forall Fb h a t g R (Q:sst->Prop) Rr,
  4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
  (forall d0,phaseX rt_r k rt_x rt_f rt_w d0 -> exists obj len e,StepM d0 obj len e /\ Q e /\ den (lin3h94_fold.rearRunsO o n h a t g R) 0inf=obj (den Rr 0inf)) ->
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
(* The meters are notations, not constants: with a constant, Qed would unfold the meter itself, which takes minutes. *)
Notation wP n := (fun Fb:N=>lin3i08_pass.startMeter (S n) Fb).
Notation wF n := (fun Fb:N=>lin3e395_band.initial_width (S n) Fb).
Theorem open_pinch n : let k:=level n in let m:=S n in Nat.even m=false -> leftCount m=2 -> forall Fb h a t g R (Q:sst->Prop) Rr,
  4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
  (forall d0,phaseX 8 k 1 true (sweep_size m+PK k+7) d0 -> exists obj len e,StepM d0 obj len e /\ Q e /\ den (lin3h94_fold.rearRunsO false n h a t g R) 0inf=obj (den Rr 0inf)) ->
  metLand false n (wP n) Fb h a t g R Q Rr.
Proof.
 intros k m Ev Two Fb h a t g R Q Rr A4 Xa N Go src Start.
 destruct (lin3zg_pinch.pinch_start n Fb h a t g R src Ev Two A4 Xa N Start) as (mid & P0 & Mt). fold m k in Mt.
 replace (sweep_size m+PK k+2+5) with (sweep_size m+PK k+7) in Mt by lia.
 refine (let '(ex_intro _ dst (conj Run Md)) := met_step _ _ _ Q _ (den Rr) _ _ Mt in
   ex_intro _ dst (conj (progress_evstep_trans _ _ _ _ P0 Run) Md)).
 intros d F. destruct (Go d F) as (o & l & e & B & E). exists o,l,e. exact (conj B E).
Qed.
Theorem open_child_at n : let k:=level n in let m:=S n in Nat.even m=false -> leftCount m=1 -> forall Fb h a t g R (Q:sst->Prop) Rr,
  4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
  (forall d0,phaseX 17 k 0 false (PK k+4) d0 -> exists obj len e,StepM d0 obj len e /\ Q e /\ den (lin3h94_fold.rearRunsO false n h a t g R) 0inf=obj (den Rr 0inf)) ->
  kidLand n Fb h a t g R Q Rr.
Proof.
 intros k m Ev Lc Fb h a t g R Q Rr A4 Xa N Go. unfold kidLand. cbv zeta. fold k m.
 destruct (lin3f10_entry.child_entry m Fb Ev Lc) as (d0 & P0 & D0).
 change (S m+2) with k in P0,D0.
 destruct (Go d0 D0) as (obj & len & e & Step & Qe & Eq).
 exists e. do 2 eexists. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ P0) Step)|]. split;[exact Qe|].
 assert (J:lin3e706_single.finalPlan n h<>[]).
 { unfold lin3e706_single.finalPlan. intro X. apply (f_equal (@length _)) in X. rewrite plan_length in X. discriminate. }
 change (den (lin3e706_single.rearRuns n h a t g R) 0inf=obj (den Rr 0inf)) in Eq.
 assert (Ts:tailSeed m=1) by (unfold tailSeed;rewrite Ev,Lc;reflexivity). rewrite Ts.
 unfold lin3e706_join.incoming. change (S m+2) with k.
 rewrite (reset_G k g _ J). rewrite Eq,!markers. reflexivity.
Qed.
(* Routes for the pinch, for the fold and line, and for the child. *)
Local Ltac Zify.zify ::= lin3r_rules.zify_std. (* the terms below are transparent and stay as they are *)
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
 refine (mkRoute o n 8 1 false (PK (level n)+7) (metLand o n (wF n)) _ _ _ _
   (fun Fb h a t g R Q Rr _ => lin3x07_ffold.fold_openO o n Ev One Fb h a t g R Q Rr)).
 - split;[lia|discriminate].
 - unfold rOK;lia.
 - destruct (large_scale (level n) ltac:(lia)) as (Big & _). assert (PKe:PK (level n)=2*P0K (level n)+2) by reflexivity. lia.
 - unfold lin3h94_tail.tailSeedO. rewrite Ev,One. clear. lia.
Defined.
Lemma last_kid n (Ev:Nat.even (S n)=false) (Lc:leftCount (S n)=1) : lin3h94_tail.tailSeedO false (S n)<=7.
Proof. change (tailSeed (S n)<=7). unfold tailSeed. rewrite Ev,Lc. clear. lia. Qed.
Definition kid_at n (Ev:Nat.even (S n)=false) (Lc:leftCount (S n)=1) : Route false n.
Proof.
 refine (mkRoute false n 17 0 false (PK (level n)+4) (kidLand n) _ _ _ (last_kid n Ev Lc) (open_child_at n Ev Lc)).
 - split;[lia|reflexivity].
 - unfold rOK;lia.
 - destruct (large_scale (level n) ltac:(unfold level;lia)) as (Big & _). assert (PKe:PK (level n)=2*P0K (level n)+2) by reflexivity. lia.
Defined.
Definition route_kid n (K:7<=level n) (Ev:Nat.even (S n)=false) (Lc:leftCount (S n)=1) : Route false n :=
 kid_at n Ev Lc.
