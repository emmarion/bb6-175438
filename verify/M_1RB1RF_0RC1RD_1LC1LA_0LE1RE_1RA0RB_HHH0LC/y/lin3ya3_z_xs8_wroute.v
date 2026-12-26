(* lin3ya3_z_xs8_wroute: lin3xs8_wroute over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e395_band lin3f11_walk.
From L3 Require lin3e105_skel.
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
From L3 Require lin3h94_tail lin3h94_fold lin3xs6_z_i44_pass.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core lin3xt6_route lin3ya3_z_xt6_route lin3xs8_wcore lin3ya3_z_xs8_wcore.
From L3 Require Import lin3xs8_wroute.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
Local Open Scope nat_scope.
Local Transparent lin3f01_trail.headFits.
Local Open Scope nat_scope.
Definition wideW {o n} (RT:Route o n) u t (b:bool) := rt_w RT+u*(PK (level n)+3)+t-(lin3h94_tail.tailSeedO o (S n)+1)+(if b then 0 else 1-rt_x RT).
Definition wideP {o n} (RT:Route o n) u t g (e:sst) := let b:=lastSide (rt_f RT) u in
 exists c,(c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2) /\ entryX (rt_r RT+1) (p4 (upperP (level n))) (rt_x RT) b (wideW RT u t b) c e.
Theorem wide_route o n (RT:Route o n) Fb h a t g R :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 lin3f11_walk.seriesW k g t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t g [] (lin3h94_fold.finalPlanO o n h)) ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 rt_land RT Fb h a t g R (wideP RT u t g) R.
Proof.
 intros m k u A4 Xa N T1 Sm U4 Ser Pay Cap.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 pose proof (proj1 (proj1 (last_gap k K))) as Glo.
 apply (rt_open RT);[exact A4|exact Xa|exact N|]. fold k. intros d0 D0.
 destruct (wide_readX (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t g _ d0 X1 Xf R0 R1 K Ser ltac:(lia) ltac:(lia) ltac:(lia) Sz ltac:(lia) D0)
   as (c & obj & len & e & Step & Cc & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - exists c. split;[exact Cc|]. exact M.
 - exact (Eq R).
Qed.
Theorem even_entered o n Fb h a t g R src :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in let b:=Nat.even u in
 Nat.even m=true -> lin3h94_tail.leftCountO o m=1 -> 4<=a -> 1<=t ->
 lin3f11_walk.seriesW k g t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t g [] (lin3h94_fold.finalPlanO o n h)) ->
 2*t+2*u<=cntA m o+2 -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
 4<=u -> (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 lin3h94_tail.tailAtO o n (Lres m Fb) h a t g R src ->
 exists dst qe c,src -[tm]->+ dst /\ qe+3=PK k+7+u*(PK k+3)+t /\ 64<=qe /\
  (c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2) /\
  lin3xs6_z_i44_pass.enteredM (lin3e395_band.initial_width m Fb) m b qe c R dst.
Proof.
 intros m k u b Ev One A4 T1 Ser Sm Xa N U4 Pay Cap At.
 destruct (wide_route o n (route_even o n Ev One) Fb h a t g R A4 Xa N T1 Sm U4 Ser Pay Cap src At) as (dst & Run & (e & W & G & t' & (c & Cc & M) & Rest)).
 change (lastSide (rt_f (route_even o n Ev One)) (lin3h94_tail.turnsLeftO o (S n) h)) with b in Cc,M. fold m u in Cc,M.
 assert (Ts:lin3h94_tail.tailSeedO o m=2) by (unfold lin3h94_tail.tailSeedO;rewrite Ev,One;reflexivity).
 assert (Eq:wideW (route_even o n Ev One) u t b+3=PK k+7+u*(PK k+3)+t).
 { unfold wideW. fold m. rewrite Ts. change (rt_w (route_even o n Ev One)) with (PK (level n)+7). change (rt_x (route_even o n Ev One)) with 1. fold k. destruct b;lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 destruct (large_scale k ltac:(unfold k,level;lia)) as (Big & _). assert (PKe:PK k=2*P0K k+2) by reflexivity.
 exists dst,(wideW (route_even o n Ev One) u t b),c. split;[exact Run|]. split;[exact Eq|]. split;[lia|]. split;[exact Cc|].
 exists e,W,G,t'. split;[|exact Rest]. exact M.
Qed.
