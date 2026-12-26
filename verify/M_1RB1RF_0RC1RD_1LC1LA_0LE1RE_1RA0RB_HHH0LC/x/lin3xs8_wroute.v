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
From L3 Require lin3xt6_core lin3xt6_route lin3h94_tail lin3h94_fold lin3e706_single lin3x07_fser lin3xs8_full lin3e706_join lin3i44_pass lin3i39_walk lin3xs8_wcore.
From L3 Require Import lin3xt6_core lin3xt6_route lin3xs8_wcore.
Local Open Scope nat_scope.
(* lin3xs8_wroute: THE PASS OVER A WIDE TRAIL ONCE FOR EVERY ROUTE (lin3xt6_route.Route o n: pinch, fold, child, line).  wide_route = any stop whose trail is seriesW; full_route = the full MergeFour merge (lin3xs8_full.mergeFull, 75/11 < R <= 160).
   No base name, the level is a variable.  Not a statement that the machine never halts. *)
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
Theorem full_route o n (RT:Route o n) Q Fb g R :
 let ka:=level n in let m:=S n in let kk:=lin3h05_origin.pairsO o Q in
 let j:=lin3e227_relay.nextEight (lin3h05_origin.indexO o Q+8) in let d:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO o Q))) in
 let h:=S (S (S (S kk))) in let t:=S (S d) in let a:=lin3h94_tail.trailIndexO ka o h in let u:=lin3h94_tail.turnsLeftO o m h in
 lin3h05_origin.first_dateO o ka<=Q -> 2*kk+12<=cntA m o -> lin3xs8_full.mergeFull ka j d -> 4<=u ->
 (L6K ka<=g)%N -> (Z.of_N g<=64*p4 (upperP ka))%Z ->
 rt_land RT Fb h a t g R (wideP RT u t g) R.
Proof.
 intros ka m kk j d h t a u L Room2 ((_ & _ & _ & En & NoPay) & V & _) U4 Pay Cap.
 destruct (lin3x07_fser.series_liftO o n Q g L Room2 En NoPay V Pay) as ((Ser & _ & Sm & _) & (A4 & Xa & _ & _)).
 exact (wide_route o n RT Fb h a t g R A4 Xa ltac:(unfold h;clear -Room2;unfold kk,m in *;lia) ltac:(unfold t;clear;lia) Sm U4 Ser Pay Cap).
Qed.
(* the readings' interfaces: the child's entry (type of lin3x04_pass.child_entered) and the met entry of fold and line (type of lin3x07_ffold.fold_enteredO), both from wide_route *)
Theorem kid_entered n h a t g R Fb :
 let m:=S n in let k:=level n in let u:=lin3e705_end.turnsLeft m h in let b:=lastSide false u in
 7<=k -> k mod 4=0 -> 4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 lin3f11_walk.seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (lin3e706_single.finalPlan n h)) ->
 1<=t -> 4<=u -> 2*t+2*u<=cntA m false+2 -> (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 exists d w c obj len,
  lin3f79_base.StepOKL (lin3e112_join.scE m Fb) obj len d /\
  (if b then lin3e714_reserve.margin 18 (p4 (upperP k)) K1 1 w c d else lin3e714_reserve.margin 18 (p4 (upperP k)) KE 0 w c d) /\
  (c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2) /\
  w+2=PK k+4+u*(PK k+3)+t+(if b then 0 else 1) /\
  lin3e706_join.incoming m (tailSeed m+1) (trlG k g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) 0inf=obj (den R 0inf).
Proof.
 intros m k u b K7 K4 A4 Xa N Ser T1 U4 Sm Pay Cap.
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (wide_route false n (route_kid n K7 Ev Lc) Fb h a t g R A4 Xa N T1 Sm U4 Ser Pay Cap) as L.
 destruct L as (e & obj & len & Step & (c & Cc & M) & Eq).
 change (lin3h94_tail.turnsLeftO false (S n) h) with u in Cc,M.
 change (lastSide (rt_f (route_kid n K7 Ev Lc)) u) with b in Cc,M.
 assert (Ts:lin3h94_tail.tailSeedO false (S n)=1) by (change (tailSeed (S n)=1);unfold tailSeed;rewrite Ev,Lc;reflexivity).
 exists e,(wideW (route_kid n K7 Ev Lc) u t b),c,obj,len. split;[exact Step|]. split;[destruct b;exact M|]. split;[exact Cc|]. split;[|exact Eq].
 unfold wideW. rewrite Ts. change (rt_w (route_kid n K7 Ev Lc)) with (PK (level n)+4). change (rt_x (route_kid n K7 Ev Lc)) with 0. fold k. destruct b;lia.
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
  lin3i44_pass.enteredM (lin3e395_band.initial_width m Fb) m b qe c R dst.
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
