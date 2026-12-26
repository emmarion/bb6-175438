From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3xt6_core lin3xt6_route lin3b2_rle lin3d28_dd lin3d31_child lin3e0_fastphi lin3e105_skel lin3e108_l1 lin3e108_l1s lin3e111_int lin3e111_marg lin3e12_ret lin3e17_val lin3e20_zone lin3e331_unit lin3e35_kap lin3e707_cost lin3e707_token lin3e707_train lin3e709_body lin3e709_render lin3e709_stage lin3e709_walk lin3e714_reserve lin3e93_sweep lin3f10_body lin3f10_cycle lin3f10_guard lin3f10_stage lin3f13_dead lin3h96_walk lin3i03_meter lin3v21_tight.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require lin3f79_base lin3f11_walk.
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
From L3 Require Import lin3f11_walk.
From L3 Require lin3v21_three lin3e111_marg lin3f14_child lin3f14_frozen lin3v16_word lin3e51_sweepv lin3f79_base lin3e105_skel.
From L3 Require Import lin3e37_lean lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3v21_three.
From L3 Require lin3e105_skel lin3e111_marg lin3e17_law lin3e51_sweepv lin3e714_train lin3e757_bound lin3i08_pass lin3v09_head lin3v09_site lin3v16_word.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d28_dd lin3e20_zone.
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e223_place lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e92_crossz lin3e96_ind lin3e224_class lin3e787_stop lin3f01_tight lin3f01_trail lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque trailIndex headFits measured.
From L3 Require Import lin3e478_moves lin3e331_unit lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk.
Local Open Scope nat_scope.
Local Transparent lin3f01_trail.headFits.
From L3 Require lin3xt6_core lin3xt6_route lin3xp0_three lin3xp0_site lin3xp0_read lin3v16_threes lin3f15_child lin3h94_tail lin3h94_fold lin3e706_single lin3e712_rest lin3e220_choice lin3e223_token lin3e91_chain lin3e699_guard.
From L3 Require Import lin3xt6_core lin3xt6_route.
From L3 Require Import lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque previousGaps.
(* lin3xt4_gap: CROSSONE WITH A LEAN HEAD, PROVED ONCE FOR EVERY ROUTE (stage lin3xt6's interface).
   lean_gap (ROUTE-FREE core): the walk over a lean-headed trail and the lean unit's death end in the closing gap, with NOTHING read behind it (CrossOne: the rear is not a frozen word).
   The end depends on the side b the register arrives on: KE -> KV with the head digit x, size w+3; K1 -> KE with digit x, size w+3 (x = 0) or w+2 (x = 1); the residue is the gap's, 3.
   gap_route: the same as a pass of any Route o n (pinch, fold, child, line).  The pinch's two parities are its instances (odd: lin3xt4_opass; even: lin3xp1_pass). *)
Definition endL (b:bool) := if b then KV else KE.
Definition endS (x:nat) (b:bool) := if b then 0 else x.
Theorem lean_gap r k x f w0 t u n gl os d0 :
 x<=1 -> (x=0 -> f=false) -> rOK r -> rOK (r+1) -> 3<=k ->
 seriesT k gl n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N gl<=64*p4 (upperP k))%Z -> lin3e105_skel.rN gl=3 ->
 phaseX r k x f w0 d0 ->
 let b:=lastSide f u in
 exists q obj len e,StepB d0 obj len e /\ q+t+endS x b=w0+u*(PK k+3)+n+offX x f u /\
  lin3e714_reserve.margin (r+1) (p4 (upperP k)) (endL b) x q 3 e /\
  (forall R,den (runsL k os R) 0inf=obj (den R 0inf)).
Proof.
 intros X01 Xf R0 R1 K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) (Lr & Gl1) Gl2 D0 b.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (O2:offX x f u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),f;lia|lia]).
 destruct (series_walkX r k gl n _ u _ x X01 R0 K Ser f w0 d0 W0l ltac:(lia) D0) as (d1 & w1 & obj & len & Step & Ph & W0 & Eq).
 fold b in Ph.
 assert (Lim:w1+6<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. rewrite PKe in *. clear -W0 Mu Mv Tb Sq O2 W0h. nia. }
 assert (Qc:w1+6<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. rewrite PKe in *. clear -W0 Mu Mv Tb Sq O2 W0h. nia. }
 assert (W66:4*PK k+42<=w1) by (clear -W0 Mu4 PKe Big W0l T8 N1;lia).
 assert (Bq:forall y,y<=w1+6 -> (lin3e111_marg.BQ y<=p4 (P0K k))%Z).
 { intros y Hy. exact (small_cost (P0K k) y ltac:(lia) ltac:(lia)). }
 pose proof (compare_p4 (PK k) (upperP k) ltac:(lia)) as Up.
 pose proof (compare_p4 (P0K k) (upperP k) ltac:(lia)) as Up0.
 pose proof (Bq w1 ltac:(lia)) as V0. pose proof (Bq (2+w1) ltac:(lia)) as V1. pose proof (Bq (3+w1) ltac:(lia)) as V2.
 assert (X0:(0<=p4 (PK k))%Z) by lia. assert (Rp:(1<=r)%Z) by (unfold rOK in R0;lia).
 pose proof (lin3f14_child.lift_ok r (upperP k) w1 R0 ltac:(lia)) as Lf.
 assert (Fin:exists d2 q,lin3e93_sweep.vend d1 true gl=Some d2 /\ q+t+endS x b=w0+u*(PK k+3)+n+offX x f u /\
   lin3e714_reserve.margin (r+1) (p4 (upperP k)) (endL b) x q 3 d2).
 { destruct x as [|[|x]];[| |exfalso;clear -X01;lia].
   - assert (Ob:offX 0 f u=if b then 2 else 1).
     { pose proof (Xf eq_refl) as Ef. unfold b,lastSide. rewrite Ef. cbn [offX]. unfold offM. destruct (Nat.even u);reflexivity. }
     destruct b;cbn [phaseX] in Ph;unfold snugR in Ph;cbn [endL endS];rewrite Ob in W0.
     + pose proof (lift_reserve r _ (p4 (upperP k)) _ _ _ _ _ Rp X0 ltac:(lia) Lf Ph) as P18.
       destruct (end_r (r+1) (p4 (upperP k)) KE 0 w1 d1 gl KV 0 (3+w1) R1 ltac:(lia) ltac:(lia) ltac:(discriminate) P18 ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2. exists d2,(3+w1). split;[exact E2|]. split;[lia|exact M2].
     + pose proof (lift_reserve r _ (p4 (upperP k)) _ _ _ _ _ Rp X0 ltac:(lia) Lf Ph) as P18.
       destruct (end_r (r+1) (p4 (upperP k)) K1 1 w1 d1 gl KE 0 (3+w1) R1 ltac:(lia) ltac:(lia) ltac:(discriminate) P18 ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2. exists d2,(3+w1). split;[exact E2|]. split;[lia|exact M2].
   - assert (O1:offX 1 f u=1) by reflexivity. rewrite O1 in W0.
     destruct b;cbn [phaseX] in Ph;unfold snugR in Ph;cbn [endL endS].
     + pose proof (lift_reserve r _ (p4 (upperP k)) _ _ _ _ _ Rp X0 ltac:(lia) Lf Ph) as P9.
       destruct (end_r (r+1) (p4 (upperP k)) KE 1 w1 d1 gl KV 1 (3+w1) R1 ltac:(lia) ltac:(lia) ltac:(discriminate) P9 ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2. exists d2,(3+w1). split;[exact E2|]. split;[lia|exact M2].
     + pose proof (lift_reserve r _ (p4 (upperP k)) _ _ _ _ _ Rp X0 ltac:(lia) Lf Ph) as P9.
       destruct (end_r (r+1) (p4 (upperP k)) K1 0 w1 d1 gl KE 1 (2+w1) R1 ltac:(lia) ltac:(lia) ltac:(discriminate) P9 ltac:(lia) ltac:(lia) eq_refl) as (d2 & E2 & M2).
       rewrite Gl2 in M2. exists d2,(2+w1). split;[exact E2|]. split;[lia|exact M2]. }
 destruct Fin as (d2 & q & E2 & Q & Mf).
 pose proof (StepB_trans _ _ _ _ _ _ _ Step (endB _ _ _ E2)) as Run.
 exists q. do 2 eexists. exists d2. split;[exact Run|]. split;[exact Q|]. split;[exact Mf|].
 intros R. cbv beta. rewrite lin3v21_three.end_obj,<-(Eq R). reflexivity.
Qed.
(* the exit of a route, and the law over any Route o n *)
Definition gapW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+offX (rt_x RT) (rt_f RT) u-(lin3h94_tail.tailSeedO o (S n)+1)-endS (rt_x RT) (lastSide (rt_f RT) u).
Definition gapP {o n} (RT:Route o n) u t (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) (endL (lastSide (rt_f RT) u)) (rt_x RT) (gapW RT u t) 3 e.
Theorem gap_route o n (RT:Route o n) Fb h a t g R :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in let gl:=lin3v21_three.leanGap k (i0K k+(a-2)) t g in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 seriesT k gl t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (lin3h94_tail.tailOffsetO o m) (u-1))) ->
 (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z ->
 (Z.of_N g<=64*p4 (upperP k))%Z -> lin3e105_skel.rN g=3 -> (p4 (P0K k)<=Z.of_N gl)%Z ->
 rt_land RT Fb h a t g R (gapP RT u t) R.
Proof.
 intros m k u gl A4 Xa N T1 Sm U4 Ser T14 Cap Res3 Lr.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 assert (Gl:(Z.of_N gl<=Z.of_N g)%Z /\ lin3e105_skel.rN gl=3).
 { assert (Pg:(0<Z.of_N gl)%Z).
   { assert (P0:(0<p4 (P0K k))%Z) by apply lin3e213_train.four_pos. lia. }
   unfold gl,lin3v21_three.leanGap in Pg |- *.
   pose proof (Z.mul_div_le (tokJ k (i0K k+(a-2)+2) (t+2)-14) 3 ltac:(lia)) as Dv.
   assert (D0':(0<=(tokJ k (i0K k+(a-2)+2) (t+2)-14)/3)%Z) by (apply Z.div_pos;lia).
   split;[lia|]. rewrite gap_res by lia. exact Res3. }
 destruct Gl as (Gl1 & Gl2).
 apply (rt_open RT);[exact A4|exact Xa|exact N|]. fold k. intros d0 D0.
 destruct (lean_gap (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t gl _ d0 X1 Xf R0 R1 K Ser ltac:(lia) ltac:(lia) ltac:(lia) Sz ltac:(lia) Gl2 D0)
   as (w & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold gapP,gapW. fold k m. replace (rt_w RT+u*(PK k+3)+t+offX (rt_x RT) (rt_f RT) u-(lin3h94_tail.tailSeedO o m+1)-endS (rt_x RT) (lastSide (rt_f RT) u)) with w by lia. exact M.
 - exact (Eq R).
Qed.
(* the four wrappers (the pass; the readings are route-specific: pinch lin3xt4_oread (odd) and lin3xp1_read (even); fold, child, line: OWED) *)
Definition gap_pinch n (M:level n mod 4=2) := gap_route false n (route_pinch n M).
Definition gap_fold n (M:level n mod 4=3) := gap_route false n (route_fold n M).
Definition gap_child n (K:7<=level n) (M:level n mod 4=0) := gap_route false n (route_child n K M).
Definition gap_line n (M:level n mod 4=1) := gap_route true n (route_line n M).
