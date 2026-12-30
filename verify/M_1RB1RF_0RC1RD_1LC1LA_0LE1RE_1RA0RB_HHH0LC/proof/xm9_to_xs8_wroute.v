(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e112_to_e216_room e122_to_i44_rear e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e17_to_e54_endl
 e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e270_to_e615_leaf e331_to_e709_stage e37_to_e127_toti
 e445_to_i49_final e450_to_xw2_fold e478_to_f03_fits e702_to_xu6_ser e708_to_v21_tight e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen f01_to_xw2_walk f10_to_f10_stage.
From L3 Require lin3xt6_route.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xm9_core.
(* What a lean unit leaves of the closing gap (lean_gap_left). *)
(* a lean unit takes a multiple of four out of the gap *)
Import lin3r_rules lin3e37_lean lin3e35_kap lin3e707_token lin3e83_law lin3v21_tight lin3v21_fser lin3e93_sweep.
Lemma lean_rest k i t g : 3<=k -> (p4 (P0K k)<=Z.of_N (leanGap k i t g))%Z -> (14<tokJ k (i+2) (t+2))%Z ->
 (Z.of_N (leanGap k i t g)<=Z.of_N g)%Z /\ lin3e105_skel.rN (leanGap k i t g)=lin3e105_skel.rN g.
Proof.
 intros K Lr T14. destruct (large_scale k K) as (Big & B1 & B2).
 assert (Pg:(0<Z.of_N (leanGap k i t g))%Z) by lia. unfold leanGap in Pg |- *.
 split;[lia|]. apply gap_res. lia.
Qed.
Lemma lean_gap_left k i t : 3<=k -> (p4 (P0K k)<=Z.of_N (leanGap k i t (L6K k)))%Z -> (14<tokJ k (i+2) (t+2))%Z ->
 (Z.of_N (leanGap k i t (L6K k))<=Z.of_N (L6K k))%Z /\ lin3e105_skel.rN (leanGap k i t (L6K k))=2.
Proof.
 intros K Lr T14. destruct (lean_rest k i t (L6K k) K Lr T14) as (A & B). rewrite (proj2 (last_gap k K)) in B. exact (conj A B).
Qed.
End lin3xm9_core.

Module lin3xs8_wroute.
(* A full last gap leads either straight to the saved markers
   or to an older word. Both readings start with the same trail. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind
 lin3f01_enter lin3e478_moves lin3e707_train lin3e216_room lin3e93_sweep lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone lin3h96_series lin3e705_end
 lin3e787_stop lin3f10_guard lin3i03_meter lin3e714_reserve lin3e734_hold lin3e51_wakef lin3xt6_core lin3xt6_route lin3xs8_wcore.
Local Opaque trailIndex.
Definition wideW {o n} (RT:Route o n) u t (b:bool) := rt_w RT+u*(PK (level n)+3)+t-(lin3h94_tail.tailSeedO o (S n)+1)+(if b then 0 else 1-rt_x RT).
Definition wideP {o n} (RT:Route o n) u t (e:sst) := let b:=lastSide (rt_f RT) u in
 exists c,entryX (rt_r RT+1) (p4 (upperP (level n))) (rt_x RT) b (wideW RT u t b) c e.
Theorem wide_route o n (RT:Route o n) h a t g R :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 lin3f11_walk.seriesW k g t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t g [] (lin3h94_fold.finalPlanO o n h)) ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 rt_land RT h a t g R (wideP RT u t) R.
Proof.
 intros m k u A4 Xa N T1 Sm U4 Ser Pay Cap.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 pose proof (proj1 (proj1 (last_gap k K))) as Glo.
 apply (rt_open RT);[exact A4|exact Xa|exact N|]. fold k. intros d0 D0.
 destruct (wide_readX (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t g _ d0 X1 Xf R0 R1 K Ser ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Tag m;lia) Sz ltac:(clear - Cap Glo Pay k;lia) D0)
   as (c & obj & len & e & Step & _ & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - exists c. exact M.
 - exact (Eq R).
Qed.
(* A stop with a wide last gap and an older word behind it (CrossThree, MergeTwo): what it owes to the pass, its prices and its series, ... *)
Import lin3e220_choice lin3e223_token lin3e224_rear lin3e712_rest.
Local Opaque previousGaps.
Import lin3v08_bill lin3e223_cycle.
Definition behindP {o n} (RT:Route o n) u t (b:bool) c :=
 let k:=level n in olderX (rt_r RT+1) (p4 (upperP k)) (rt_x RT) b
   (rt_w RT+u*(PK k+3)+t-(lin3h94_tail.tailSeedO o (S n)+1)+(2*PK k+3)+3+(if b then 1-rt_x RT else 0)) c.
(* At either origin the same register crosses the trail and its older word. *)
Theorem older_action o n (RT:Route o n) h a t g cr R Rr :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in
 lin3f11_walk.seriesW k g t (lin3h94_tail.tailSeedO o m+1) u
   (trlO k (i0K k+(a-2)) t g [] (lin3h94_fold.finalPlanO o n h)) ->
 2*t+2*u<=cntA m o+2 -> 4<=u -> (L6K k<=g)%N -> fullPrice k g cr ->
 den R 0inf=Bword (PK k) cr (den Rr 0inf) ->
 forall d0,phaseX (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) d0 ->
 exists obj len e,StepM d0 obj len e /\ behindP RT u t (lastSide (rt_f RT) u) 3 e /\
   den (lin3h94_fold.rearRunsO o n h a t g R) 0inf=obj (den Rr 0inf).
Proof.
 intros m k u Ser Sm U4 Pay (Rg & Cg & Bc & Cr & Res) HR d0 D0.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1).
 pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 pose proof (proj1 (proj1 (last_gap k K))) as Glo.
 destruct (wide_olderX (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t g cr _ d0 X1 Xf R0 R1 K Ser
   ltac:(lia) ltac:(lia) ltac:(lia) Sz ltac:(lia) Rg Bc Cr D0) as (obj & len & e & Step & M & Eq).
 rewrite Res in M. exists obj,len,e. exact (conj Step (conj M (Eq R Rr HR))).
Qed.
(* A register (r, x), last gap full (6 L): over the frozen word behind it ... *)
Import lin3e709_render lin3f13_dead lin3f15_child lin3f11_walk.
Definition deadX r Y x (b:bool) q c := if b then lin3e714_reserve.margin r Y KE x q c else lin3e714_reserve.margin r Y KV x q c.
Theorem wide_dead r k x f w0 t u n w os d0 : x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) ->
 3<=k -> seriesW k (L6K k) n t u os -> 4<=u<=P0K k -> n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (PK k)<=Z.of_N w<=64*p4 (upperP k))%Z -> phaseX r k x f w0 d0 -> let b:=lastSide f u in
 exists obj len e,StepM d0 obj len e /\ deadX (r+1) (p4 (upperP k)) x b (w0+u*(PK k+3)+n-t+PK k+(if b then 3-x else 4-x)) (lin3e105_skel.rN w) e /\
  (forall R r,den R 0inf=wordSide k (OFull (w,[])) r -> den (runsL k os R) 0inf=obj r).
Proof.
 intros X01 Xf R0 R1 K Ser Ub Nb T8 W0 Wb D0 b. destruct (large_scale k K) as (Big & B1 & B2). destruct (last_gap k K) as ((G1 & G2) & G3).
 pose proof (compare_p4 (PK k) (upperP k) ltac:(unfold upperP,Pnx;lia)) as Up.
 destruct (wide_readX r k x f w0 t u n (L6K k) os d0 X01 Xf R0 R1 K Ser Ub Nb T8 W0 ltac:(lia) D0) as (c & obj & len & e1 & Step & Cc & M & Eq).
 fold b in Cc,M. rewrite G3 in Cc. change (4+2 mod 2) with 4 in Cc.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact (proj1 Ub)).
 assert (C:w0+u*(PK k+3)+n-t+PK k+2<=lin3e707_train.ceiling k).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. assert (PKe:PK k=2*P0K k+2) by reflexivity. rewrite PKe in *.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) (proj2 Ub)). clear - Big W0 Nb H. nia. }
 set (w1:=w0+u*(PK k+3)+n-t) in *. assert (W1:64<=w1) by (unfold w1;clear - W0 T8 Mu4;lia).
 unfold entryX in M. destruct (lin3zg_pinch.dead_entry (r+1) k x b (w1+(if b then 0 else 1-x)) c w e1 X01 (proj1 R1) K ltac:(clear - W1;lia) ltac:(clear - C;destruct b;lia) ltac:(tauto) Wb M) as (e & E & D).
 do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ Step (fullM_motion _ _ _ _ E))|]. split.
 - unfold deadX. destruct b;[replace (w1+PK k+(3-x)) with (w1+0+PK k+(3-x)) by lia|replace (w1+PK k+(4-x)) with (w1+(1-x)+PK k+3) by (clear - X01;lia)];exact D.
 - intros R r0 HR. rewrite (Eq R),HR. reflexivity.
Qed.
End lin3xs8_wroute.
