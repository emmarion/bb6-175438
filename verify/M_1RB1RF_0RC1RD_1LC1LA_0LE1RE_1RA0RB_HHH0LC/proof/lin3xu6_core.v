From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e111_conv_to_int e112_to_e216_room
 e122_to_i44_rear e131_to_f79_base e134_to_i06_rear e15_to_e17_bval e17_to_e54_endl e20_to_xh4_ser e210_to_e690_price e221_to_e308_gate
 e331_to_e709_stage e33_to_e108_tow e37_to_e127_toti e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e708_to_v21_tight e741_to_v07_marg
 f01_to_f03_head f10_to_f10_stage.
From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3b2_rle lin3e17_val.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e108_l1s lin3e35_kap lin3e707_cost lin3e105_skel lin3e93_sweep.
Import lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1 lin3e20_zone
 lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard lin3f13_dead lin3i03_meter lin3e105_skel lin3e37_lean lin3e51_wakef lin3e216_room lin3e223_place
 lin3e136_foldv lin3e731_render lin3e93_sweep lin3xt6_core.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The dead end of a lean unit in the closing six-gap, for the registers of all routes (head digit x = 1: pinch, fold, line; x = 0: child). gl cells of
   the gap are left, with residue 2; behind it stands a dead train with any word w in range. On whatever side b the register arrives, it leaves in KV
   with the head digit x and the word's residue; the size does not depend on the side once the walk's offset is counted.
   lean_two : the walk over the trail with a lean head, then the above (CrossTwo).
   lean_four : the same, then the frozen word behind the train (CrossFour). *)
(* The train may be full (lean head) or shortened by any fall.
   In normalized size its cost is independent of the entering side. *)
Lemma close_train r k x b q s gl w p :
 x<=1 -> rOK r -> rOK (r+1) -> (r<=536870911)%Z -> 3<=k ->
 P0K k<p<=PK k -> 4*PK k+42<=q+p -> q+PK k+5<=lin3e707_train.ceiling k ->
 (p4 (P0K k)<=Z.of_N gl<=64*p4 (PK k))%Z -> rN gl=2 ->
 (p4 (P0K k)<=Z.of_N w<=64*p4 (upperP k))%Z -> phaseQ r (p4 (PK k)) x b q 2 s ->
 exists a d,vend s true gl=Some a /\ vobj a (lin3e51_sweepv.OA (dtsN p) w)=Some d /\
  margin (r+1) (p4 (upperP k)) KV x (q+p+6-x) (rN w) d.
Proof.
 intros X R0 R1 Rc K P Q C G G2 W H.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 pose proof (compare_p4 (PK k) (upperP k) ltac:(lia)) as Up.
 destruct (phase_bounds x b q X) as (Start & End).
 assert (Sc:forall y,y<=q+PK k+4 -> (BQ y<=p4 (P0K k))%Z).
 { intros y Hy. apply small_cost;[lia|]. unfold lin3e707_train.ceiling in C. lia. }
 pose proof (Sc (startQ x b q) ltac:(lia)).
 destruct (close_gap r (p4 (PK k)) x b q s gl X R0 ltac:(lia) ltac:(lia) ltac:(lia) H) as (a & E & M).
 rewrite G2 in M. exists a.
 pose proof (Sc (endQ x b q+(p-1)) ltac:(lia)) as Sv.
 pose proof (Sc (endQ x b q+p) ltac:(lia)) as Se.
 destruct b.
 - replace (q+p+6-x) with (endQ x true q+p+2) by (unfold endQ;lia).
   destruct (short_v r k x p (endQ x true q) w (p4 (upperP k)) a R0 R1 K ltac:(lia) P ltac:(lia)
     ltac:(lia) (lin3xs6_rel.liftR_ok r (upperP k) (endQ x true q+(p-1)) ltac:(lia)) ltac:(lia) M) as (d & V & D).
   exists d. auto.
 - replace (q+p+6-x) with (endQ x false q+p+3) by (unfold endQ;lia).
   destruct (short_e r k x p (endQ x false q) w (p4 (upperP k)) a R0 R1 K ltac:(lia) ltac:(lia)
     ltac:(lia) (lin3xs6_rel.liftR_ok r (upperP k) (endQ x false q+p) ltac:(lia)) ltac:(lia) M) as (d & V & D).
   exists d. auto.
Qed.
(* the walk over the lean-headed trail in front of it: CrossTwo's trail *)
Theorem lean_two r k x f w0 t u n gl os w d0 :
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesT k gl n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N gl<=Z.of_N (L6K k))%Z -> rN gl=2 ->
 (p4 (P0K k)<=Z.of_N w<=64*p4 (upperP k))%Z ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepM d0 obj len e /\ q+t+x=w0+u*(PK k+3)+n+PK k+4 /\
  margin (r+1) (p4 (upperP k)) KV x q (rN w) e /\
  (forall R (y:side),den R 0inf=wordSide k (OFull (w,[])) y -> den (runsL k os R) 0inf=obj y).
Proof.
 intros X01 Xf R0 R1 K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) Lr Gl2 Wb D0.
 destruct (lin3h96_series.scales k u K (conj U4 Ub)) as ((Big & B1 & B2) & PKe & _ & Mu & Mu4 & Sq & Mv & Cl).
 destruct (series_walkX r k gl n _ u _ x X01 R0 K Ser f w0 d0 Xf W0l ltac:(lia) D0) as (d1 & w1 & obj & len & Step & Ph & W0 & Eq).
 set (b:=lastSide f u) in *.
 destruct (last_gap k K) as ((_ & Cap) & _).
 destruct (close_train r k x b w1 d1 gl w (PK k) X01 R0 (proj1 R1) (proj2 R1) K
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Gl2 Wb Ph) as (d2 & d5 & E2 & E5 & Me).
 change (vobj d2 (view k (OFull (w,[])))=Some d5) in E5.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ [] _ _ E2) (fullM_motion _ _ _ _ E5))) as Run.
 eexists. do 2 eexists. exists d5. split;[exact Run|]. split;[|split;[exact Me|]].
 - clear - X01 W0;lia.
 - intros R y HR. cbv beta. unfold wordSide,view in HR. rewrite <-HR,lin3v21_three.end_obj,<-(Eq R). reflexivity.
Qed.
(* ... and the frozen word behind the train: CrossFour's trail.  K1, head digit 1-x; the size does not depend on x *)
Theorem lean_four r k x f w0 t u n gl os w cr d0 : let p:=2*PK k+3 in
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k ->
 seriesT k gl n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N gl<=Z.of_N (L6K k))%Z -> rN gl=2 ->
 (p4 (P0K k)<=Z.of_N w<=64*p4 (upperP k))%Z -> rN w=3 ->
 bchk p cr=true -> (p4 (P0K k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepM d0 obj len e /\ q+t=w0+u*(PK k+3)+n+PK k+p+5 /\
  margin (r+1) (p4 (upperP k)) K1 (1-x) q (rN (cr-bneed p)) e /\
  (forall R (y:side),den R 0inf=wordSide k (OFull (w,[])) (itemV (Bword (PK k) cr) y) -> den (runsL k os R) 0inf=obj y).
Proof.
 intros p X01 Xf R0 R1 K Ser U N T8 W0 Lr Gl2 Wb Wr Bc (Clo & Chi) D0.
 destruct (lean_two r k x f w0 t u n gl os w d0 X01 Xf R0 R1 K Ser U N T8 W0 Lr Gl2 Wb D0) as (q & obj & len & d5 & Step & Q & Me & Eq).
 rewrite Wr in Me. destruct R1 as (R1 & Rc). destruct U as (U4 & Ub). destruct N as (N1 & Tb). destruct W0 as (W0l & W0h).
 destruct (lin3h96_series.scales k u K (conj U4 Ub)) as ((Big & B1 & B2) & PKe & _ & Mu & Mu4 & Sq & Mv & Cl).
 destruct (older_dead (r+1) k x false q d5 cr X01 R1 K ltac:(lia)
   ltac:(rewrite Cl;fold p;unfold p;lia) Bc (conj Clo Chi) Me) as (e & E & Mf).
 fold p in Mf.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step (vitemVM_ok _ _ _ E)) as Run.
 eexists. do 2 eexists. exists e. split;[exact Run|]. split;[|split;[exact Mf|]].
 - lia.
 - intros R y HR. exact (Eq R _ HR).
Qed.
