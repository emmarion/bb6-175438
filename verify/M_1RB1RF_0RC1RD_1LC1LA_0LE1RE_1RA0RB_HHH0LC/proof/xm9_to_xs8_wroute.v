(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e112_to_e216_room e122_to_i44_rear e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e17_to_e54_endl
 e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e270_to_e615_leaf e331_to_e709_stage e37_to_e127_toti
 e445_to_i49_final e450_to_xw2_fold e478_to_f03_fits e708_to_v21_tight e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen f01_to_xw2_walk f10_to_f10_stage.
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
(* The register's pass over a trail whose last gap is a wide one, for any route: the state before the older word (wide_route, even_entered) and its
   instance for the child (kid_entered); the state behind the older word, for pinch, fold and child (older_exit). Behind a full last gap:
   over the frozen word (wide_dead), and over it and the older word (wide_word); behind a route: full_deadX, full_wordX. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind
 lin3f01_enter lin3e478_moves lin3e707_train lin3e216_room lin3e93_sweep lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone lin3h96_series lin3e705_end
 lin3f01_site lin3e787_stop lin3f10_guard lin3i03_meter lin3e714_reserve lin3e731_render lin3e136_foldv lin3e51_wakef lin3xt6_core lin3xt6_route lin3xs8_wcore.
Local Opaque trailIndex.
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
 destruct (wide_readX (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t g _ d0 X1 Xf R0 R1 K Ser ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Tag m;lia) Sz ltac:(clear - Cap Glo Pay k;lia) D0)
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
  lin3i44_pass.enteredM (lin3e395_band.initial_width m Fb) m b qe c R dst.
Proof.
 intros m k u b Ev One A4 T1 Ser Sm Xa N U4 Pay Cap At.
 destruct (wide_route o n (route_even o n Ev One) Fb h a t g R A4 Xa N T1 Sm U4 Ser Pay Cap src At) as (dst & Run & (e & W & G & t' & (c & Cc & M) & Rest)).
 change (lastSide (rt_f (route_even o n Ev One)) (lin3h94_tail.turnsLeftO o (S n) h)) with b in Cc,M. fold m u in Cc,M.
 assert (Ts:lin3h94_tail.tailSeedO o m=2) by (unfold lin3h94_tail.tailSeedO;rewrite Ev,One;reflexivity).
 assert (Eq:wideW (route_even o n Ev One) u t b+3=PK k+7+u*(PK k+3)+t).
 { unfold wideW. fold m. rewrite Ts. change (rt_w (route_even o n Ev One)) with (PK (level n)+7). change (rt_x (route_even o n Ev One)) with 1. fold k. destruct b;lia. }
 destruct (large_scale k ltac:(unfold k,level;lia)) as (Big & _). assert (PKe:PK k=2*P0K k+2) by reflexivity.
 exists dst,(wideW (route_even o n Ev One) u t b),c. split;[exact Run|]. split;[exact Eq|]. split;[lia|]. split;[exact Cc|].
 exists e,W,G,t'. split;[|exact Rest]. exact M.
Qed.
Import lin3e221_loop lin3r_rules lin3e134_tok lin3e36_res lin3e93_sweep lin3e51_wakef lin3xt6_route.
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
 unfold wideW. rewrite Ts. change (rt_w (route_kid n K7 Ev Lc)) with (PK (level n)+4). change (rt_x (route_kid n K7 Ev Lc)) with 0. fold k. destruct b;(clear - T1 U4 k u;lia).
Qed.
(* A stop with a wide last gap and an older word behind it (CrossThree, MergeTwo): what it owes to the pass, its prices and its series, ... *)
Import lin3e220_choice lin3e223_token lin3e224_rear lin3e712_rest.
Local Opaque previousGaps.
Definition olderPrice n q := let k:=level n in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in let p:=2*PK k+3 in
 forall s mm,carryData k (20+8*q+8) (S (S (3+2*q))) s mm ->
 let g:=N.of_nat (countM k (j+2) (2+S d)+3) in let cr:=N.of_nat (residueM k (j+2) (2+S d) (lowerGap k j d (bigToken s mm))) in
 lin3e105_skel.rN g=3 /\ (Z.of_N g<=64*p4 (upperP k))%Z /\
 bchk p cr=true /\ (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z /\ lin3e105_skel.rN (cr-bneed p)=3.
Definition olderSeries n q := let k:=level n in let m:=S n in let t:=S (3+2*(q+2)) in let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 forall g,(L6K k<=g)%N -> lin3f11_walk.seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\
 1<=u /\ 2*t+2*u<=cntA m false+2 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false.
(* ... and the pass itself, for pinch, fold and child (origin false), when the last gap is not lean *)
Definition behindP {o n} (RT:Route o n) u t c (e:sst) := let k:=level n in let b:=lastSide (rt_f RT) u in
 olderX (rt_r RT+1) (p4 (upperP k)) (rt_x RT) b (rt_w RT+u*(PK k+3)+t-(lin3h94_tail.tailSeedO o (S n)+1)+(2*PK k+3)+3+(if b then 1-rt_x RT else 0)) c e.
Theorem older_exit n (RT:Route false n) q mode rear h' a t g R Fb :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in let h:=18+4*q+2 in let u:=turnsLeft m h in
 mode=CrossThree \/ mode=MergeTwo ->
 olderPrice n q -> olderSeries n q -> 4<=u -> tailData n q rear mode h' a t g R -> (L6K k<=g)%N ->
 h'=h /\ t=S d /\ rt_land RT Fb h' a t g R (behindP RT u (S d) 3) (trailRuns (previousGaps k q) rear).
Proof.
 intros m k d h u Md Price Ser U4 (Ea & s & mm & CD & TDm) Pay. fold k in Ea,CD.
 unfold olderPrice in Price. cbv zeta in Price. specialize (Price s mm CD). fold k d in Price.
 set (j:=firstIndex false (18+4*q)) in *. set (p:=2*PK k+3) in *. destruct Price as (Rg & Cg & Bc & Cr & Res).
 unfold olderSeries in Ser. cbv zeta in Ser. fold k m d h in Ser. fold u in Ser. destruct (Ser g Pay) as (Sr & U1 & Sm & A4 & Xa & N0). clear Ser.
 set (cr:=N.of_nat (residueM k (j+2) (2+S d) (lowerGap k j d (bigToken s mm)))) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 assert (F:h'=h /\ t=S d /\ g=N.of_nat (countM k (j+2) (2+S d)+3) /\ den R 0inf=itemV (Bword (PK k) cr) (den O 0inf)).
 { cbv zeta in TDm. destruct Md as [-> | ->];destruct TDm as (Hh & Ht & Hg & HR);(split;[unfold h;clear - Hh;lia|]);(split;[exact Ht|]);(split;[exact Hg|]).
   - rewrite HR. exact (lin3f15_child.older_item k _ O).
   - rewrite HR. unfold cr. rewrite <-lin3f15_child.older_item,older_runs. reflexivity. }
 destruct F as (-> & -> & Hg & HR). split;[reflexivity|]. split;[reflexivity|]. rewrite <-Hg in Rg,Cg. subst a.
 assert (K:3<=k) by (unfold k,level;clear;lia).
 pose proof (count_smallO false n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 pose proof (proj1 (proj1 (last_gap k K))) as Glo.
 apply (rt_open RT);[exact A4|exact Xa|exact N0|]. fold k. intros d0 D0.
 destruct (wide_olderX (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u (S d) g cr _ d0 X1 Xf R0 R1 K Sr ltac:(clear - Cs Sm U4;lia) ltac:(clear - Cs Sm U4;lia)
   ltac:(clear - Tag;change (lin3h94_tail.tailSeedO false m) with (tailSeed m) in Tag;lia) Sz ltac:(clear - Cg Glo Pay;lia) Rg Bc Cr D0) as
   (obj & len & e & Step & M & Eq).
 exists obj,len,e. split;[exact Step|]. split;[|exact (Eq R O HR)]. fold p in M. rewrite Res in M. exact M.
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
(* ... and over the older word behind that; the size depends neither on the side nor on x *)
Theorem wide_word r k x f w0 t u n w cr os d0 : x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) ->
 3<=k -> seriesW k (L6K k) n t u os -> 4<=u<=P0K k -> n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (PK k)<=Z.of_N w<=64*p4 (upperP k))%Z -> lin3e105_skel.rN w=3 -> rearPrice k cr -> phaseX r k x f w0 d0 ->
 exists obj len e,StepM d0 obj len e /\
  lin3e714_reserve.margin (r+1) (p4 (upperP k)) K1 (1-x) (w0+u*(PK k+3)+n-t+PK k+(2*PK k+3)+5) (lin3e105_skel.rN (N.of_nat cr-bneed (2*PK k+3))) e /\
  (forall R r,den R 0inf=wordSide k (OFull (w,[])) (itemV (Bword (PK k) (N.of_nat cr)) r) -> den (runsL k os R) 0inf=obj r).
Proof.
 intros X01 Xf R0 R1 K Ser Ub Nb T8 W0 Wb Wr (Bc & Pr) D0. destruct (large_scale k K) as (Big & _).
 destruct (wide_dead r k x f w0 t u n w os d0 X01 Xf R0 R1 K Ser Ub Nb T8 W0 Wb D0) as (obj & len & e1 & Step & D & Eq). rewrite Wr in D.
 set (b:=lastSide f u) in *.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact (proj1 Ub)).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 match type of D with deadX _ _ _ _ ?a _ _ => assert (Q:66<=a /\ a+(2*PK k+3)+1<=(4*P0K k+16)^2) end.
 { rewrite Nat.pow_2_r,PKe in *. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) (proj2 Ub)) as Mu. clear - X01 Big W0 T8 Nb Mu Mu4.
   destruct b;(split;[clear - T8 W0;lia|clear - Nb W0 Mu;nia]). }
 pose proof (compare_p4 (P0K k) (upperP k) ltac:(unfold upperP,Pnx,PK;lia)) as Up.
 destruct (lin3xt6_core.older_dead (r+1) k x b _ e1 (N.of_nat cr) X01 (proj1 R1) K (proj1 Q) (proj2 Q) Bc ltac:(lia) D) as (e & E & M).
 do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ Step (vitemVM_ok _ _ _ E))|]. split.
 - replace (w0+u*(PK k+3)+n-t+PK k+(2*PK k+3)+5) with (w0+u*(PK k+3)+n-t+PK k+(if b then 3-x else 4-x)+(2*PK k+3)+(if b then 2+x else 1+x)) by (clear - X01;destruct b;lia).
   exact M.
 - intros R r0 HR. exact (Eq R _ HR).
Qed.
(* ... and the same two behind the trail of any route: full_deadX, full_wordX *)
Section Full.
Variables (o:bool) (n:nat) (RT:Route o n) (Fb:N) (h a t w:nat) (Rr:list run).
Let k := level n.
Let u := lin3h94_tail.turnsLeftO o (S n) h.
Let b := lastSide (rt_f RT) u.
Let w1 := rt_w RT+u*(PK k+3)+t-(lin3h94_tail.tailSeedO o (S n)+1)+PK k.
Section Any.
Hypotheses (A4:4<=a) (Xa:firstIndex o h=i0K k+a) (N0:2*h+4<=cntA (S n) o) (T1:1<=t) (Sm:2*t+2*u<=cntA (S n) o+2) (U4:4<=u).
Hypothesis Ser : seriesW k (L6K k) t (lin3h94_tail.tailSeedO o (S n)+1) u (trlO k (i0K k+(a-2)) t (L6K k) [] (lin3h94_fold.finalPlanO o n h)).
Hypothesis Wb : (p4 (PK k)<=Z.of_nat w<=64*p4 (upperP k))%Z.
Theorem full_deadX : rt_land RT Fb h a t (L6K k) (trainRuns (PK k) w Rr)
 (deadX (rt_r RT+1) (p4 (upperP k)) (rt_x RT) b (w1+(if b then 3-rt_x RT else 4-rt_x RT)) (lin3e105_skel.rN (N.of_nat w))) Rr.
Proof.
 pose proof (count_smallO o n) as Cs. pose proof (rt_tag RT) as Tag. fold k in Cs.
 apply (rt_open RT);[exact A4|exact Xa|exact N0|]. fold k. intros d0 D0.
 destruct (wide_dead (rt_r RT) k (rt_x RT) _ _ _ u t (N.of_nat w) _ d0 (proj1 (rt_bit RT)) (proj2 (rt_bit RT)) (proj1 (rt_res RT)) (proj2 (rt_res RT)) ltac:(unfold k,level;lia) Ser
   ltac:(clear - Cs Sm T1 U4;lia) ltac:(clear - Cs Sm U4;lia) ltac:(clear - Tag;lia) (rt_size RT) ltac:(rewrite nat_N_Z;exact Wb) D0) as (obj & len & e & St & D & Eq).
 exists obj,len,e. exact (conj St (conj D (Eq _ _ (dead_render k w Rr)))).
Qed.
Theorem full_wordX cr Rr0 : Rr=olderRuns k cr Rr0 -> lin3e105_skel.rN (N.of_nat w)=3 -> rearPrice k cr ->
 rt_land RT Fb h a t (L6K k) (trainRuns (PK k) w Rr)
  (lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP k)) K1 (1-rt_x RT) (w1+(2*PK k+3)+5) (lin3e105_skel.rN (N.of_nat cr-bneed (2*PK k+3)))) Rr0.
Proof.
 intros HR Wr Pr. pose proof (count_smallO o n) as Cs. pose proof (rt_tag RT) as Tag. fold k in Cs.
 apply (rt_open RT);[exact A4|exact Xa|exact N0|]. fold k. intros d0 D0.
 destruct (wide_word (rt_r RT) k (rt_x RT) _ _ _ u t (N.of_nat w) cr _ d0 (proj1 (rt_bit RT)) (proj2 (rt_bit RT)) (proj1 (rt_res RT)) (proj2 (rt_res RT)) ltac:(unfold k,level;lia) Ser
   ltac:(clear - Cs Sm T1 U4;lia) ltac:(clear - Cs Sm U4;lia) ltac:(clear - Tag;lia) (rt_size RT) ltac:(rewrite nat_N_Z;exact Wb) Wr Pr D0) as (obj & len & e & St & D & Eq).
 exists obj,len,e. refine (conj St (conj D (Eq _ _ _))). rewrite HR,dead_render,older_item. reflexivity.
Qed.
End Any.
End Full.
End lin3xs8_wroute.
