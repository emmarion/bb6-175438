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
From L3 Require lin3e774_residue lin3e77_real lin3xu4_word lin3xb8_zeron lin3xd9_read.
From L3 Require Import lin3xd9_head lin3xd9_merge lin3xd9_step lin3xd9_word lin3xd9_tail lin3xd9_site lin3xd9_read lin3xt4_mtrail.
Local Open Scope nat_scope.
(* lin3xt4_mread: THE READING BEHIND A FULL-MERGE HEAD, PROVED ONCE FOR EVERY Route false n (pinch, fold, child).  Mentions the old base (margin, rOK).
   series_walkMX / merged_word are ROUTE-FREE; the register arrives on KE or K1 with head digit x or 1-x; all four cases are read:
   KE 1 zero_word, K1 0 and K1 1 short_word, KE 0 zeroN_word (lin3xu4_word has them in both step relations). Exit K1, head digit 1-x, residue 3. *)
Theorem series_walkMX r k n t u os x gs W L (Qb:bool->nat->sst->Prop) : x<=1 ->
 rOK r -> 3<=k -> seriesM k n t u os ->
 (forall f q s,64<=q -> L<=q -> q+PK k+5<=lin3e707_train.ceiling k -> phaseX r k x f q s -> exists d,vtrain s gs=Some d /\ Qb f q d) ->
 forall f q s,64<=q -> L+PK k+4+t<=q+u*(PK k+3)+n+offX x f u -> q+u*(PK k+3)+n+1+offX x f u<=lin3e707_train.ceiling k+t ->
 phaseX r k x f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepB s obj len d /\ Qb b w d /\ w+PK k+4+t=q+u*(PK k+3)+n+offX x f u /\
  den (runsL k os (trailRuns gs W)) 0inf=obj (den W 0inf).
Proof.
 intros X01 R0 K H Base. induction H as [N|t u os m o H IH M N D];intros f q s Q Lq C F b.
 - rewrite Nat.mul_1_l in Lq,C |- *. rewrite offX_one in *.
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   destruct (Base f q s Q ltac:(lia) ltac:(lia) F) as (d & V & A).
   exists d,q. do 2 eexists. split;[exact (trainB _ _ _ V)|].
   split;[exact A|]. split;[lia|]. cbn [runsL]. rewrite trailRuns_den,markers. reflexivity.
 - rewrite Nat.mul_succ_l in Lq,C |- *.
   destruct (seriesM_bound _ _ _ _ _ H) as (Bd & U1).
   pose proof (offX_step x f u U1) as OS.
   assert (G3:1<=gainX x f<=3) by (destruct x;cbn [gainX];[unfold gainM;destruct f;lia|lia]).
   assert (O1:offX x (negb f) u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),(negb f);lia|lia]).
   assert (Ub:PK k+3<=u*(PK k+3)) by (rewrite <-(Nat.mul_1_l (PK k+3)) at 1;apply Nat.mul_le_mono_r;exact U1).
   destruct (whole_readX r k t m o x f q s X01 R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+(t-m)+gainX x f) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & obj & len & Lw & Uu & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepB_trans _ _ _ _ _ _ _ (wordB _ _ _ _ E) (StepB_trans _ _ _ _ _ _ _ (trainB _ _ _ V) Lw)) as P.
   exists e,w. do 2 eexists. split;[exact P|].
   split;[exact Uu|]. split;[unfold q1 in I;lia|].
   rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
(* the size behind the word: one more only when the register arrives on KE with head digit 1 *)
Definition extraX (x:nat) (b:bool) := match x with 0 => 0 | _ => if b then 1 else 0 end.
Theorem merged_word r k x f w0 nt u os t y w O d0 :
 x<=1 -> rOK r -> rOK (r+1) -> 7<=k ->
 forall tag,
 seriesM k nt tag u os -> tag<=8 -> 7<=u<=P0K k -> nt<=P0K k -> 64<=w0<=3*PK k+20 ->
 mergedPrice k t y w -> phaseX r k x f w0 d0 ->
 let b:=lastSide f u in
 exists q obj len e,StepB d0 obj len e /\ q+tag=w0+u*(PK k+3)+nt+offX x f u+PK k+1+extraX x b /\
  lin3e714_reserve.margin (r+1) (p4 (upperP k)) K1 (1-x) q 3 e /\
  den (runsL k os (mergedR k t y (N.of_nat w) O)) 0inf=obj (den O 0inf).
Proof.
 intros X01 R0 R1 K7 tag Ser Tg (U7 & Ub) Tb (W0l & W0h) Pr D0 b.
 assert (K:3<=k) by lia.
 destruct (merged_den k t y w O) as (W & -> & DW).
 unfold mergedPrice in Pr. cbv zeta in Pr. destruct Pr as ((A1 & A2) & (B1 & B2) & B4 & _ & _ & Bc & (C1 & C2) & Rc & Zc & (E1 & E2) & Re).
 set (rest:=Z.to_nat (Z.of_nat w-4-mergePaid k y)) in *. set (cr:=N.of_nat rest) in *.
 set (p:=2*PK k+1) in *.
 destruct (large_scale k K) as (Big & L1 & L2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Mu7:7*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U7).
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (O2:offX x f u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),f;lia|lia]).
 pose proof (compare_p4 (PK k) (upperP k) ltac:(lia)) as Up.
 set (Y:=p4 (upperP k)) in *.
 assert (X0:(0<=p4 (PK k))%Z) by lia. assert (Rp:(1<=r)%Z) by (unfold rOK in R0;lia).
 set (g1:=(Z.to_N t-2)%N) in *. set (g2:=(Z.to_N (mergeStart k y)-2)%N) in *.
 assert (G1:Z.of_N g1=(t-2)%Z) by (unfold g1;lia).
 assert (G2:Z.of_N g2=(mergeStart k y-2)%Z) by (unfold g2;lia).
 assert (Rg:lin3e105_skel.rN g2=0).
 { apply Nat2Z.inj. unfold lin3e105_skel.rN. rewrite N_nat_Z,N2Z.inj_mod,G2. change (Z.of_N 4) with 4%Z.
   pose proof (Z.div_mod (mergeStart k y) 4 ltac:(lia)) as D. rewrite B4 in D.
   replace (mergeStart k y-2)%Z with (mergeStart k y/4*4)%Z by lia. apply Z.mod_mul. lia. }
 set (Qb:=fun (f:bool) q s=>lin3e714_reserve.margin (r+1) Y (if f then KE else K1) (if f then x else 1-x) (q+2) 0 s).
 assert (Base:forall f q s,64<=q -> 5*PK k<=q -> q+PK k+5<=lin3e707_train.ceiling k -> phaseX r k x f q s -> exists d,vtrain s [g1;g2]=Some d /\ Qb f q d).
 { intros f1 q s Q Big5 C F.
   assert (Lf:(r*(r+1)*(256*Y)<=2*p4 q)%Z) by (apply (lin3f14_child.lift_ok r (upperP k) q R0);lia).
   assert (Bd:forall z,q<=z<=q+length [g1] -> (lin3e111_marg.BQ z<=p4 (P0K k))%Z).
   { intros z Hz. cbn [length] in Hz. apply small_cost;[lia|]. rewrite Nat.pow_2_r. unfold lin3e707_train.ceiling in C. rewrite Nat.pow_2_r in C. lia. }
   assert (Fa:Forall (fun g=>(p4 (P0K k)<=Z.of_N g<=64*Y)%Z) ([g1]++[g2])).
   { constructor;[lia|constructor;[lia|constructor]]. }
   assert (Y64:(64<=Y)%Z) by lia.
   unfold Qb. replace (q+2) with (q+length [g1]+1) by (cbn [length];lia).
   destruct f1;cbn [phaseX] in F;unfold snugR in F;
    pose proof (lift_reserve r _ Y _ _ _ _ _ Rp X0 ltac:(lia) Lf F) as F1.
   - destruct (lin3i39_walk.markers_Y (r+1) Y KE x (p4 (P0K k)) [g1] g2 R1 Y64 ltac:(discriminate) q 2 s Q Bd Fa F1) as (d & V & M).
     exists d. split;[exact V|]. rewrite Rg in M. exact M.
   - destruct (lin3i39_walk.markers_Y (r+1) Y K1 (1-x) (p4 (P0K k)) [g1] g2 R1 Y64 ltac:(discriminate) q 2 s Q Bd Fa F1) as (d & V & M).
     exists d. split;[exact V|]. rewrite Rg in M. exact M. }
 destruct (series_walkMX r k nt _ u os x [g1;g2] W (5*PK k) Qb X01 R0 K Ser Base f w0 d0 ltac:(lia) ltac:(lia) ltac:(lia) D0)
  as (e1 & w1 & obj & len & Step & Me & I & Eq).
 fold b in Me. unfold Qb in Me. clear Base Qb.
 set (qe:=w1+2) in *.
 assert (Qe:qe+tag+PK k+2=w0+u*(PK k+3)+nt+offX x f u) by (unfold qe;lia).
 assert (Lim:qe+p+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. clear - Qe Mu Mv Sq Tb O2 W0h. nia. }
 assert (Qc:qe+p+1<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. clear - Qe Mu Mv Sq Tb O2 W0h. nia. }
 assert (Bq:forall z,z<=qe+p+1 -> (lin3e111_marg.BQ z<=p4 (P0K k))%Z).
 { intros z Hz. exact (small_cost (P0K k) z ltac:(lia) ltac:(lia)). }
 pose proof (Bq qe ltac:(lia)) as V0. pose proof (Bq (qe+p) ltac:(lia)) as V1. pose proof (Bq (qe+p+1) ltac:(lia)) as V2.
 assert (Q66:66<=qe) by (rewrite PKe in *;lia).
 pose proof (compare_p4 (P0K k) (upperP k) ltac:(lia)) as Up0. fold Y in Up0.
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu. fold Y in Cu.
 pose proof (LpN_Z (p-1)) as Lz1. rewrite <-p4_eq,fourS in Lz1.
 pose proof (compare_p4 (P0K k) (p-1) ltac:(unfold p;lia)) as Cp1.
 pose proof (compare_p4 (p-1) (upperP k) ltac:(unfold p;lia)) as Cu1. fold Y in Cu1.
 assert (Fin:exists l2 e,StepB e1 (fun s=>fzB p ([S0]^^(N.to_nat cr) *> s)) l2 e /\ lin3e714_reserve.margin (r+1) Y K1 (1-x) (qe+p+2+extraX x b) 3 e).
 { destruct b;cbv iota in Me.
   - destruct x as [|[|x]];[| |exfalso;clear -X01;lia];cbn [Nat.sub extraX].
     + destruct (lin3xb8_zeron.zeroN_word (r+1) (upperP k) p qe e1 cr
         R1 ltac:(lia) ltac:(unfold p;lia) ltac:(lia) ltac:(lia)
         ltac:(lia) ltac:(fold Y;lia) Zc ltac:(fold Y;lia) Me) as (e & E & Mf).
       do 2 eexists. split;[exact (lin3xu4_word.zeroNB _ _ _ _ E)|]. rewrite Re in Mf. rewrite Nat.add_0_r. exact Mf.
     + destruct (lin3v07_zero.zero_word (r+1) (upperP k) p qe e1 cr
         R1 ltac:(lia) ltac:(unfold p;lia) ltac:(lia) Lim
         ltac:(lia) ltac:(fold Y;lia) Zc ltac:(fold Y;lia) Me) as (e & E & Mf).
       do 2 eexists. split;[exact (lin3xu4_word.zeroB _ _ _ _ E)|]. rewrite Re in Mf. replace (qe+p+2+1) with (qe+p+3) by lia. exact Mf.
   - assert (X0b:extraX x false=0) by (destruct x;reflexivity). rewrite X0b.
     destruct (lin3v07_marg.short_word (r+1) (upperP k) p (1-x) qe 0 e1 cr
       R1 ltac:(lia) ltac:(unfold p;lia) ltac:(lia) Lim
       ltac:(lia) ltac:(fold Y;lia) Bc ltac:(fold Y;lia) ltac:(left;reflexivity) Me) as (e & E & Mf).
     do 2 eexists. split;[exact (lin3xu4_word.shortB _ _ _ _ E)|]. rewrite Rc in Mf. rewrite Nat.add_0_r. exact Mf. }
 destruct Fin as (l2 & e & S2 & Mf).
 exists (qe+p+2+extraX x b). do 2 eexists. exists e. split;[exact (StepB_trans _ _ _ _ _ _ _ Step S2)|].
 split;[unfold p;lia|]. split;[exact Mf|].
 rewrite Eq,DW. reflexivity.
Qed.
Definition mergeW {n} (RT:Route false n) u t := rt_w RT+u*(PK (level n)+3)+t+offX (rt_x RT) (rt_f RT) u+PK (level n)+1+extraX (rt_x RT) (lastSide (rt_f RT) u)-(tailSeed (S n)+1).
Definition mergeP {n} (RT:Route false n) u t (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) K1 (1-rt_x RT) (mergeW RT u t) 3 e.
(* THE LAW OVER ANY Route: a CrossTwo stop in the full-merge regime, from the tail of the site law (mergedSite, supplied by lin3xt4_msite.tail_two_mergedW) to the route's exit.
   route_pinch, route_fold, route_child are instances; route_line is a Route true n and needs the tape part at the other origin first. *)
Theorem merged_route n q (RT:Route false n) rear dst :
 let m:=S n in let k:=level n in let h:=S (18+4*q) in let a:=trailIndex k h in let u:=turnsLeft m h in let t:=S (3+2*(q+2)) in
 7<=k -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 7<=u -> mergedSite n q rear dst ->
 exists R,lin3h94_tail.tailAtO false n (Lres m (Fb1R m)) (S h) (a+2) t (L6K k) R dst /\
  forall Fb,rt_land RT Fb (S h) (a+2) t (L6K k) R (mergeP RT u t) (trailRuns (previousGaps k q) rear).
Proof.
 intros m k h a u t K7 Room Room2 U7 (w & Pr & At & Ser).
 fold k h a t in Pr,At,Ser.
 destruct (lin3f01_site.turn_facts n q Room) as (_ & _ & _ & I0 & _). fold k in I0.
 destruct (lin3f01_site.index_facts k (18+4*q) 1 I0) as (_ & A4 & X & _).
 replace (18+4*q+1) with h in X,A4 by (unfold h;lia). fold a in X,A4.
 assert (N0:2*h+4<=cntA m false) by (unfold h;lia).
 assert (U2:2<=turnsLeft (S n) h) by (apply (Nat.le_trans 2 7);[lia|exact U7]).
 eexists. split;[exact (merged_is_lean n _ h a t _ dst ltac:(lia) U2 At)|].
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k in Sz. fold m in Tag.
 change (lin3h94_tail.tailSeedO false m) with (tailSeed m) in Tag.
 pose proof (lin3h96_series.count_smallO false n) as Cs. fold m k in Cs.
 destruct (lin3e705_end.turns_spec m h N0) as (_ & T0). fold u in T0.
 assert (Ub:u<=P0K k) by lia. assert (Tb:t<=P0K k) by (unfold t;lia).
 assert (Xs:firstIndex false (S h)=i0K k+(a+2)) by (clear - X;unfold firstIndex in *;lia).
 assert (Ns:2*S h+4<=cntA m false) by (clear - Room2;unfold h;lia).
 intro Fb. apply (rt_open RT);[clear - A4;lia|exact Xs|exact Ns|]. fold k. intros d0 D0.
 destruct (merged_word (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) t u _ _ _ w (trailRuns (previousGaps k q) rear) d0
   X1 R0 R1 K7 (tailSeed m+1) Ser ltac:(lia) (conj U7 Ub) Tb Sz Pr D0) as (qe & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold mergeP,mergeW. fold k m. match goal with |- context [lin3e714_reserve.margin _ _ _ _ ?z _ _] => replace z with qe by lia end. exact M.
 - unfold lin3h94_fold.rearRunsO,lin3h94_fold.finalPlanO. cbv zeta. fold k m.
   change (lin3h94_tail.turnsLeftO false m (S h)) with (turnsLeft m (S h)). change (lin3h94_tail.tailOffsetO false m) with (tailOffset m).
   rewrite (turns_next m h U2). fold u.
   unfold mergedObjs in Eq. cbv zeta in Eq. fold m k u in Eq.
   replace (u-1) with (S (u-1-1)) in Eq by lia. rewrite plan_tl in Eq.
   replace (i0K k+(a+2-2)) with (i0K k+(a-2)+2) by lia. exact Eq.
Qed.
