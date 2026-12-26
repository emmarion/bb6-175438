(* lin3xs6_z_v16_pinch4: lin3v16_pinch4 WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v16_pinch4. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e123_tg lin3e137_cnt lin3e17_law lin3e196_train lin3e20_zone lin3e213_pair lin3e213_train lin3e216_room lin3e221_loop lin3e222_pair lin3e223_cycle lin3e223_place lin3e223_token lin3e224_rear lin3e331_unit lin3e332_append lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e455_op lin3e456_mar lin3e457_read lin3e478_moves lin3e51_sweepv lin3e699_guard lin3e700_space lin3e705_end lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e757_bound lin3e758_meter lin3xs6_z_e758_meter lin3e787_stop lin3e93_sweep lin3e96_ind lin3f01_enter lin3f01_guard lin3f01_site lin3f01_trail lin3f10_guard lin3xs6_z_f10_guard lin3f11_child lin3f12_gap lin3xs6_z_f12_gap lin3f13_dead lin3xs6_z_f13_dead lin3f14_child lin3xs6_z_f14_child lin3f14_gap lin3f15_child lin3f16_price lin3h96_series lin3h96_walk lin3xs6_z_h96_walk lin3i03_front lin3xs6_z_i03_front lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i05_pinch lin3i05_res lin3i05_unit lin3xs6_z_i05_unit lin3i08_pass lin3xs6_z_i08_pass lin3i39_walk lin3xs6_z_i39_walk lin3i44_pass lin3xs6_z_i44_pass lin3r_rules lin3v16_word lin3xs6_z_v16_word.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e37_lean lin3e137_cnt lin3e213_pair lin3e222_pair lin3e223_token lin3e223_cycle lin3e223_place lin3e224_rear lin3e368_origin lin3e36_res lin3e35_kap lin3e700_space lin3e705_end lin3e96_ind lin3e787_stop lin3f01_trail lin3f01_enter lin3e699_guard lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e478_moves lin3e331_unit lin3e707_train lin3f11_child lin3f12_gap lin3xs6_z_f12_gap lin3e213_train lin3e216_room lin3e123_tg lin3f13_dead lin3xs6_z_f13_dead lin3e93_sweep lin3f14_child lin3xs6_z_f14_child lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_walk lin3xs6_z_h96_walk lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3f10_guard lin3xs6_z_f10_guard lin3i05_pinch lin3i05_unit lin3xs6_z_i05_unit lin3i05_res lin3e758_meter lin3xs6_z_e758_meter lin3i03_meter lin3i03_front lin3xs6_z_i03_front lin3f14_gap lin3f15_child lin3f16_price.
From L3 Require Import lin3v16_pinch4.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem met_four_dead n q rear Fb h a t g R src :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=negb (Nat.even u) in
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 Nat.even m=false -> leftCount m=2 -> 7<=k ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 4<=u ->
 tailData n q rear CrossFour h a t g R ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists s mm,carryData k (20+8*q+8) (S (S (3+2*q))) s mm /\
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 exists dst qq,src -[tm]->+ dst /\
  qq+(if b then 1 else 0)=sweep_size m+2*PK k+6+u*(PK k+3)+t /\
  (64<=qq /\ qq+4*PK k+16<=lin3e707_train.ceiling k) /\ t=S (S d) /\
  passedM (lin3i08_pass.startMeter m Fb) m b qq 3 (olderRuns k cr (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k u b j d Ev Two K7 Room Room2 Last Stop Ar U4 TD Start.
 pose proof (residue_one m Fb) as Res.
 assert (K:3<=k) by lia.
 assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ev;reflexivity).
 pose proof TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR). fold j d in HR.
 exists s,mm. split;[exact CD|]. cbv zeta.
 pose proof (stop_exact k q K7 Last) as St. rewrite Stop in St.
 destruct St as (_ & Pay2 & Three & _).
 replace (20+8*(q+2)) with j in Pay2,Three by (unfold j,firstIndex,origin;lia).
 fold d in Pay2,Three.
 destruct (cycle_band k j d K Pay2 Three) as ((G1 & G2) & G3).
 set (w:=produced k j d) in *.
 set (Rr:=olderRuns k (cycleRear k j d (lowerGap k j d (bigToken s mm))) (trailRuns (previousGaps k q) rear)) in *.
 assert (Hg':g=L6K k) by (rewrite Hg;apply six_gap).
 assert (Pay:(L6K k<=g)%N) by (rewrite Hg';lia).
 destruct (lin3f11_child.four_series n q rear h a t g R Room Room2 Stop Ar TD Pay) as (Ser & T1 & Sm).
 fold m k u in Ser,Sm.
 unfold tailSeed in Ser. rewrite Ev,Two in Ser. change (2*2-1+1) with 4 in Ser.
 destruct (turn_facts n q Room) as (_ & _ & _ & I0 & _). fold k in I0.
 destruct (index_facts k (18+4*q) 3 I0) as (_ & A4 & Xa & _ & _).
 replace (18+4*q+3) with h in A4,Xa by lia. rewrite <-Ea in A4,Xa.
 assert (N:2*h+4<=cntA m false) by lia.
 destruct (pair_pinch n Fb h a t g R src Ev Two A4 Xa N Start)
   as (mid & gz & P0 & Gz & W0 & G0 & n0 & Rp0 & Span & Run0).
 fold m k in Gz,Run0.
 destruct (pair_index n h a A4 Xa N Two) as (_ & _ & Li). fold m k in Li.
 rewrite Li in Gz.
 pose proof (gap_broad m gz Ev) as Gb. cbv zeta in Gb.
 replace (m+3) with k in Gb by (unfold m,k,level;lia). specialize (Gb Gz).
 destruct (pair_cap m Ev Two) as (X5 & T5). change (S m+2) with k in X5,T5.
 set (i:=i0K k+(nnL m-3)) in *.
 assert (R5:rOK 5) by (unfold rOK;lia).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 pose proof (snugR_mono 5 8 k KV 1 _ 1 _ ltac:(lia) (swept_start m Fb O Res)) as D0.
 pose proof (pinch_size m) as Sz. change (S m+2) with k in Sz.
 set (q0:=sweep_size m) in *.
 destruct (large_scale k K) as (Big & B1 & B2).
 pose proof (count_smallO false n) as Cs. fold m k in Cs.
 assert (Ub:u<=P0K k) by lia. assert (Tb:t<=P0K k) by lia.
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { unfold PK. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 destruct (first_unit 8 k q0 (sweptC m Fb) (N.of_nat gz) R8 K ltac:(lia) ltac:(lia) D0 Gb) as (d1 & E1 & F1).
 destruct (marks_read 8 k i (q0+PK k+2) _ d1 R8 K X5 T5 ltac:(lia) ltac:(lia) F1) as (d2 & V2 & F2).
 destruct (lin3xs6_z_i03_walk.series_walkR 8 k g t 4 u _ R8 K Ser true (q0+PK k+2+5) d2 ltac:(lia) ltac:(lia) F2)
   as (d3 & w1 & xs & obj & len & Step & Lv & Wl & Bx & _ & I & Eq).
 change (lastSide true u) with b in Lv,I.
 clear Hg. subst g.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 destruct (gap_trainR 8 k b w1 xs (L6K k) d3 R8 K ltac:(lia) ltac:(destruct b;lia) Bx
   (proj1 (last_gap k K)) Lv) as (d4 & V4 & Af).
 set (q2:=w1+length xs+(if b then 0 else 1)) in *.
 set (c:=resM b xs (L6K k)) in *.
 assert (Cc:c=2 \/ c=4).
 { unfold c,resM. rewrite (proj2 (last_gap k K)). destruct b;[destruct xs|];auto. }
 assert (Q2:q2+4=q0+PK k+2+5+u*(PK k+3)+t) by (unfold q2;destruct b;lia).
 assert (C2:q2+PK k+1<=lin3e707_train.ceiling k) by lia.
 pose proof (small_cost (P0K k) (q2+PK k) ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C2;lia)) as Sc.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 assert (S4:(p4 (sizeM k)=256*(p4 (PK k)*p4 (PK k)))%Z).
 { unfold sizeM,PEof. replace (2*PK k+4) with (4+(PK k+PK k)) by lia.
   rewrite !p4_addZ. reflexivity. }
 pose proof (compare_p4 (sizeM k) (upperP k) ltac:(unfold sizeM,PEof,upperP,Pnx;lia)) as Us.
 assert (AA:(p4 (PK k)<=p4 (PK k)*p4 (PK k))%Z) by (apply Z.le_mul_diag_r;lia).
 destruct (dead_liftR 8 k b q2 c (N.of_nat w) (p4 (upperP k)) d4 R8 R9 K ltac:(lia) C2 Cc Y64
   (lift_ok 8 (upperP k) (q2+PK k) R8 ltac:(unfold upperP,Pnx;lia))
   ltac:(rewrite nat_N_Z;lia) Af) as (e & E5 & Me).
 assert (Wr:lin3e105_skel.rN (N.of_nat w)=3).
 { unfold lin3e105_skel.rN.
   assert (X:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact G3). lia. }
 rewrite Wr in Me.
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E1:StepM _ (lin3e51_sweepv.objsV [lastA k gz]) _ _)
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V2)
   (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V4) (wordM_law _ _ _ _ E5))))) as [Run Cost].
 destruct (Run _ _ Rp0 (Lpin m) n0 (den Rr 0inf)) as (W' & G' & t' & Rp' & X & EqM).
 cbv beta in X.
 rewrite <-(dead_render k w Rr),<-!markers,<-(Eq (trainRuns (PK k) w Rr)) in X.
 rewrite <-(read_full k i 4 (L6K k) _ K X5),<-as_A in X.
 assert (J:plan k (tailOffset m) (turnsLeft m h-1)<>[]).
 { intro C. apply (f_equal (@length _)) in C. rewrite plan_length in C. discriminate. }
 rewrite (reset_G k _ _ J),HR in Run0.
 exists (cfgS e W' (Lpin m) t' ([S0]^^(N.to_nat G') *> den Rr 0inf)),(q2+PK k+(if b then 2 else 3)).
 split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
 split;[destruct b;lia|]. split;[destruct b;lia|]. split;[exact Ht|].
 exists e,W',G',t'. split;[exact Me|]. split;[exact Rp'|]. split;[reflexivity|].
 refine (meter_move _ _ _ _ _ _ _ _ _ _ _ (Cost (ex_intro _ W0 (ex_intro _ G0 Rp0))) EqM).
 unfold meter,lin3e757_bound.span,lin3i08_pass.startMeter,m. rewrite Span. lia.
Qed.
Theorem met_four_word n q rear Fb h a t g R src :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 Nat.even m=false -> leftCount m=2 -> 7<=k ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 4<=u ->
 tailData n q rear CrossFour h a t g R ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists dst,src -[tm]->+ dst /\ t=S (S (3+2*(q+2))) /\
  lin3xs6_z_i44_pass.enteredM (lin3i08_pass.startMeter m Fb) m true
   (sweep_size m+4*PK k+11+u*(PK k+3)+t) 3 (trailRuns (previousGaps k q) rear) dst.
Proof.
 intros m k u Ev Two K7 Room Room2 Last Stop Ar U4 TD Start.
 destruct (met_four_dead n q rear Fb h a t g R src Ev Two K7 Room Room2 Last Stop Ar U4 TD Start)
   as (s & mm & CD & H). cbv zeta in H. fold m k u in H.
 destruct H as (mid & qq & Run & Sz & (Q64 & Qc) & Ht & Pa).
 destruct (rear_price k q s mm K7 Last (proj1 Room) Stop CD) as ((Bc & Lo & Hi) & Rs).
 cbv zeta in Bc,Lo,Hi,Rs.
 set (cr:=cycleRear k (firstIndex false (18+4*q)) (3+2*(q+2))
   (lowerGap k (firstIndex false (18+4*q)) (3+2*(q+2)) (bigToken s mm))) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 set (b:=negb (Nat.even u)) in *.
 set (p:=2*PK k+3) in *.
 assert (K:3<=k) by lia.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (Lim:2*lin3e707_train.ceiling k<=lin3e714_train.limit (upperP k)).
 { unfold lin3e707_train.ceiling,lin3e714_train.limit,upperP,Pnx,PK.
   pose proof (Nat.pow_le_mono_l (2*(4*P0K k+16)) (4*(4*(2*P0K k+2)+8)+16) 2 ltac:(lia)) as H.
   rewrite !Nat.pow_2_r in *. lia. }
 set (Qe:=fun e:sst=>lin3xs6_z_i39_walk.entryR 9 (p4 (upperP (S m+2))) true (qq+p+(if b then 3 else 2)) 3 e).
 assert (St:forall s0,deadR 9 (p4 (upperP (S m+2))) b qq 3 s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (olderRuns k cr O) 0inf=ob (den O 0inf)).
 { intros s0 Me. change (S m+2) with k in Me.
   assert (Qc2:qq+p+1<=(4*P0K k+16)^2).
   { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. lia. }
   pose proof (pinch_size m) as Szz. change (S m+2) with k in Szz.
   assert (Q66:66<=qq) by (destruct b;lia).
   pose proof (small_cost (P0K k) qq ltac:(lia) ltac:(lia)) as V0.
   pose proof (small_cost (P0K k) (qq+p) ltac:(lia) ltac:(lia)) as V1.
   pose proof (small_cost (P0K k) (qq+p+1) ltac:(lia) ltac:(lia)) as V2.
   pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
   pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
   pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
   destruct (lin3xs6_z_v16_word.frozen_dead 9 (upperP k) (PK k) b qq s0 (N.of_nat cr)
     ltac:(unfold rOK;lia) ltac:(lia) ltac:(fold p;lia) ltac:(lia) ltac:(fold p;lia)
     ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia)
     ltac:(unfold deadR in Me;destruct b;exact Me)) as (e & E & Mf).
   fold p in Mf. rewrite Rs in Mf.
   do 2 eexists. exists e. split;[exact (vitemVM_ok _ _ _ E)|]. split.
   - unfold Qe,lin3xs6_z_i39_walk.entryR. change (S m+2) with k. exact Mf.
   - exact (older_item k cr O). }
 destruct (met_step _ m _ Qe _ (den O) mid St Pa) as (dst & R4 & Md).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R4)|]. split;[exact Ht|].
 unfold lin3xs6_z_i44_pass.enteredM. unfold Qe in Md.
 replace (sweep_size m+4*PK k+11+u*(PK k+3)+t) with (qq+p+(if b then 3 else 2))
   by (unfold p;destruct b;lia).
 exact Md.
Qed.
