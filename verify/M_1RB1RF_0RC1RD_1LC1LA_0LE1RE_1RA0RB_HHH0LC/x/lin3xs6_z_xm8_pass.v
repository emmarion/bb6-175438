(* lin3xs6_z_xm8_pass: lin3xm8_pass WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xm8_pass. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e137_cnt lin3e196_train lin3e20_zone lin3e216_room lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e223_token lin3e227_relay lin3e331_unit lin3e332_append lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e455_op lin3e456_mar lin3e457_read lin3e478_moves lin3e51_sweepv lin3e700_space lin3e705_end lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e712_rest lin3e757_bound lin3e758_cash lin3e758_meter lin3xs6_z_e758_meter lin3e787_stop lin3e93_sweep lin3e96_ind lin3f01_enter lin3f01_guard lin3f01_site lin3f01_trail lin3f10_guard lin3xs6_z_f10_guard lin3f12_gap lin3xs6_z_f12_gap lin3f13_dead lin3xs6_z_f13_dead lin3f14_child lin3xs6_z_f14_child lin3h96_gap lin3h96_series lin3h96_walk lin3xs6_z_h96_walk lin3i03_front lin3xs6_z_i03_front lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i05_pinch lin3i05_res lin3i05_series lin3i05_unit lin3xs6_z_i05_unit lin3r_rules.
From L3 Require lin3xm8_site lin3xm8_ser lin3xm8_core lin3xs6_z_xm8_core lin3v21_walk lin3xs6_z_v21_walk lin3v21_fser lin3v21_tight lin3d28_dd lin3e105_skel lin3f10_stage lin3xs6_z_f10_stage lin3i08_pass lin3xs6_z_i08_pass.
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
From L3 Require Import lin3e227_relay lin3e712_rest lin3e37_lean lin3e137_cnt lin3e223_token lin3e223_cycle lin3e223_place lin3e221_blocks lin3e368_origin lin3e36_res lin3e35_kap lin3e700_space lin3e705_end lin3e96_ind lin3e787_stop lin3f01_trail lin3f01_enter lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e478_moves lin3e331_unit lin3e107_cfold lin3e707_train lin3f12_gap lin3xs6_z_f12_gap lin3e216_room lin3f13_dead lin3xs6_z_f13_dead lin3e93_sweep lin3f14_child lin3xs6_z_f14_child lin3e709_walk lin3e707_token lin3e707_cost lin3e227_relay lin3e223_place lin3e20_zone lin3h96_walk lin3xs6_z_h96_walk lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3f10_guard lin3xs6_z_f10_guard lin3h96_gap lin3i05_pinch lin3i05_unit lin3xs6_z_i05_unit lin3i05_series lin3i05_res lin3e758_meter lin3xs6_z_e758_meter lin3e758_cash lin3i03_meter lin3i03_front lin3xs6_z_i03_front.
From L3 Require Import lin3i08_pass lin3xs6_z_i08_pass.
From L3 Require Import lin3xm8_pass.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem two_pass_any n q rear Fb h a t g R src :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossTwo -> lin3xm8_site.twoRoom n q ->
 (p4 (P0K k)<=Z.of_N (lin3v21_fser.leanGap k (i0K k+(a-2)) t (L6K k)))%Z ->
 gates k (20+8*q+8) (S (S (3+2*q))) ->
 enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) ->
 4<=u ->
 tailData n q rear CrossTwo h a t g R ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists (b:bool) dst qq,src -[tm]->+ dst /\
  qq+(if b then 1 else 0)=sweep_size m+2*PK k+6+u*(PK k+3)+t /\
  64<=qq<=lin3e707_train.ceiling k /\
  passedM (startMeter m Fb) m b qq 3 (trailRuns (previousGaps k q) rear) dst.
Proof.
 intros m k u Ev Two Room Room2 Stop Ar Lr Gt En U4 TD Start.
 pose proof (residue_one m Fb) as Res.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ev;reflexivity).
 pose proof TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (crossing_gap k _ _ s mm K Gt En CD) as ((Wlo & Whi) & Wr).
 assert (Ej:firstIndex false (18+4*q)=nextEight (20+8*q+8)) by (unfold firstIndex,origin,nextEight;lia).
 assert (Ed:3+2*(q+2)=twoExtra (S (S (3+2*q)))) by (unfold twoExtra;lia).
 rewrite Ej,Ed in HR.
 set (w:=lowerGap k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) (bigToken s mm)) in *.
 set (Rr:=trailRuns (previousGaps k q) rear) in *.
 assert (Hg':g=L6K k) by (rewrite Hg;apply six_gap).
 assert (Pay:(L6K k<=g)%N) by (rewrite Hg';lia).
 destruct (lin3xm8_ser.two_series_any n q rear h a t g R Room Room2 Stop Ar TD Pay) as (Ser & T1 & Sm & U1).
 fold m k u in Ser,Sm,U1. set (il:=i0K k+(a-2)) in *.
 unfold tailSeed in Ser. rewrite Ev,Two in Ser. change (2*2-1+1) with 4 in Ser.
 destruct (turn_facts n q Room) as (_ & _ & _ & I0 & _). fold k in I0.
 destruct (index_facts k (18+4*q) 1 I0) as (_ & A4 & Xa & _ & _).
 replace (18+4*q+1) with h in A4,Xa by lia. rewrite <-Ea in A4,Xa.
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
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 destruct Ser as [Ser|(Ser & T14)].
 -destruct (lin3xs6_z_i03_walk.series_walkR 8 k g t 4 u _ R8 K Ser true (q0+PK k+2+5) d2 ltac:(lia) ltac:(lia) F2)
   as (d3 & w1 & xs & obj & len & Step & Lv & Wl & Bx & _ & I & Eq).
 set (b:=lastSide true u) in *.
 clear Hg. subst g.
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
 destruct (dead_liftR 8 k b q2 c (N.of_nat w) (p4 (upperP k)) d4 R8 R9 K ltac:(lia) C2 Cc Y64
   (lift_ok 8 (upperP k) (q2+PK k) R8 ltac:(unfold upperP,Pnx;lia))
   ltac:(rewrite nat_N_Z;lia) Af) as (e & E5 & Me).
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
 exists b,(cfgS e W' (Lpin m) t' ([S0]^^(N.to_nat G') *> den Rr 0inf)),(q2+PK k+(if b then 2 else 3)).
 split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
 split;[destruct b;lia|]. split;[destruct b;lia|].
 exists e,W',G',t'. split;[exact Me|]. split;[exact Rp'|]. split;[reflexivity|].
 refine (meter_move _ _ _ _ _ _ _ _ _ _ _ (Cost (ex_intro _ W0 (ex_intro _ G0 Rp0))) EqM).
 unfold meter,lin3e757_bound.span,startMeter,m. rewrite Span. lia.
 -destruct (lin3xs6_z_v21_walk.series_walkT 8 k _ t 4 u _ R8 K Ser true (q0+PK k+2+5) d2 ltac:(lia) ltac:(lia) F2)
   as (d3 & w1 & obj & len & Step & Ph & I & Eq).
 set (b0:=lastSide true u) in *.
 clear Hg. subst g.
 set (gl:=lin3v21_fser.leanGap k il t (L6K k)) in *.
 destruct (lin3xm8_core.lean_gap_left k il t K Lr T14) as (Gl1 & Gl2). fold gl in Gl1,Gl2.
 assert (W1:w1+6=q0+PK k+7+u*(PK k+3)+t) by lia.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 destruct (lin3xs6_z_xm8_core.lean_end_dead k b0 w1 d3 gl (N.of_nat w) K ltac:(lia) ltac:(lia) (conj Lr Gl1) Gl2
   ltac:(rewrite nat_N_Z;lia) Ph) as (d4 & e & E4 & E5 & Me).
 rewrite Wr in Me.
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E1:StepM _ (lin3e51_sweepv.objsV [lastA k gz]) _ _)
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V2)
   (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E4:StepM _ (lin3e51_sweepv.objsV [lin3e51_sweepv.OA [] gl]) _ _) (wordM_law _ _ _ _ E5))))) as [Run Cost].
 destruct (Run _ _ Rp0 (Lpin m) n0 (den Rr 0inf)) as (W' & G' & t' & Rp' & X & EqM).
 cbv beta in X.
 assert (Ob:forall r,lin3e51_sweepv.objsV [lin3e51_sweepv.OA [] gl] r=lin3d28_dd.Dd *> [S0]^^(N.to_nat gl) *> r) by reflexivity.
 rewrite <-(dead_render k w Rr),Ob,<-(Eq (trainRuns (PK k) w Rr)),<-!markers in X.
 rewrite <-(read_full k i 4 (L6K k) _ K X5),<-as_A in X.
 assert (J:plan k (tailOffset m) (turnsLeft m h-1)<>[]).
 { intro C. apply (f_equal (@length _)) in C. rewrite plan_length in C. discriminate. }
 rewrite (reset_G k _ _ J),HR in Run0.
 exists false,(cfgS e W' (Lpin m) t' ([S0]^^(N.to_nat G') *> den Rr 0inf)),(w1+PK k+5).
 split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
 split;[lia|]. split;[lia|].
 exists e,W',G',t'. split;[exact Me|]. split;[exact Rp'|]. split;[reflexivity|].
 refine (meter_move _ _ _ _ _ _ _ _ _ _ _ (Cost (ex_intro _ W0 (ex_intro _ G0 Rp0))) EqM).
 unfold meter,lin3e757_bound.span,startMeter,m. rewrite Span. lia.
Qed.
