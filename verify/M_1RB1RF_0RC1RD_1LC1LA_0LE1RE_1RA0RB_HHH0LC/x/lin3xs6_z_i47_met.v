(* lin3xs6_z_i47_met: lin3i47_met WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i47_met. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e137_cnt lin3e196_train lin3e20_zone lin3e216_room lin3e221_loop lin3e223_place lin3e331_unit lin3e332_append lin3e35_kap lin3e36_res lin3e37_lean lin3e455_op lin3e456_mar lin3e457_read lin3e478_moves lin3e51_sweepv lin3e700_space lin3e705_end lin3e705_gate lin3e707_token lin3e707_train lin3e709_walk lin3e710_exact lin3e757_bound lin3e758_meter lin3xs6_z_e758_meter lin3e93_sweep lin3e96_ind lin3f01_trail lin3f10_guard lin3xs6_z_f10_guard lin3f14_child lin3xs6_z_f14_child lin3h96_series lin3i03_meter lin3i03_walk lin3xs6_z_i03_walk lin3i05_pinch lin3i05_res lin3i05_unit lin3xs6_z_i05_unit lin3i08_pass lin3xs6_z_i08_pass lin3i39_walk lin3xs6_z_i39_walk lin3i44_pass lin3xs6_z_i44_pass lin3i45_ascent lin3i47_cap lin3i47_series lin3r_rules.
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
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e223_place lin3e36_res lin3e35_kap lin3e700_space lin3e705_end lin3e96_ind lin3f01_trail lin3e93_sweep.
From L3 Require Import lin3e478_moves lin3e331_unit lin3e707_train lin3e216_room lin3e93_sweep lin3e709_walk lin3e707_token lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3e700_space lin3f10_guard lin3xs6_z_f10_guard lin3i05_pinch lin3i05_unit lin3xs6_z_i05_unit lin3i05_res lin3e758_meter lin3xs6_z_e758_meter lin3i03_meter lin3i39_walk lin3xs6_z_i39_walk lin3e705_gate lin3e710_exact lin3i45_ascent lin3f14_child lin3xs6_z_f14_child lin3i47_cap lin3i47_series.
From L3 Require Import lin3i47_met.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem met_wide_pass n q Fb g R src :
 let m:=S n in let k:=level n in let u:=turnsLeft m (tailPairs q) in
 let b:=negb (Nat.even u) in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 wideLift k (20+8*(q+2)) (3+2*(q+2)) -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 tailAt n (Lres m Fb) (tailPairs q) (tailBase k q) (tailWait q) g R src ->
 exists dst qe c,src -[tm]->+ dst /\
  qe=sweep_size m+PK k+3+u*(PK k+3)+tailWait q /\
  64<=qe<=lin3e707_train.ceiling k /\
  (b=false -> c=lin3e105_skel.rN g) /\
  (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
  lin3xs6_z_i44_pass.enteredM (lin3i08_pass.startMeter m Fb) m b qe c R dst.
Proof.
 intros m k u b Ev Two Room Room2 Lift U4 Pay Cap Start.
 pose proof (residue_one m Fb) as Res.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ev;reflexivity).
 destruct (wide_series n q g Room Room2 Lift Pay) as (Ser & T1 & Sm & U1 & A4 & Xa & N).
 fold m k u in Ser,Sm,U1,A4,Xa,N.
 unfold tailSeed in Ser. rewrite Ev,Two in Ser. change (2*2-1+1) with 4 in Ser.
 set (h:=tailPairs q) in *. set (a:=tailBase k q) in *. set (t:=tailWait q) in *.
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
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 pose proof (proj1 (proj1 (last_gap k K))) as Glo.
 destruct (gap_entryR 8 k b w1 xs g (p4 (upperP k)) d3 R8 R9 K ltac:(lia) ltac:(destruct b;lia) Bx Up
   (lift_ok 8 (upperP k) w1 R8 ltac:(unfold upperP,Pnx;lia))
   ltac:(lia) Lv) as (e & V4 & Me).
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E1:StepM _ (lin3e51_sweepv.objsV [lastA k gz]) _ _)
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V2)
   (StepM_trans _ _ _ _ _ _ _ Step (trainM_ok _ _ _ V4)))) as [Run Cost].
 destruct (Run _ _ Rp0 (Lpin m) n0 (den R 0inf)) as (W' & G' & t' & Rp' & X & EqM).
 cbv beta in X.
 rewrite <-!markers,<-(Eq R) in X.
 rewrite <-(read_full k i 4 (L6K k) _ K X5),<-as_A in X.
 assert (J:plan k (tailOffset m) (turnsLeft m h-1)<>[]).
 { intro C. apply (f_equal (@length _)) in C. rewrite plan_length in C. discriminate. }
 rewrite (reset_G k _ _ J) in Run0.
 exists (cfgS e W' (Lpin m) t' ([S0]^^(N.to_nat G') *> den R 0inf)),(w1+length xs+(if b then 0 else 1)),(resE b xs g).
 split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
 split;[destruct b;lia|]. split;[destruct b;lia|].
 split;[unfold resE;destruct b;[discriminate|reflexivity]|].
 split;[unfold resE;destruct b;[destruct xs|];auto|].
 exists e,W',G',t'. split;[exact Me|]. split;[exact Rp'|]. split;[reflexivity|].
 refine (meter_move _ _ _ _ _ _ _ _ _ _ _ (Cost (ex_intro _ W0 (ex_intro _ G0 Rp0))) EqM).
 unfold meter,lin3e757_bound.span,lin3i08_pass.startMeter,m. rewrite Span. lia.
Qed.
Theorem met_wide_trail n q Fb R src :
 let m:=S n in let k:=level n in let u:=turnsLeft m (tailPairs q) in
 let b:=negb (Nat.even u) in let g:=externalGap k q in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 wideLift k (20+8*(q+2)) (3+2*(q+2)) -> 4<=u -> (L6K k<=g)%N ->
 tailAt n (Lres m Fb) (tailPairs q) (tailBase k q) (tailWait q) g R src ->
 exists dst qe c,src -[tm]->+ dst /\
  qe=sweep_size m+PK k+3+u*(PK k+3)+tailWait q /\
  64<=qe<=lin3e707_train.ceiling k /\
  (b=false -> c=lin3e105_skel.rN g) /\
  (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
  lin3xs6_z_i44_pass.enteredM (lin3i08_pass.startMeter m Fb) m b qe c R dst.
Proof.
 intros m k u b g Ev Two Room Room2 Lift U4 Pay Start.
 assert (K:3<=k) by (unfold k,level;lia).
 exact (met_wide_pass n q Fb g R src Ev Two Room Room2 Lift U4 Pay (wide_cap k q K Lift) Start).
Qed.
