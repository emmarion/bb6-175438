From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e105_skel lin3e51_sweepv lin3e757_bound lin3i03_walk lin3i08_pass lin3i39_series lin3i44_pass.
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
From L3 Require Import lin3e227_relay lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e223_cycle lin3e223_place lin3e221_blocks lin3e368_origin lin3e36_res lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e96_ind lin3e224_class lin3e787_stop lin3f01_trail lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3f01_guard lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
From L3 Require Import lin3e478_moves lin3e331_unit lin3e707_train lin3f11_walk lin3e216_room lin3e93_sweep lin3e709_walk lin3e707_token lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3i39_walk lin3f14_child.
Local Open Scope nat_scope.
Theorem one_series n q g :
 let k:=level n in let m:=S n in let i:=20+8*(q+2) in let t:=3+2*(q+2) in
 let h:=18+4*q in let a:=trailIndex k h in let u:=turnsLeft m h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 gates k (20+8*q+8) (S (S (3+2*q))) -> ~enables k i t -> lin3f01_guard.tailArith k q lin3e787_stop.CrossOne ->
 (L6K k<=g)%N ->
 seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\
 1<=u /\ 2*t+2*u<=cntA m false+2 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false.
Proof.
 intros k m i t h a u Room Count Gt Bad Ar Pay.
 destruct (turn_facts n q Room) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 destruct (index_facts k (18+4*q) 0 I0) as (_ & A4 & Xa & Ei & _).
 replace (18+4*q+0) with h in A4,Xa,Ei by (unfold h;lia). fold a in A4,Xa,Ei.
 assert (Ej:nextEight (20+8*q+8)=i) by (unfold i,nextEight;lia).
 assert (Ed:twoExtra (S (S (3+2*q)))=t) by (unfold t,twoExtra;lia).
 assert (Full:(4*2^pK k<=3840*Yq k (i0K k+(a-2)) (2+t))%Z).
 { rewrite J in Ei. fold i in Ei. replace (i+2*0) with i in Ei by lia.
   unfold largeExp in E. rewrite J in E. fold i t in E.
   pose proof (lin3e134_tok.Yq_i2 k K (i0K k+(a-2)) (2+t) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
   rewrite Ei in B0.
   assert (U:Yq k i (2+t)=lin3e699_pin.measured k q) by exact (lin3e699_guard.meter_formula k (q+2)).
   rewrite U in B0. cbv beta iota zeta delta [lin3f01_guard.tailArith] in Ar.
   set (y:=lin3e699_pin.measured k q) in *. clearbody y.
   set (Y1:=Yq k (i0K k+(a-2)) (2+t)) in *. clearbody Y1.
   assert (Pos:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
   set (aa:=(2^pK k)%Z) in *. clearbody aa. clear - B0 Ar Pos. lia. }
 pose proof (lin3i39_series.series_one false n q g (proj1 Room)
   ltac:(unfold pairsO;cbn [origin];fold m;lia) Gt) as S1.
 cbv zeta in S1. change (indexO false q) with (20+8*q) in S1. change (countO false q) with (3+2*q) in S1.
 rewrite Ej,Ed in S1.
 destruct (S1 Bad Full Pay) as (Ser & U1 & Sm & _).
 split;[exact Ser|]. split;[exact U1|]. split;[exact Sm|]. split;[exact A4|]. split;[exact Xa|].
 unfold h. lia.
Qed.
Theorem met_one_pinch n q Fb g R src :
 let m:=S n in let k:=level n in let i:=20+8*(q+2) in let t:=3+2*(q+2) in
 let h:=18+4*q in let a:=trailIndex k h in let u:=turnsLeft m h in
 let b:=negb (Nat.even u) in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 gates k (20+8*q+8) (S (S (3+2*q))) -> ~enables k i t ->
 lin3f01_guard.tailArith k q lin3e787_stop.CrossOne -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists dst qe c,src -[tm]->+ dst /\
  qe=sweep_size m+PK k+3+u*(PK k+3)+t /\
  (64<=qe /\ qe+4*PK k+16<=lin3e707_train.ceiling k) /\
  (b=false -> c=lin3e105_skel.rN g) /\
  (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
  lin3i44_pass.enteredM (lin3i08_pass.startMeter m Fb) m b qe c R dst.
Proof.
 intros m k i00 t h a u b Ev Two Room Room2 Gt Bad Ar U4 Pay Cap Start.
 pose proof (residue_one m Fb) as Res.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ev;reflexivity).
 destruct (one_series n q g Room Room2 Gt Bad Ar Pay) as (Ser & U1 & Sm & A4 & Xa & N).
 fold m k i00 t h a u in Ser,Sm,U1,A4,Xa,N.
 unfold tailSeed in Ser. rewrite Ev,Two in Ser. change (2*2-1+1) with 4 in Ser.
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
 destruct (lin3i03_walk.series_walkR 8 k g t 4 u _ R8 K Ser true (q0+PK k+2+5) d2 ltac:(lia) ltac:(lia) F2)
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
