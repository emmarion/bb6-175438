From BusyCoq Require BB62 Helper TM.
From L3 Require lin3x75_room lin3x75_pass lin3v21_walk lin3v21_tight lin3e213_train lin3e714_reserve lin3e92_crossz lin3d28_dd lin3e105_skel lin3e51_sweepv lin3e757_bound lin3i03_walk lin3i08_pass lin3i39_series lin3i44_pass.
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
From L3 Require Import lin3e227_relay lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e223_cycle lin3e223_place lin3e221_blocks lin3e368_origin lin3e36_res lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e96_ind lin3e224_class lin3e787_stop lin3f01_trail lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3f01_guard lin3e93_sweep lin3f01_tight lin3e92_crossz lin3f10_stage.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
From L3 Require Import lin3e478_moves lin3e331_unit lin3e707_train lin3f11_walk lin3e216_room lin3e93_sweep lin3e709_walk lin3e707_token lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3i39_walk lin3f14_child.
Local Open Scope nat_scope.
From L3 Require Import lin3e707_cost lin3f10_stage lin3v21_tight lin3e93_sweep.
Local Open Scope nat_scope.
(* lin3xp1_pass: THE PINCH'S CROSSONE PASS WITH ANY TRAIL HEAD (slack, full or lean), EVEN turns.  No bound on R besides the refused crossing itself.
   Proof text: lin3v16_one.one_series / met_one_pinch (pinch start, slack and full heads) and the lean half of lin3x75_pass.pass_oneS_odd (line, 129).
   The pinch starts in the other phase than the line, so the pinch's EVEN turns are the line's ODD ones: the register meets the lean unit as K1 and leaves its end as KE, residue 3. *)
Theorem one_series_any n q g :
 let k:=level n in let m:=S n in let i:=20+8*(q+2) in let t:=3+2*(q+2) in
 let h:=18+4*q in let a:=trailIndex k h in let u:=turnsLeft m h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 gates k (20+8*q+8) (S (S (3+2*q))) -> ~enables k i t ->
 (L6K k<=g)%N -> (3*p4 (upperP k)<=Z.of_N g+2)%Z ->
 (seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) \/
  seriesT k (lin3x75_pass.leanGap k (i0K k+(a-2)) t g) t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\ (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z) /\
 1<=u /\ 2*t+2*u<=cntA m false+2 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false.
Proof.
 intros k m i t h a u Room Count Gt Bad Pay Pay3.
 destruct (turn_facts n q Room) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 destruct (index_facts k (18+4*q) 0 I0) as (_ & A4 & Xa & Ei & _).
 replace (18+4*q+0) with h in A4,Xa,Ei by (unfold h;lia). fold a in A4,Xa,Ei.
 assert (Ej:nextEight (20+8*q+8)=i) by (unfold i,nextEight;lia).
 assert (Ed:twoExtra (S (S (3+2*q)))=t) by (unfold t,twoExtra;lia).
 pose proof (lin3x75_pass.series_one_any false n q g (proj1 Room)
   ltac:(unfold pairsO;cbn [origin];fold m;lia) Gt) as S1.
 cbv zeta in S1. change (indexO false q) with (20+8*q) in S1. change (countO false q) with (3+2*q) in S1.
 rewrite Ej,Ed in S1.
 destruct (S1 Bad Pay Pay3) as (Ser & U1 & Sm & _).
 split;[exact Ser|]. split;[exact U1|]. split;[exact Sm|]. split;[exact A4|]. split;[exact Xa|].
 unfold h. lia.
Qed.
Theorem one_pass_even n q Fb g R src :
 let m:=S n in let k:=level n in let i:=20+8*(q+2) in let t:=3+2*(q+2) in
 let h:=18+4*q in let a:=trailIndex k h in let u:=turnsLeft m h in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 gates k (20+8*q+8) (S (S (3+2*q))) -> ~enables k i t ->
 Nat.even u=true -> 4<=u ->
 (L6K k<=g)%N -> (4*p4 (upperP k)<=Z.of_N g<=32*p4 (upperP k))%Z -> lin3e105_skel.rN g=3 ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists dst qe,src -[tm]->+ dst /\
  qe=sweep_size m+PK k+3+u*(PK k+3)+t /\
  (64<=qe /\ qe+4*PK k+16<=lin3e707_train.ceiling k) /\
  lin3i44_pass.enteredM (lin3i08_pass.startMeter m Fb) m false qe 3 R dst.
Proof.
 intros m k i00 t h a u Ev Two Room Room2 Gt Bad Pr U4 Pay (Clo & Chi) Rg Start.
 pose proof (residue_one m Fb) as Res.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ev;reflexivity).
 assert (Fp:(64<=p4 (upperP k))%Z).
 { pose proof (proj1 (large_scale k K)) as B0. pose proof (compare_p4 3 (upperP k) ltac:(unfold upperP,Pnx,PK;lia)) as B1. change (p4 3) with 64%Z in B1. exact B1. }
 destruct (one_series_any n q g Room Room2 Gt Bad Pay ltac:(fold k;clear - Clo Fp;lia)) as (Ser & U1 & Sm & A4 & Xa & N).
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
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 destruct Ser as [Ser|(SerT & T14)].
 {
 destruct (lin3i03_walk.series_walkR 8 k g t 4 u _ R8 K Ser true (q0+PK k+2+5) d2 ltac:(lia) ltac:(lia) F2)
   as (d3 & w1 & xs & obj & len & Step & Lv & Wl & Bx & _ & I & Eq).
 change (lastSide true u) with (negb (Nat.even u)) in Lv,I. rewrite Pr in Lv,I. cbn [negb] in Lv,I. set (b:=false) in *.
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
 exists (cfgS e W' (Lpin m) t' ([S0]^^(N.to_nat G') *> den R 0inf)),(w1+length xs+1).
 split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
 split;[unfold b in I;lia|]. split;[unfold b in I;lia|].
 unfold resE,b in Me. rewrite Rg in Me.
 exists e,W',G',t'. split;[exact Me|]. split;[exact Rp'|]. split;[reflexivity|].
 refine (meter_move _ _ _ _ _ _ _ _ _ _ _ (Cost (ex_intro _ W0 (ex_intro _ G0 Rp0))) EqM).
 unfold meter,lin3e757_bound.span,lin3i08_pass.startMeter,m. rewrite Span. lia.
 }
 destruct (lin3v21_walk.series_walkT 8 k _ t 4 u _ R8 K SerT true (q0+PK k+2+5) d2 ltac:(lia) ltac:(lia) F2)
   as (d3 & w1 & obj & len & Step & Ph & I & Eq).
 change (lastSide true u) with (negb (Nat.even u)) in Ph. rewrite Pr in Ph. cbn [negb phase_r] in Ph.
 set (gl:=lin3x75_pass.leanGap k (i0K k+(a-2)) t g) in *.
 assert (Gl:(3*p4 (upperP k)<=Z.of_N gl<=Z.of_N g)%Z /\ lin3e105_skel.rN gl=3).
 { destruct (lin3x75_pass.price_one false n q (proj1 Room) ltac:(unfold pairsO;cbn [origin];fold m;lia) Gt) as (Ex & Price).
   { change (indexO false q) with (20+8*q). change (countO false q) with (3+2*q).
     replace (nextEight (20+8*q+8)) with i00 by (unfold i00,nextEight;lia).
     replace (twoExtra (S (S (3+2*q)))) with t by (unfold t,twoExtra;lia). exact Bad. }
   change (countO false q) with (3+2*q) in Ex,Price. replace (twoExtra (S (S (3+2*q)))) with t in Ex,Price by (unfold t,twoExtra;lia).
   change (lin3h94_tail.trailIndexO (level n) false (pairsO false q)) with a in Ex,Price. fold k in Ex,Price.
   pose proof (lin3x75_room.refused_token k _ t K ltac:(unfold t;lia) Ex Price) as Ct. rewrite lin3x75_room.cap_small in Ct.
   pose proof (Z.mul_div_le (tokJ k (i0K k+(a-2)+2) (t+2)-14) 3 ltac:(lia)) as Dv.
   assert (D0':(0<=(tokJ k (i0K k+(a-2)+2) (t+2)-14)/3)%Z) by (apply Z.div_pos;lia).
   pose proof (lin3e216_room.compare_p4 (PK k+4) (upperP k) ltac:(unfold upperP,Pnx;lia)) as U.
   replace (PK k+4) with (S (S (S (S (PK k))))) in U by lia. rewrite !lin3e213_train.fourS in U.
   unfold gl,lin3x75_pass.leanGap. split;[rewrite Z2N.id by lia;lia|]. rewrite lin3v21_tight.gap_res by lia. exact Rg. }
 destruct Gl as ((Gl0 & Gl1) & Gl2).
 pose proof (lin3e714_reserve.lift_reserve 8 (p4 (PK k)) (p4 (upperP k)) _ _ _ _ _ ltac:(lia) ltac:(lia) ltac:(lia)
   (lift_ok 8 (upperP k) w1 R8 ltac:(unfold upperP,Pnx;lia)) Ph) as P9.
 assert (Wc:w1<=lin3e707_train.ceiling k) by lia.
 pose proof (small_cost (P0K k) w1 ltac:(lia) Wc) as Va.
 destruct (lin3f10_guard.end_r 9 (p4 (upperP k)) K1 0 w1 d3 gl KE 1 (2+w1) ltac:(unfold lin3f10_guard.rOK;lia)
   ltac:(lia) ltac:(lia) ltac:(discriminate) P9 ltac:(lia) ltac:(lia) eq_refl) as (e & E4 & Me).
 rewrite Gl2 in Me.
 assert (E4':vobj d3 (lin3e51_sweepv.OA [] gl)=Some e) by exact E4.
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E1:StepM _ (lin3e51_sweepv.objsV [lastA k gz]) _ _)
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V2)
   (StepM_trans _ _ _ _ _ _ _ Step (fullM_motion _ _ _ _ E4')))) as [Run Cost].
 destruct (Run _ _ Rp0 (Lpin m) n0 (den R 0inf)) as (W' & G' & t' & Rp' & X & EqM).
 cbv beta in X.
 rewrite lin3x75_pass.end_obj,<-(Eq R),<-!markers in X.
 rewrite <-(read_full k i 4 (L6K k) _ K X5),<-as_A in X.
 assert (J:plan k (tailOffset m) (turnsLeft m h-1)<>[]).
 { intro C. apply (f_equal (@length _)) in C. rewrite plan_length in C. discriminate. }
 rewrite (reset_G k _ _ J) in Run0.
 exists (cfgS e W' (Lpin m) t' ([S0]^^(N.to_nat G') *> den R 0inf)),(2+w1).
 split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
 split;[lia|]. split;[lia|].
 exists e,W',G',t'. split;[exact Me|]. split;[exact Rp'|]. split;[reflexivity|].
 refine (meter_move _ _ _ _ _ _ _ _ _ _ _ (Cost (ex_intro _ W0 (ex_intro _ G0 Rp0))) EqM).
 unfold meter,lin3e757_bound.span,lin3i08_pass.startMeter,m. rewrite Span. lia.
Qed.
