From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e134_tok lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e223_token lin3e224_class lin3e227_relay lin3e35_kap lin3e368_origin lin3e395_band lin3e699_guard lin3e699_pin lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e787_stop lin3e83_law lin3e91_chain lin3f01_enter lin3f01_guard lin3f01_site lin3f02_child lin3f27_link lin3h05_origin lin3h94_fold lin3h94_tail lin3h96_gap lin3h97_link lin3i03_fold lin3i03_front lin3i03_lead lin3i03_meter lin3i08_root lin3r_rules.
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
From L3 Require Import lin3e227_relay lin3e712_rest lin3e134_tok lin3e137_cnt lin3e223_token lin3e223_cycle lin3e223_place lin3e221_blocks lin3e368_origin lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e224_class lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3f01_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits measured.
From L3 Require Import lin3e705_end lin3f01_site lin3f01_guard lin3f02_child lin3e707_token lin3e714_train lin3e715_saved lin3e699_guard lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque previousGaps.
From L3 Require Import lin3e20_zone lin3e223_place lin3e705_end lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3e712_rest lin3e714_train lin3e715_saved lin3f02_child lin3i03_meter lin3i03_front lin3i08_root lin3i03_fold lin3i03_lead lin3h05_origin lin3h94_tail lin3h94_fold.
Local Open Scope nat_scope.
From L3 Require lin3e92_inv lin3h96_series lin3w24_room lin3e36_res lin3e79_pop lin3e451_pairs lin3e330_five lin3e760_fold lin3e332_append lin3h94_lead lin3e758_meter lin3e51_sweepv lin3e20_den lin3e707_train lin3e707_cost lin3f14_child lin3xe0_num lin3h96_gap lin3i16_three.
From L3 Require Import lin3e36_res lin3e108_l1s lin3e96_ind lin3e331_unit lin3e707_train lin3e707_cost lin3f10_guard lin3f10_stage lin3e709_walk lin3h96_walk lin3e93_sweep lin3e37_lean lin3e17_val lin3f14_child lin3e707_start lin3e111_marg.
From L3 Require Import lin3e216_room lin3e105_skel lin3e714_reserve lin3e0_fastphi lin3b1_jump lin3xe0_step lin3xe0_trail lin3xe0_site lin3xe0_walk.
Local Open Scope nat_scope.
(* lin3xe0_read: FROM THE TAIL OF A LATE CrossTwo STOP TO THE FRONT FE, size as in lin3v14_cross.qeCrossF (fold, metered) *)
Theorem met_final_late n Fb h a (objs:list obL) R c :
 let m:=S n in let k:=level n in
 Nat.even m=true -> leftCount m=1 ->
 firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 TrL k (a+2*turnsLeft m h) (tailSeed m+1) (L6K k) objs R (lin3e451_pairs.residual k (a+2*turnsLeft m h) (leftCount m) (Lres m Fb)) c ->
 exists dst,c -[tm]->+ dst /\ lin3e760_fold.metFold m Fb (tailSeed m+1) (L6K k) (runsL k objs R) dst.
Proof.
 intros m k E One I N Start.
 pose proof (terminal_indexO false n h a I N One) as Z.
 pose proof (final_expO false m E One) as Exp. cbv zeta in Exp.
 fold m in Z. change (turnsLeftO false m h) with (turnsLeft m h) in Z. fold k m in Start. rewrite Z,One in Start.
 unfold lin3e451_pairs.residual in Start. cbn [seq map] in Start.
 rewrite (proj1 (lin3e79_pop.chk_shift k (nnL m) ltac:(unfold k,level;lia))) in Start.
 pose proof (lin3e330_five.retain_single m Fb (tailSeed m+1) (L6K k) (runsL k objs R) c E ltac:(lia) Start) as H.
 exact (lin3e760_fold.met_singleton_fold m Fb (tailSeed m+1) _ _ _ E Exp H).
Qed.
Theorem met_front_late n Fb Rr src :
 let m:=S n in let k:=level n in
 Nat.even m=true -> leftCount m=1 ->
 lin3e760_fold.metFold m Fb (tailSeed m+1) (L6K k) Rr src ->
 exists dst,src -[tm]->* dst /\ frontM (lin3e395_band.initial_width m Fb) m Fb Rr dst.
Proof.
 intros m k E L F.
 unfold tailSeed in F. rewrite E,L in F.
 destruct F as (W & u0 & A & -> & Mt).
 destruct (lin3h94_lead.lead_passO false m Fb E L) as (d & P & D).
 destruct (trainM_ok _ _ _ P) as [H Cost].
 destruct (H _ _ A (Lpin m) u0 (den Rr 0inf)) as (W' & G' & u & V & Y & Eq).
 unfold front in Y. rewrite <- markers in Y.
 eexists. split;[exact Y|].
 exists d,W',G',u. split;[exact (conj P D)|]. split;[exact V|]. split;[reflexivity|].
 exact (lin3e758_meter.meter_move _ _ _ _ _ _ _ _ _ _ Mt (Cost (ex_intro _ W (ex_intro _ _ A))) Eq).
Qed.

Lemma short_den k w O : den (shortTrain k w O) 0inf=lin3e51_sweepv.objsV [lin3e51_sweepv.OA (dtsN (PK k-1)) (N.of_nat w)] (den O 0inf).
Proof. unfold shortTrain. rewrite lin3e20_den.trainRunsN_den. reflexivity. Qed.

Theorem late_trailS n Fb nt u os T w O :
 let k:=level n in let m:=S n in
 7<=k -> Nat.even m=true -> leftCount m=1 ->
 seriesL k nt (tailSeed m+1) u os -> 4<=u<=P0K k -> nt<=P0K k ->
 (2*p4 (upperP k)<=Z.of_nat w<=64*p4 (upperP k))%Z ->
 (let d:=(T-14)/3 in let df:=4*d+12-Z.of_N (L6K k) in let g:=6*Z.of_N (LpN (PK k-1))-4*df+12 in
  3*d=T-14 /\ (p4 (P0K k)<=3*df-12<=64*p4 (PK k)) /\ (p4 (P0K k)<=g<=64*p4 (PK k)) /\ g mod 4=2 /\
  6*p4 (PK k)<T /\ (3*df-12) mod 4=2)%Z ->
 forall d0,frontP m Fb d0 ->
 exists obj len e q,StepM d0 obj len e /\
  q=2*PK k+7+u*(PK k+3)+nt /\
  deadR 9 (p4 (upperP k)) false q (lin3e105_skel.rN (N.of_nat w)) e /\
  den (runsL k os (lateObj k T (L6K k) (6*lin3e0_fastphi.LpF (PK k-1))%N (shortTrain k w O))) 0inf=obj (den O 0inf).
Proof.
 intros k m K7 Ev Lc Ser (U4 & Ub) Tb (Wlo & Whi) Win d0 [P D0].
 change (S m+2) with k in D0.
 assert (K:3<=k) by lia.
 assert (Ts:tailSeed m=2) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser. cbv zeta in Win. destruct Win as (D3 & (E1 & E2) & (G1 & G2) & Gm & T6 & Em).
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (Sb:(Z.of_N (L6K k)=8*p4 (PK k)-2)%Z).
 { pose proof (lin3w24_room.six_value k) as Sx. rewrite (lin3xe0_num.p4PK k) by exact K7. lia. }
 set (df:=(4*((T-14)/3)+12-Z.of_N (L6K k))%Z) in *.
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (C:PK k+7+u*(PK k+3)+nt+2<=lin3e707_train.ceiling k+(2+1)).
 { unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). nia. }
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 assert (X1:broad k (Z.to_N (T-2))) by (unfold broad;rewrite Z2N.id by lia;lia).
 assert (X3:broad k (Z.to_N (3*df-12))) by (unfold broad;rewrite Z2N.id by lia;lia).
 assert (Res:forall z,(0<=z)%Z -> (z mod 4=2)%Z -> rN (Z.to_N z)=2).
 { intros z Z0 Zm. unfold lin3e105_skel.rN. replace (Z.to_N z mod 4)%N with (Z.to_N (z mod 4)) by (rewrite Z2N.inj_mod by lia;reflexivity). rewrite Zm. reflexivity. }
 assert (Xr:rN (Z.to_N (3*df-12))=2) by (apply Res;lia).
 destruct (series_walkL 8 k nt _ u os T (shortTrain k w O) R8 K Ser ltac:(lia) ltac:(fold df;lia) X1 X3 Xr false (PK k+7) d0
   ltac:(unfold PK;lia) C D1) as (d1 & w1 & obj & len & Step & Lv & I & Eq).
 set (b:=lastSide false u) in *.
 set (g:=(6*Z.of_N (LpN (PK k-1))-4*df+12)%Z) in *.
 assert (Eg:lateGap k T (L6K k)=Z.to_N g).
 { unfold lateGap. fold df. unfold g. f_equal. rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z. lia. }
 rewrite Eg in Eq.
 assert (Gz:Z.of_N (Z.to_N g)=g) by (apply Z2N.id;lia).
 assert (Gr:rN (Z.to_N g)=2) by (apply Res;lia).
 assert (W1:w1=PK k+3+u*(PK k+3)+nt) by lia. clear I.
 assert (C2:w1+2*PK k+8<=lin3e707_train.ceiling k).
 { rewrite W1. unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). nia. }
 pose proof (small_cost (P0K k) w1 ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C2;lia)) as Sc1.
 pose proof (small_cost (P0K k) (w1+2*PK k+7) ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C2;lia)) as Sc2.
 assert (Bm:forall x,x<=w1+2*PK k+7 -> (BQ x<=p4 (P0K k))%Z).
 { intros x Hx. apply small_cost;[lia|]. unfold lin3e707_train.ceiling in C2. lia. }
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 assert (Mu:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (W2:5*PK k+15<=w1) by lia.
 assert (Fin:exists e1 e,vend d1 true (Z.to_N g)=Some e1 /\ vobj e1 (lin3e51_sweepv.OA (dtsN (PK k-1)) (N.of_nat w))=Some e /\
   margin 9 (p4 (upperP k)) KV 1 (w1+PK k+4) (rN (N.of_nat w)) e).
 { assert (PKb:PK k=2*P0K k+2) by reflexivity.
   destruct b;cbn [phase_r] in Lv.
   - destruct (end_r 8 (p4 (PK k)) KE 1 w1 d1 (Z.to_N g) KV 1 (3+w1) R8 ltac:(lia) ltac:(lia) ltac:(discriminate) Lv
       ltac:(rewrite Gz;pose proof (Bm w1 ltac:(lia));lia) ltac:(rewrite Gz;lia) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1.
     destruct (dead_shortV 8 k (PK k-1) (3+w1) (N.of_nat w) (p4 (upperP k)) e1 R8 R9 K ltac:(lia) ltac:(lia) ltac:(lia) Y64
       (lift_ok 8 (upperP k) (3+w1+(PK k-1-1)) R8 ltac:(unfold upperP,Pnx;lia))
       ltac:(rewrite nat_N_Z;pose proof (Bm (3+w1+(PK k-1-1)) ltac:(lia));lia) M1) as (e & V & M).
     exists e1,e. split;[exact V1|]. split;[exact V|]. replace (w1+PK k+4) with (3+w1+(PK k-1)+2) by lia. exact M.
   - destruct (end_r 8 (p4 (PK k)) K1 0 w1 d1 (Z.to_N g) KE 1 (2+w1) R8 ltac:(lia) ltac:(lia) ltac:(discriminate) Lv
       ltac:(rewrite Gz;pose proof (Bm w1 ltac:(lia));lia) ltac:(rewrite Gz;lia) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1.
     destruct (dead_shortE 8 k (PK k-1) (2+w1) (N.of_nat w) (p4 (upperP k)) e1 R8 R9 K ltac:(lia) ltac:(lia) Y64
       (lift_ok 8 (upperP k) (2+w1+(PK k-1)) R8 ltac:(unfold upperP,Pnx;lia))
       ltac:(rewrite nat_N_Z;pose proof (Bm (2+w1+(PK k-1)) ltac:(lia));lia) M1) as (e & V & M).
     exists e1,e. split;[exact V1|]. split;[exact V|]. replace (w1+PK k+4) with (2+w1+(PK k-1)+3) by lia. exact M. }
 destruct Fin as (e1 & e & V1 & V & M).
 assert (V0:vobj d1 (lin3e51_sweepv.OA [] (Z.to_N g))=Some e1) by exact V1.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ V0) (fullM_motion _ _ _ _ V))) as Run.
 do 2 eexists. exists e,(w1+PK k+4).
 split;[exact Run|]. split;[rewrite W1;lia|]. split;[exact M|].
 rewrite Eq,short_den. reflexivity.
Qed.

Theorem late_site_reading n q rear src :
 let m:=S n in let k:=level n in let d:=twoExtra (S (S (3+2*q))) in
 let j:=nextEight (20+8*q+8) in
 let u:=turnsLeft m (S (18+4*q)) in let gs:=previousGaps k q in
 k mod 4=3 -> 7<=k ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 gates k (20+8*q+8) (S (S (3+2*q))) -> enables k j d ->
 lateBand k q ->
 4<=u ->
 Forall (taggedGap (upperP k)) gs ->
 2*PK k+8+u*(PK k+3)+S d+length gs<=limit (upperP k) ->
 gs<>[] ->
 lateSite n q rear src ->
 exists dst qq,src -[tm]->+ dst /\
  qq+1=2*PK k+7+u*(PK k+3)+S d+length gs /\
  metAt (lin3e395_band.initial_width m (Fb1R m)) m (lin3h97_link.frontS 9 (upperP k) lin3f27_link.FE qq) (den rear) dst.
Proof.
 intros m k d j u gs K4 K7 Room Room2 Gt En (Bd1 & Bd2) U4 Tg Lim Ne (s & mm & CD & At & Ser).
 fold k in CD.
 destruct (lin3i16_three.three_left n K4) as (Ev & One). fold m in Ev,One.
 assert (K:3<=k) by lia.
 destruct (lin3h96_gap.crossing_gap k _ _ s mm K Gt En CD) as (Wb & Wr).
 assert (Ej:firstIndex false (18+4*q)=j) by (unfold j,firstIndex,origin,nextEight;lia).
 assert (Ed:3+2*(q+2)=d) by (unfold d,twoExtra;lia).
 rewrite Ej,Ed in At. rewrite Ed in Ser.
 set (w:=lowerGap k j d (bigToken s mm)) in *.
 set (O:=trailRuns gs rear) in *.
 destruct (turn_facts n q Room) as (_ & J & E & I0 & _). fold k in J,E,I0.
 destruct (index_facts k (18+4*q) 1 I0) as (_ & A4 & X & Ei & _).
 replace (18+4*q+1) with (S (18+4*q)) in A4,X,Ei by lia.
 set (h:=S (18+4*q)) in *. set (a:=trailIndex k h) in *. set (i:=i0K k+(a-2)) in *.
 assert (N0:2*h+4<=cntA m false) by (unfold h;lia).
 destruct (met_final_late n (Fb1R m) h a _ _ src Ev One X N0 At) as (c2 & R2 & F).
 destruct (met_front_late n (Fb1R m) _ c2 Ev One F) as (mid & R3 & Fr).
 clear At F.
 set (T:=tokJ k (i+2) (S d+2)) in *.
 assert (Ub:u<=P0K k).
 { pose proof (lin3h96_series.count_smallO false n) as Cs. fold m k in Cs. destruct (turns_spec m h N0) as (_ & T0). fold h u in T0. lia. }
 assert (Db:S d<=P0K k).
 { pose proof (lin3h96_series.count_smallO false n) as Cs. fold m k in Cs. lia. }
 assert (Win:(let d:=(T-14)/3 in let df:=4*d+12-Z.of_N (L6K k) in let g:=6*Z.of_N (LpN (PK k-1))-4*df+12 in
  3*d=T-14 /\ (p4 (P0K k)<=3*df-12<=64*p4 (PK k)) /\ (p4 (P0K k)<=g<=64*p4 (PK k)) /\ g mod 4=2 /\
  6*p4 (PK k)<T /\ (3*df-12) mod 4=2)%Z).
 { unfold largeExp in E. rewrite J in E.
   assert (Eij:i=20+8*(q+2)) by (unfold i,firstIndex,origin in *;lia).
   assert (Y2:Yq k (i+2) (S d+2)=(1021*lin3e699_pin.measured k q)%Z).
   { assert (U:Yq k (20+8*(q+2)) (2+(3+2*(q+2)))=lin3e699_pin.measured k q) by exact (lin3e699_guard.meter_formula k (q+2)).
     rewrite Eij,<-Ed.
     pose proof (lin3e134_tok.Yq_i2 k K (20+8*(q+2)) (S (2+(3+2*(q+2)))) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
     pose proof (lin3e134_tok.Yq_j1 k K (20+8*(q+2)) (2+(3+2*(q+2))) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
     replace (S (3+2*(q+2))+2) with (S (2+(3+2*(q+2)))) by lia. lia. }
   pose proof (lin3xe0_num.late_window k K7 (i+2) (S d+2) ltac:(lia) ltac:(rewrite Eij;unfold lin3e92_inv.expOK;lia)
     ltac:(rewrite Y2;exact (conj Bd1 Bd2))) as W. cbv zeta in W. fold T in W. cbv zeta. tauto. }
 set (Qe:=fun e:sst=>deadR 9 (p4 (upperP k)) false (2*PK k+7+u*(PK k+3)+S d) 3 e).
 assert (St:forall s0,frontP m (Fb1R m) s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (runsL k (lateObjs n h a (S d)) (lateObj k T (L6K k) (6*lin3e0_fastphi.LpF (PK k-1))%N (shortTrain k w O))) 0inf=ob (den O 0inf)).
 { intros s0 F0.
   destruct (late_trailS n (Fb1R m) (S d) u _ T w O K7 Ev One Ser (conj U4 Ub) Db Wb Win s0 F0) as (obj & len & e & qe & S1 & Eq & De & Dn).
   assert (Wr2:lin3e105_skel.rN (N.of_nat w)=3) by exact Wr. rewrite Eq,Wr2 in De. exists obj,len,e. exact (conj S1 (conj De Dn)). }
 destruct (met_step _ m (frontP m (Fb1R m)) Qe _ (den O) mid St Fr) as (c4 & R4 & Pa).
 pose proof (proj1 (lin3e707_token.large_scale k K)) as Big.
 assert (P0:128<=upperP (S m+2)).
 { change (S m+2) with k. unfold upperP,Pnx,PK. lia. }
 set (qq:=2*PK k+7+u*(PK k+3)+S d) in *.
 assert (Q64:64<=qq) by (unfold qq,PK;lia).
 change (upperP k) with (upperP (S m+2)) in Tg,Lim.
 destruct gs as [|g gs'] eqn:Eg;[exfalso;exact (Ne eq_refl)|].
 inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
 destruct (met_turn _ m qq g gs' rear c4 P0 Tg1 Q64 ltac:(lia) Pa) as (d1 & R5 & Pa1).
 destruct (met_gaps _ m qq gs' rear d1 P0 Tg2 Q64 ltac:(lia) Pa1) as (d2 & R6 & Pa2).
 exists d2,(qq+length gs').
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4) (evstep_trans _ _ _ _ R5 R6))|].
 split;[lia|]. exact Pa2.
Qed.
