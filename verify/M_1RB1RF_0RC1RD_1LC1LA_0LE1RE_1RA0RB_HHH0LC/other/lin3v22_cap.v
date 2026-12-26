From L3 Require lin3e112_cls lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e225_path lin3e226_space lin3e240_guard lin3e257_measured lin3e35_kap lin3e41_tow lin3e584_plan lin3e584_row lin3e653_start lin3e668_law lin3e671_law lin3e687_row lin3e699_guard lin3e705_end lin3e714_train lin3e768_choose lin3e93_sweep lin3f27_fold lin3f27_link lin3f34_entry lin3f34_rows lin3f77_gap lin3f81_top lin3f83_class lin3h21_entry lin3i25_sizes lin3i48_shape lin3i49_rows lin3v05_band lin3v05_end lin3v05_step lin3v06_coarse lin3v06_grow lin3v17_cstep lin3v17_lopen lin3v17_lsize lin3v19_floor lin3v19_hbot lin3v19_hchild lin3v19_hstep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e668_law lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e137_cnt lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalCall := lin3e668_law.finalCall.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rearRows := lin3f34_entry.rearRows.
Local Notation baseH := lin3v19_hbot.baseH.
Local Notation upperP := lin3e223_place.upperP.
Local Transparent lin3f27_link.rowGrow lin3e668_law.finalCall lin3e223_place.upperP.
Lemma behind_above k z : lin3f34_rows.behindRows k z=lin3i48_shape.aboveRows k z.
Proof.
 induction z as [|z IH];[reflexivity|].
 unfold lin3f34_rows.behindRows in *. rewrite List.seq_S,List.map_app,IH. reflexivity.
Qed.
Lemma rear_is_above k z : k=z+7 -> lin3e768_choose.extra k=false ->
 rearRows k z=lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z.
Proof.
 intros K E. unfold lin3f34_entry.rearRows. cbv zeta. rewrite E.
 replace (k-7-z) with 0 by lia.
 change (lin3f34_rows.shiftRows k z 0) with (@nil lin3f27_fold.rowD).
 rewrite List.app_nil_r,behind_above. reflexivity.
Qed.
Lemma rear_grow n z :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in let T2:=S (m-x) in
 k=z+7 -> lin3e768_choose.extra k=false ->
 T2*(P2+3)+x/2+3*P2+10+rowsGrow (rearRows k z)<=(S (S q)-C)*(P+3)+8*dP (profile k (S z)).
Proof.
 intros k q C P P2 m x T2 K E.
 pose proof (lin3v06_grow.grow_all n z K) as G. unfold lin3v05_step.growCap in G. cbv zeta in G. fold k q C in G.
 rewrite (rear_is_above k z K E).
 assert (K7:7<=k) by lia.
 destruct (lin3e668_law.final_bounds k C K7 (lin3e671_law.root_date k K7)) as [XF _]. cbv zeta in XF. fold x m in XF.
 unfold lin3i48_shape.rowsOf in G.
 change (lin3i48_shape.rootRow k::lin3i48_shape.secondRow k::lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::
   lin3i48_shape.aboveRows k z)
  with ([lin3i48_shape.rootRow k;lin3i48_shape.secondRow k]++
   (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z)) in G.
 rewrite lin3v06_grow.grow_app in G.
 set (rest:=rowsGrow (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z)) in *.
 unfold lin3i48_shape.rootRow,lin3i48_shape.secondRow in G. cbv zeta in G. cbn [lin3f27_fold.rowsGrow] in G.
 fold C x m in G.
 change (dP (lowD k 3)) with P in G.
 unfold lin3f27_link.rowGrow in G. rewrite lin3i49_rows.dp2 in G. fold P P2 in G.
 replace (S m-x) with T2 in G by (unfold T2;lia).
 revert G. generalize (T2*(P2+3)),((S (S q)-C)*(P+3)). clearbody rest. clear. intros. lia.
Qed.
Local Open Scope Z_scope.
Lemma cap_arith (p F C q c zz ut:Z) :
 (0<=zz -> 0<=ut -> 0<=q -> 0<=C -> 0<=p -> C<=q ->
 3*p+11=368*F -> 1024*(zz+1)<=F ->
 2000*p<=73984*(C+1)+2000*(2*(zz+7)+171) ->
 35991*(q+1)+1000*(2*(zz+7)+129)<1000*p -> 1000*p<=35992*(q+2)+1000*(2*(zz+7)+132) ->
 6*c+3*(zz+4)+19<=184*F -> 2*ut+8*q+38<=c ->
 ut*(2*p+5)+(3*(q-C)+5)*(8*p+19)<=6*(F*p)+6*F)%Z.
Proof.
 intros Z0 U0 Q0 C0 P0 CQ HF FL RL TH TL CN CU.
 assert (H1:(863808*ut<=11976*p-23952*zz+2678520)%Z) by lia.
 assert (H2:(2662758144*(q-C)<=2002000*p-4004000*zz+2736958000)%Z) by lia.
 assert (QC:(0<=q-C)%Z) by lia.
 assert (PB:(125000<=p)%Z) by lia.
 clear RL TH TL CN CU.
 set (d:=q-C) in *.
 assert (M1:(863808*(ut*p)<=11976*(p*p)-23952*(zz*p)+2678520*p)%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 H1). lia. }
 assert (M2:(2662758144*(d*p)<=2002000*(p*p)-4004000*(zz*p)+2736958000*p)%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 H2). lia. }
 assert (M3:(0<=zz*p)%Z) by (apply Z.mul_nonneg_nonneg;lia).
 assert (M4:(368*(F*p)=3*(p*p)+11*p)%Z).
 { assert (X:((3*p+11)*p=368*F*p)%Z) by (rewrite HF;reflexivity). lia. }
 assert (M5:(125000*p<=p*p)%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 PB). lia. }
 replace (ut*(2*p+5))%Z with (2*(ut*p)+5*ut)%Z by ring.
 replace ((3*d+5)*(8*p+19))%Z with (24*(d*p)+57*d+40*p+95)%Z by ring.
 revert M1 M2 M3 M4 M5 H1 H2 HF QC U0 P0 Z0. generalize (p*p)%Z,(zz*p)%Z,(ut*p)%Z,(d*p)%Z,(F*p)%Z. clear. intros. lia.
Qed.
Local Open Scope nat_scope.
Lemma base_cap n z hh :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let P:=upperP k in
 let T:=dP (profile k (S z)) in
 k=z+7 -> 8*q+38<=2*hh ->
 baseH n hh+2*((S (S q)-C)*(P+3))<=3*T.
Proof.
 intros k q C P T K Hh.
 pose proof (lin3v06_coarse.level_system n z K) as LS. cbv zeta in LS. fold k q C in LS.
 destruct LS as (HF & FL & _ & RL & TH & TL & _ & CN).
 destruct (lin3v05_band.top_facts k z K) as (_ & _ & HT2 & _). cbv zeta in HT2. fold T in HT2.
 destruct (lin3v06_coarse.coarse_turn n z K) as (_ & Cq & Cnt). fold k q C in Cq,Cnt.
 unfold lin3v19_hbot.baseH. cbv zeta. fold k q C P.
 set (ut:=lin3e705_end.turnsLeft (S n) hh).
 assert (CU:2*ut+8*q+38<=cntA (S n) false).
 { unfold ut,lin3e705_end.turnsLeft.
   pose proof (Nat.div_mod_eq (cntA (S n) false-2*hh-lin3e705_end.leftCount (S n)) 2) as DM.
   revert DM. generalize ((cntA (S n) false-2*hh-lin3e705_end.leftCount (S n))/2),
     ((cntA (S n) false-2*hh-lin3e705_end.leftCount (S n)) mod 2). intros a b DM. lia. }
 pose proof (cap_arith (Z.of_nat (P0K k)) (Z.of_nat (4^(5+z))) (Z.of_nat C) (Z.of_nat q)
   (Z.of_nat (cntA (S n) false)) (Z.of_nat z) (Z.of_nat ut) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
   ltac:(lia) HF FL RL TH TL CN ltac:(lia)) as FA.
 assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 rewrite EK,EP.
 revert FA HT2 Cq. generalize (4^(5+z)),(P0K k). clearbody ut q T C. clear.
 intros F p FA HT2 Cq.
 assert (exists d,q=C+d) as (d & ->) by (exists (q-C);lia).
 replace (S (C+d-C)) with (d+1) by lia. replace (S (S (C+d))-C) with (d+2) by lia.
 replace (Z.of_nat (C+d)-Z.of_nat C)%Z with (Z.of_nat d) in FA by lia.
 assert (E:ut*(2*p+2+3)+(d+1)*(8*p+16+3)+2*((d+2)*(8*p+16+3))=ut*(2*p+5)+(3*d+5)*(8*p+19)) by ring.
 rewrite E. clear E.
 assert (G:ut*(2*p+5)+(3*d+5)*(8*p+19)<=6*(F*p)+6*F).
 { apply Nat2Z.inj_le. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Nat2Z.inj_add,!Nat2Z.inj_mul. exact FA. }
 replace (F*(2*p+2)) with (2*(F*p)+2*F) in HT2 by ring. lia.
Qed.
Theorem child_cap n z hh rc cb t u r kd hd y :
 let k:=level n in let q:=lastTurn k in let P:=upperP k in let T:=dP (profile k (S z)) in
 k=z+7 -> lin3e768_choose.extra k=false -> 8*q+38<=2*hh -> cb<=4*PK k+9 -> rc<=3*P+7 ->
 lin3v17_cstep.WkI n z t u -> lin3v19_hchild.endSizeH n hh rc cb t u r z kd hd y ->
 y<=27*T.
Proof.
 intros k q P T K E Hh Cb Rc WI (kind & N & TS & _ & _ & Hi).
 assert (E0:k-7-z=0) by lia.
 destruct TS as (s & p & rho & Rh & _ & Fr & _ & EN).
 fold k in Fr,EN,Hi. rewrite E0 in Fr,EN,Hi. rewrite Nat.add_0_r in EN,Hi.
 fold T in EN,Hi.
 destruct Fr as [Es Ep]. subst s p.
 assert (Ub:lin3e687_row.dbAt k z+19<=u /\ u+4<=lin3e584_plan.altitude k (S z)).
 { destruct WI as [Af|(_ & u' & -> & Af)];apply lin3v05_band.inner_closed in Af;fold k in Af;
    [destruct t|];lia. }
 destruct Ub as [Ulo Uhi].
 destruct (lin3v05_band.top_facts k z K) as (HF & HT1 & HT2 & _ & Hz & FL & _). cbv zeta in HF,HT1,HT2. fold T in HT1,HT2.
 pose proof (lin3v05_band.alt_closed k z) as HA. fold T in HA.
 assert (U2:2<=u) by lia.
 pose proof (lin3v05_end.tail_any t u r rho (lin3e584_plan.altitude k (S z)) (S (Pnx T)) U2 Rh) as ((_ & NU) & _).
 cbv zeta in NU. rewrite <-EN in NU.
 pose proof (rear_grow n z K E) as RG. cbv zeta in RG. fold k q P T in RG.
 pose proof (base_cap n z hh K Hh) as BC. cbv zeta in BC. fold k q P T in BC.
 destruct (lin3v06_coarse.dates_digits n z K) as (_ & CH & _). cbv zeta in CH. fold k in CH.
 assert (C12:4*finalCall (rootDate k)<=rootDate k).
 { unfold lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (rootDate k-12) 4) as D.
   revert D. generalize ((rootDate k-12)/4),((rootDate k-12) mod 4). intros. lia. }
 assert (M2:finalCall (rootDate k)/2<=finalCall (rootDate k)) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 assert (FP:4^(5+z)+1024*(2*P0K k+1)<=4^(5+z)*(2*P0K k+2)).
 { replace (4^(5+z)*(2*P0K k+2)) with (4^(5+z)+4^(5+z)*(2*P0K k+1)) by ring.
   apply Nat.add_le_mono_l. apply Nat.mul_le_mono_r. exact FL. }
 fold P in Hi. unfold Pnx in Hi,NU,RG. rewrite EK in Cb.
 set (C:=rootDate k) in *. set (m:=finalCall C) in *. set (x:=horizonX k) in *.
 set (W2:=S (m-x)*(4*P+8+3)) in *. set (RP:=(S (S q)-C)*(P+3)) in *. set (rg:=rowsGrow (rearRows k z)) in *.
 set (bh:=baseH n hh) in *. set (A:=lin3e584_plan.altitude k (S z)) in *.
 set (FT:=4^(5+z)*(2*P0K k+2)) in *. set (F:=4^(5+z)) in *. set (p0:=P0K k) in *. set (x2:=x/2) in *. set (m2:=m/2) in *.
 clearbody W2 RP rg bh A FT F p0 x2 m2 T m C.
 clear -Hi NU RG BC CH C12 M2 Cb Rc FP HT2 HA Uhi Hz EP. lia.
Qed.
Theorem hand_win n z hh rc cb kd hd y len :
 let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> Nat.even (S n)=false -> lin3e768_choose.extra k=false ->
 8*q+38<=2*hh<=8*q+42 -> cb<=4*PK k+9 -> rc<=3*P+7 ->
 lin3v19_hstep.childSizeH n z hh rc cb kd hd y len ->
 exists v,y=S v /\ lin3v17_lsize.handWin (S n) v.
Proof.
 intros k q P K Ev E Hh Cb Rc (t & u & r & WI & ES & _).
 destruct (lin3v19_floor.child_floor n z hh rc cb t u r kd hd y K Ev ltac:(fold k q;lia) WI ES) as (_ & Lo & Wl).
 pose proof (child_cap n z hh rc cb t u r kd hd y K E ltac:(fold k q;lia) Cb Rc WI ES) as Cap.
 cbv zeta in Wl,Cap. fold k in Wl,Cap.
 destruct y as [|v];[exfalso;lia|]. exists v. split;[reflexivity|].
 unfold lin3v17_lsize.handWin. cbv zeta.
 assert (LS:level (S n)=S k) by (unfold k,level;lia). rewrite LS.
 replace (S k-7) with (S z) by lia.
 replace (S v-1) with v in Wl by lia.
 split;[exact Wl|].
 destruct (lin3v05_band.top_facts k z K) as (_ & HT1 & _ & _ & _ & _ & P1 & _ & _ & E2). cbv zeta in HT1,E2.
 rewrite E2,P1. clear -Cap HT1. lia.
Qed.
Lemma entry_fit n : 7<=level n -> Nat.even (S n)=false ->
 (lin3f77_gap.entryK (S n)<=lin3e93_sweep.p4 (2*P0K (level n)+5))%Z.
Proof.
 intros K7 Ev.
 pose proof (lin3h21_entry.entryK_upper (S n) Ev) as H.
 replace (S (S n)+2) with (level n) in H by (unfold level;lia).
 pose proof (lin3e112_cls.qE_pk (S n) Ev) as QE. pose proof (lin3v19_floor.lp_pow (S (S (S n)))) as LP.
 replace (S (S (S (S n)))) with (level n) in LP by (unfold level;lia).
 pose proof (lin3v05_band.p0_pow (level n) ltac:(lia)) as PP.
 unfold lin3h21_entry.hBound in H.
 rewrite lin3e93_sweep.p4_eq.
 assert (EW:(4^Z.of_nat (level n)=Z.of_nat (4^level n))%Z) by (rewrite Nat2Z.inj_pow;reflexivity).
 rewrite EW in H. clear EW.
 assert (E:Z.of_nat (2*P0K (level n)+5)=(2*Z.of_nat (P0K (level n))+5)%Z) by lia. rewrite E. clear E.
 assert (Q2:(Z.of_nat (lin3e112_cls.qE (S n))<=16*Z.of_nat (4^level n)+13)%Z) by lia.
 assert (W2:(Z.of_nat (4^level n)<=Z.of_nat (P0K (level n)))%Z) by lia.
 assert (W4:4^1<=4^level n) by (apply Nat.pow_le_mono_r;lia). change (4^1) with 4 in W4.
 assert (P1:(20<=Z.of_nat (P0K (level n)))%Z) by lia.
 revert H Q2 W2 P1.
 generalize (lin3f77_gap.entryK (S n)),(Z.of_nat (lin3e112_cls.qE (S n))),(Z.of_nat (4^level n)),(Z.of_nat (P0K (level n))).
 clear. intros K qe W p H Q2 W2 P1.
 replace (4^(2*p+5))%Z with (2*2^(4*p+9))%Z.
 2:{ replace (2*p+5)%Z with (Z.succ (2*p+4)) by lia. rewrite Z.pow_succ_r by lia.
     replace (4*p+9)%Z with (Z.succ (2*(2*p+4))) by lia. rewrite Z.pow_succ_r by lia.
     rewrite (Z.pow_mul_r 2 2) by lia. change (2^2)%Z with 4%Z. lia. }
 replace (4*p+9)%Z with ((p+3)+(3*p+6))%Z in * by lia. rewrite Z.pow_add_r in * by lia.
 pose proof (Z.pow_gt_lin_r 2 (p+3) ltac:(lia) ltac:(lia)) as A0.
 pose proof (Z.pow_le_mono_r 2 40 (3*p+6) ltac:(lia) ltac:(lia)) as B0.
 change (2^40)%Z with 1099511627776%Z in B0.
 set (A:=(2^(p+3))%Z) in *. set (B:=(2^(3*p+6))%Z) in *. clearbody A B.
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) B0) as M. clear - H Q2 W2 P1 A0 M. lia.
Qed.
Theorem hand_facts n z hh rc cb :
 let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> Nat.even (S n)=false -> lin3e768_choose.extra k=false ->
 8*q+38<=2*hh<=8*q+42 -> cb<=4*PK k+9 -> rc<=3*P+7 ->
 lin3v17_lopen.handFacts (S n) (lin3v19_hstep.childSizeH n z hh rc cb).
Proof.
 intros k q P K Ev E Hh Cb Rc. unfold lin3v17_lopen.handFacts. cbv zeta.
 intros kd hd y len (t & u & r & WI & ES & LA).
 split;[destruct ES as (kind & N & _ & EKd & _);exact (lin3f83_class.endKind_kinds8 kind kd hd EKd)|].
 destruct (lin3v19_floor.child_floor n z hh rc cb t u r kd hd y K Ev ltac:(fold k q;lia) WI ES) as (_ & Lo & Wl).
 pose proof (child_cap n z hh rc cb t u r kd hd y K E ltac:(fold k q;lia) Cb Rc WI ES) as Cap.
 cbv zeta in Wl,Cap. fold k in Wl,Cap.
 destruct y as [|v];[exfalso;lia|]. exists v. split;[reflexivity|].
 replace (S v-1) with v in Wl by lia.
 assert (LS:level (S n)=S k) by (unfold k,level;lia). rewrite LS.
 destruct (lin3v05_band.top_facts k z K) as (_ & HT1 & _ & _ & Hz & _ & P1 & _ & _ & E2). cbv zeta in HT1,E2.
 pose proof (proj2 (lin3i25_sizes.level_far (S n) (S k-4))) as HFar. cbv zeta in HFar.
 pose proof (lin3i25_sizes.rowP_closed (Pnx (lin3e223_place.upperP (S k))) (S k-4)) as HR.
 pose proof (lin3v17_lsize.top_is_row (S k) (S z) ltac:(lia)) as HT.
 pose proof (lin3i25_sizes.exit_gap (S n)) as HE.
 destruct (lin3e226_space.exit_scale (S n)) as (CP1 & (_ & CP2) & (CP3 & _)).
 rewrite LS in HFar,HE.
 replace (S (S (S k-6))) with (S k-4) by lia.
 change (lin3i25_sizes.rowP (Pnx (lin3e223_place.upperP (S k))) (S (S k-4)))
  with (Pnx (lin3i25_sizes.rowP (Pnx (lin3e223_place.upperP (S k))) (S k-4))).
 rewrite <-HR in HFar. clear HR. rewrite <-HT in *. clear HT.
 assert (EC:Pnx (lin3e223_place.upperP (S k))=32*P0K (S k)+72) by (unfold lin3e223_place.upperP,Pnx,PK;lia).
 set (T:=dP (profile k (S z))) in *. set (T1:=dP (profile (S k) (S (S z)))) in *.
 set (f:=lin3i25_sizes.farX (lin3e226_space.exitSize (S n)) (Pnx (lin3e223_place.upperP (S k))) (S k-4)) in *.
 set (e:=lin3e226_space.exitSize (S n)) in *. set (C:=Pnx (lin3e223_place.upperP (S k))) in *.
 set (p1:=P0K (S k)) in *. set (p0:=P0K k) in *.
 assert (J:S k-4=z+4) by lia. rewrite J in HFar.
 assert (Fv:S v+12<=f /\ f<=2*v /\ 8*T+20<=S v /\ 2*p0+5<=S v /\ 20<=v /\
   2*T1+9<=2+v+f /\ 2+v+f+5<=Pnx T1 /\ 10*C<=v).
 { unfold Pnx. clearbody T T1 f e C p1 p0. clear -Wl Cap HT1 P1 E2 HFar HE EC Hz. lia. }
 destruct Fv as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
 split.
 { split;[unfold lin3e240_guard.scales4;clear -F1 F2 F5;lia|].
   pose proof (lin3f81_top.p4_mono (S (S (S (S (S v))))) f ltac:(clear -F1;lia)) as M. rewrite !lin3f77_gap.p4_next in M.
   clear -M. lia. }
 split;[exact F6|]. split;[exact F7|].
 intros G b HG HB.
 pose proof (entry_fit n ltac:(fold k;lia) Ev) as HK. fold k p0 in HK.
 unfold lin3f81_top.lenAt in LA. fold k in LA. replace (S z+(k-7-z)) with (S z) in LA by lia. fold T in LA.
 assert (Hc:lin3e225_path.childP (S n)<=2*e).
 { unfold e. unfold lin3e225_path.childP in *. clear -CP1 CP2 CP3. lia. }
 pose proof (lin3f81_top.p4_mono (2*p0+5) (S v) F4) as M1.
 pose proof (lin3f81_top.p4_mono (PEof (Pnx T)) (S v) ltac:(unfold PEof,Pnx;clear -F3;lia)) as Mq.
 pose proof (lin3f81_top.p4_mono (S v+9) (f-3) ltac:(clear -F1;lia)) as M2.
 rewrite lin3f81_top.p4_nine in M2.
 replace (S v+7) with (S (S (S (S (S (S (S (S v)))))))) in LA by lia. rewrite !lin3f77_gap.p4_next in LA.
 pose proof (Z.pow_gt_lin_r 4 (Z.of_nat (S v)) ltac:(lia) ltac:(lia)) as M3. rewrite <-lin3e93_sweep.p4_eq in M3.
 assert (HE2:e<=C) by (clear -HE;lia).
 rewrite (lin3f77_gap.p4_next v) in M1,Mq,M2,M3,HG.
 set (X:=lin3e93_sweep.p4 v) in *. set (Y:=lin3e93_sweep.p4 (f-3)) in *. set (Z0:=lin3e93_sweep.p4 (2*p0+5)) in *.
 set (Zq:=lin3e93_sweep.p4 (PEof (Pnx T))) in *. set (K0:=lin3f77_gap.entryK (S n)) in *.
 set (cp:=lin3e225_path.childP (S n)) in *.
 clearbody X Y Z0 Zq K0 cp. clear -LA HG HB HK M1 Mq M2 M3 Hc HE2 F8. lia.
Qed.
Definition yhiOf n z : nat :=
 let k:=level n in let C:=rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 let hi:=lin3e714_train.limit P+P+2+m/2 in let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 let D:=dP (profile k (S z+(k-7-z))) in
 hi3+rowsGrow (rearRows k z)+6+3*D+Pnx D+13.
Lemma rows_yhi n z hh cb mg3 fr3 yhi :
 lin3v19_hchild.childRowsH n z hh cb mg3 fr3 yhi -> lin3v19_hchild.childRowsH n z hh cb mg3 fr3 (yhiOf n z).
Proof.
 unfold lin3v19_hchild.childRowsH. cbv zeta. intros (E & RN & RO & LP & TF).
 split;[exact E|]. split;[exact RN|]. split;[exact RO|]. split;[exact LP|].
 intros w Ex. destruct (TF w Ex) as (TS & bd & TG). split;[exact TS|]. exists bd.
 destruct TS as (gs0 & yy & gg & rest & Ew & Lg).
 destruct TG as (gs & G & oa & ob & u & Ew2 & R0 & R3 & L & Lo & Rm & Lr & Hi1 & Hi2 & Yh & Tg & Bg & Fr & Nv & Band & Dg).
 assert (LG:length gs<=6).
 { rewrite Ew in Ew2. injection Ew2 as E1 _ _ _. rewrite E1,List.length_app in Lg. cbn in Lg. lia. }
 exists gs,G,oa,ob,u.
 split;[exact Ew2|]. split;[exact R0|]. split;[exact R3|]. split;[exact L|]. split;[exact Lo|]. split;[exact Rm|].
 split;[exact Lr|]. split;[exact Hi1|]. split;[exact Hi2|].
 split;[unfold yhiOf;cbv zeta;clear -LG;lia|].
 split;[exact Tg|]. split;[exact Bg|]. split;[exact Fr|]. split;[exact Nv|]. split;[exact Band|exact Dg].
Qed.
