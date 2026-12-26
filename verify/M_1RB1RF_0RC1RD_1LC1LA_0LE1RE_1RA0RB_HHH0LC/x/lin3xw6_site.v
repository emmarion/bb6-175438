From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e223_token lin3e224_class lin3e308_test lin3e368_origin lin3e36_res lin3e37_lean lin3e700_space lin3e712_rest lin3e787_after lin3e787_pair lin3e787_site lin3e787_stop lin3e83_law lin3e91_chain lin3e92_inv lin3e96_ind lin3f01_enter lin3f01_site lin3f01_trail lin3r_rules lin3v09_head.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e223_token lin3e223_place lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e787_after lin3e787_site lin3e96_ind lin3e224_class lin3e91_chain lin3e787_stop lin3e787_pair lin3f01_trail lin3f01_enter.
Local Open Scope nat_scope.
Local Transparent pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex tailAt headFits.
From L3 Require Import lin3f01_site lin3v09_head.
From L3 Require lin3f12_gap lin3b2_rle lin3e20_den lin3e9_inv lin3e699_pin lin3e699_guard lin3e134_tok lin3e0_fastphi lin3h96_gap lin3v07_zero lin3e126_foldz lin3e105_skel lin3e707_token lin3e38_sz lin3e35_hcr lin3f14_gap lin3e9_unit.
From L3 Require Import lin3e227_relay.
From L3 Require Import lin3e93_sweep lin3e705_end lin3e92_crossz lin3e224_rear lin3e35_kap lin3e17_val lin3b1_jump lin3e774_residue lin3xd9_head lin3xd9_merge lin3xd9_step lin3xd9_word lin3xd9_band lin3xd9_tail.
Import ListNotations.
Local Notation rN := lin3e105_skel.rN.
Local Notation bnE := lin3v07_zero.bnE.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Notation bchkG := lin3e126_foldz.bchkG.
From L3 Require Import lin3xd9_site lin3xt4_mhead lin3xt4_mword lin3xt4_mband lin3xt4_mstep lin3xt4_mtail.
Local Open Scope nat_scope.
From L3 Require Import lin3xt4_msite.
From L3 Require Import lin3e222_pair lin3e223_cycle.
From L3 Require lin3w45_room.
Local Open Scope nat_scope.
From L3 Require Import lin3h94_tail.
From L3 Require Import lin3xu9_two lin3xv3_num lin3xv3_cross.
From L3 Require lin3f15_child lin3f16_price lin3f14_gap lin3xu9_lift lin3h94_tail lin3xs4_stop lin3e105_skel lin3e51_wakef.
From L3 Require lin3xe0_site lin3xe0_trail lin3xv3_ltrail lin3xv3_lstep lin3xv3_lwin lin3xe0_step lin3e787_stop lin3xv3_lsite lin3xw6_trail lin3xv8_fstep lin3xw6_chain lin3e20_den lin3f01_enter lin3e17_val.
(* lin3xw6_site: THE SITE LAW OF A NESTED LATE CROSSFOUR STOP, ANY NESTING DEPTH m (twin of lin3xv8_fsite.tail_four_nest).
   Out: the nested late trail, train A m+1 markers shorter (shortTrainN), the gap `produced`, the older word with a payable gap.  No register, no old base. *)
Local Notation tailLate := lin3xe0_trail.tailLate.
Local Notation lateObjs := lin3xe0_trail.lateObjs.
Local Notation seriesL := lin3xe0_trail.seriesL.
Local Notation fallObjE := lin3xv8_fstep.fallObjE.
Local Notation four_mode := lin3xv3_lsite.four_mode.
(* train A without its first n markers, then the word gap w and the older rows *)
Definition shortTrainN k (n w:nat) (O:list lin3b2_rle.run) : list lin3b2_rle.run :=
 lin3e20_den.trainRunsN (dtsN (PK k-n)) ([(S1,12%N);(S0,1%N);(S1,2%N)]++(S0,N.of_nat w)::O).
Lemma dts_split n : forall p,n<=p -> dtsN p=firstn n (dtsN p)++dtsN (p-n).
Proof.
 induction n as [|n IH];intros p H;[cbn;rewrite Nat.sub_0_r;reflexivity|].
 destruct p as [|p];[lia|]. cbn [dtsN firstn app]. f_equal. replace (S p-S n) with (p-n) by lia. apply IH. lia.
Qed.
Lemma runs_app xs : forall ys Rr,lin3b2_rle.den (lin3e20_den.trainRunsN (xs++ys) Rr) 0inf=lin3e9_inv.trailR xs (lin3b2_rle.den (lin3e20_den.trainRunsN ys Rr) 0inf).
Proof. induction xs as [|x xs IH];intros ys Rr;[reflexivity|]. cbn [app lin3e20_den.trainRunsN lin3e9_inv.trailR]. rewrite <-IH. reflexivity. Qed.
Lemma train_firstN k n w O : n<=PK k ->
 lin3b2_rle.den (trainRuns (PK k) w O) 0inf=lin3e9_inv.trailR (firstn n (dtsN (PK k))) (lin3b2_rle.den (shortTrainN k n w O) 0inf).
Proof.
 intro H. Local Transparent trainRuns. unfold trainRuns,shortTrainN. Local Opaque trainRuns.
 rewrite (dts_split n (PK k) H) at 1. apply runs_app.
Qed.
Theorem tail_four_fall m bs Lf g n q rear c :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in let h:=S (S (S k)) in let a:=trailIndex ka h in
 7<=ka -> q=lin3e699_guard.lastTurn ka -> chooseStop ka q=CrossFour -> (60*(1021*256*1021*lin3e699_pin.measured ka q)<13*2^pK ka)%Z ->
 S m<=PK ka -> (expOK (j+6) (S (S d)+2) -> lin3xw6_chain.headOK ka (tokJ ka (j+6) (S (S d)+2)) (firstn (S m) (dtsN (PK ka))) bs Lf g) -> pairSite n q rear CrossFour c ->
 exists dst cr w,c -[tm]->* dst /\ lin3f15_child.rearPrice ka cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK ka+3))=3 /\ gapSizeR ka w /\
  tailLate n (Lres (S n) (Fb1R (S n))) h a (S (S d))
   (fallObjE ka (tokJ ka (j+6) (S (S d)+2)) bs Lf g [] (shortTrainN ka (S m) w (olderRuns ka cr (trailRuns (previousGaps ka q) rear)))) dst /\ seriesL ka (S (S d)) (tailSeed (S n)+1) (turnsLeft (S n) h) (lateObjs n h a (S (S d))) /\ 4<=a /\ firstIndex false h=i0K ka+a /\ i0K ka+(a-2)=j+4 /\ expOK (j+6) (S (S d)+2).
Proof.
 intros ka k j d h a K7 Eq Stop Lo Mb Win (A & s & mm & C & Bound & After).
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold ka in Room. rewrite <-Eq in Room.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold ka in Cnt. rewrite <-Eq in Cnt.
 pose proof (stop_exact ka q K7 (eq_sym Eq)) as Test. rewrite Stop in Test.
 destruct (four_mode ka q Stop) as (M3 & _).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After.
 destruct (lin3f16_price.rear_price ka q s mm K7 (eq_sym Eq) (proj1 Room) Stop C) as (RP & RN).
 fold k in J,I0,Cnt. rewrite <-J in Test. fold j in Test.
 cbv zeta in RP,RN. fold k j d in RP,RN.
 cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & En2 & En4 & Bad).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. destruct After as (_ & After).
 pose proof (four_valid _ _ _ E) as V. change (firstIndex false (18+4*q)) with j in V.
 destruct (index_facts ka k 3 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+3) with h in I1,A4,X,Ei,Ea by (unfold h;lia). fold a in A4,X,Ei,Ea.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w0:=lowerGap ka j d (bigToken s mm)) in *.
 rewrite <-older_runs in After.
 set (cr:=cycleRear ka j d w0) in *. set (w:=produced ka j d) in *.
 set (i:=i0K ka+(a-2)) in *. assert (Ej:i=j+4) by (unfold i;lia).
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 assert (V1:valOKh ka i (S (S d)+1)).
 { rewrite Ej. replace (S (S d)+1) with (2+S d) by lia. apply V. unfold j,k,d. lia. }
 destruct (placed_trail n h (S (S d)) w l (olderRuns ka cr O) c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start. rewrite lin3f12_gap.six_gap in Start.
 unfold largeExp in E.
 assert (Ex:expOK i (2+S (S d))) by (rewrite Ej;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S (S d)))%Z).
 { apply (cross_fail ka i (S (S d)) K);[|exact Ex|].
   - replace (i+2) with (j+6) by lia. apply V. lia.
   - replace (i+2) with (j+6) by lia. exact Bad. }
 assert (U:Yq ka j (2+d)=lin3e699_pin.measured ka q) by (unfold j;rewrite J;exact (lin3e699_guard.meter_formula ka (q+2))).
 pose proof (lin3e134_tok.Yq_j1 ka K j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 assert (Up6:forall y,(0<=lin3e134_tok.expZ j y)%Z -> Yq ka (j+6) y=(16777216*Yq ka j y)%Z).
 { intros y Hy. replace (j+6) with (j+2+2+2) by lia.
   rewrite !(lin3e134_tok.Yq_i2 ka K) by (unfold lin3e134_tok.expZ in *;lia). lia. }
 assert (Mp:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (Cp:(capK ka<=tokJ ka (i+2) (S (S d)+1))%Z).
 { replace (i+2) with (j+6) by lia. replace (S (S d)+1) with (S (2+d)) by lia.
   apply (proj2 (lin3e134_tok.cross_Y ka K (j+6) (S (2+d)) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia))).
   rewrite Up6 by (unfold lin3e134_tok.expZ;lia). lia. }
 destruct (lin3f14_gap.cycle_band ka j d K En2 En4) as ((G1 & G2) & G3). fold w in G1,G2,G3.
 assert (Gs:gapSizeR ka w).
 { pose proof (lin3xu9_lift.upper_square ka K) as Uq. unfold lin3e774_residue.scale in Uq. rewrite <-!lin3e93_sweep.p4_eq in Uq. unfold gapSizeR. split;[|exact G3]. split;[exact G1|]. lia. }
 assert (Wn:lin3xw6_chain.headOK ka (tokJ ka (i+2) (S (S d)+2)) (firstn (S m) (dtsN (PK ka))) bs Lf g) by (replace (i+2) with (j+6) by lia;apply Win;unfold expOK in *;lia).
 destruct (lin3xw6_trail.finish_cross_fallE _ bs Lf g n l h a (S (S d)) _ (shortTrainN ka (S m) w (olderRuns ka cr O)) c K7 A4 ltac:(lia) X ltac:(unfold h;lia) Ex Price Cp
   Wn (train_firstN ka (S m) w _ Mb) Start) as (dst & Run & End & Ser).
 fold ka in End,Ser. replace (i0K ka+(a-2)+2) with (j+6) in End by lia.
 exists dst,cr,w. split;[exact Run|]. split;[exact RP|]. split;[exact RN|]. split;[exact Gs|]. split;[exact End|]. split;[exact Ser|].
 split;[exact A4|]. split;[exact X|]. split;[exact Ej|unfold expOK in *;lia].
Qed.
