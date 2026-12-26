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
(* lin3xv3_site: THE SITE LAW OF CROSSFOUR ABOVE 4.69519.  From the pair site to the trail behind the crossing: head 6 L_P, the dropped markers, a gap and the shorter child's word in `produced`, then the OLDER frozen word with its gap cr, payable.
   fourDrop: 19208 w <= 4091 * 2^pK and 2^pK <= 5 w, w = 1021*256*1021*measured.  No register, no old base. *)
Definition fourDrop k q : Prop := let w:=(1021*256*1021*lin3e699_pin.measured k q)%Z in (19208*w<=4091*2^pK k /\ 2^pK k<=5*w)%Z.
Theorem four_drops n q rear c :
 let ka:=level n in let h:=S (S (S (S (18+4*q)))) in let a:=trailIndexO ka false h in let t:=S (S (3+2*(q+2))) in
 7<=ka -> q=lin3e699_guard.lastTurn ka -> chooseStop ka q=CrossFour -> fourDrop ka q -> pairSite n q rear CrossFour c ->
 exists vs g p rest Rt cr dst,c -[tm]->+ dst /\ 2<=length vs+1 /\
  dropsRearR ka vs g p rest Rt (olderRuns ka cr (trailRuns (previousGaps ka q) rear)) /\
  lin3f15_child.rearPrice ka cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK ka+3))=3 /\
  4<=a /\ firstIndex false h=i0K ka+a /\ expOK (i0K ka+(a-2)) (2+t) /\ (2^pK ka<=5*Yq ka (i0K ka+(a-2)) (2+t))%Z /\ (capK ka<=tokJ ka (i0K ka+(a-2)) (t+1))%Z /\
  lin3h94_tail.tailAtO false n (Lres (S n) (Fb1R (S n))) h a t (L6K ka) (trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka h a t K7 Eq Stop [Bd1 Bd2] (A & s & m & C & Bound & After).
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold ka in Room. rewrite <-Eq in Room.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold ka in Cnt. rewrite <-Eq in Cnt.
 pose proof (stop_exact ka q K7 (eq_sym Eq)) as Test. rewrite Stop in Test.
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After.
 destruct (lin3f16_price.rear_price ka q s m K7 (eq_sym Eq) (proj1 Room) Stop C) as (RP & RN).
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. rewrite <-J in Test. set (j:=firstIndex false k) in *.
 cbv zeta in RP,RN. fold j d in RP,RN.
 cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & En2 & En4 & Bad).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. destruct After as (_ & After).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 3 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+3) with (S (S (S k))) in I1,A4,X,Ei,Ea by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w0:=lowerGap ka j d (bigToken s m)) in *.
 rewrite <-older_runs in After.
 set (cr:=cycleRear ka j d w0) in *. set (w:=produced ka j d) in *.
 set (h0:=S (S (S k))) in *.
 assert (Ej:i0K ka+(trailIndexO ka false h0-2)=j+4).
 { clear - I1 I0. unfold trailIndexO,pairBase,j,h0,firstIndex,k in *. lia. }
 assert (Ej2:i0K ka+(a-2)=j+6).
 { clear - I1 I0. unfold a,h,trailIndexO,pairBase,j,h0,firstIndex,k in *. lia. }
 unfold largeExp in E.
 assert (Ex2:expOK (j+6) (2+t)) by (unfold expOK,t;lia).
 assert (V1:valOKh ka (j+4) (t+1)) by (unfold t;replace (S (S d)+1) with (2+S d) by lia;apply V;lia).
 assert (V2:valOKh ka (j+6) (t+2)) by (unfold t;replace (S (S d)+2) with (2+S (S d)) by lia;apply V;lia).
 assert (U:Yq ka j (2+d)=lin3e699_pin.measured ka q) by (rewrite J;exact (lin3e699_guard.meter_formula ka (q+2))).
 pose proof (lin3e134_tok.Yq_j1 ka K j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 pose proof (lin3e134_tok.Yq_j1 ka K j (S (2+d)) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B1.
 assert (Up6:forall y,(0<=lin3e134_tok.expZ j y)%Z -> Yq ka (j+6) y=(16777216*Yq ka j y)%Z).
 { intros y Hy. replace (j+6) with (j+2+2+2) by lia.
   rewrite !(lin3e134_tok.Yq_i2 ka K) by (unfold lin3e134_tok.expZ in *;lia). lia. }
 assert (Y2:Yq ka (j+6) (2+t)=(1021*256*1021*lin3e699_pin.measured ka q)%Z).
 { unfold t. replace (2+S (S d)) with (S (S (2+d))) by lia. rewrite Up6 by (unfold lin3e134_tok.expZ;lia). lia. }
 assert (Mp:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (Cp:(capK ka<=tokJ ka (j+6) (t+1))%Z).
 { unfold t. replace (S (S d)+1) with (S (2+d)) by lia. apply (proj2 (lin3e134_tok.cross_Y ka K (j+6) (S (2+d)) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia))).
   rewrite Up6 by (unfold lin3e134_tok.expZ;lia). lia. }
 destruct (lin3f14_gap.cycle_band ka j d K En2 En4) as ((G1 & G2) & G3). fold w in G1,G2,G3.
 assert (Gs:gapSizeR ka w).
 { pose proof (lin3xu9_lift.upper_square ka K) as Uq. unfold lin3e774_residue.scale in Uq. rewrite <-!lin3e93_sweep.p4_eq in Uq. unfold gapSizeR. split;[|exact G3]. split;[exact G1|]. lia. }
 rewrite <-Ej in V1. rewrite <-Ej2 in V2,Ex2,Y2,Cp.
 assert (Fn:trailIndexO ka false h0+1<=pairBase ka false k+10) by (clear - I1 I0;unfold trailIndexO,pairBase,h0,firstIndex,k in *;lia).
 destruct (cross_tail false n (Fb1R (S n)) h0 t w (olderRuns ka cr O) c (pairBase ka false k+10) I1 F Fn ltac:(unfold t;lia) ltac:(change (S (S (S k))) with h0;unfold h0;clear - Cnt;lia)
   V1 V2 Ex2 ltac:(unfold twoBand;fold ka h a;rewrite Y2;exact Bd1) ltac:(fold ka h a;rewrite Y2;exact Bd2) Cp Gs After)
  as (vs & g & p & rest & Rt & dst & Run & Lv & Rear & A4' & X' & At).
 exists vs. exists g. exists p. exists rest. exists Rt. exists cr. exists dst. split;[exact Run|]. split;[exact Lv|]. split;[exact Rear|]. split;[exact RP|]. split;[exact RN|]. split;[exact A4'|]. split;[exact X'|].
 split;[exact Ex2|]. split;[rewrite Y2;exact Bd2|]. split;[exact Cp|exact At].
Qed.
