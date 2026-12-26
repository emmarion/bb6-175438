From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e227_relay lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e456_mar lin3e504_hist lin3e56_memo lin3e584_row lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e714_train lin3e716_iter lin3e72_ind lin3e787_stop lin3f01_guard lin3f01_site lin3f27_fold lin3f27_link lin3i08_join lin3i18_cap lin3i22_rear lin3i42_low lin3i48_level lin3i48_shape lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v06_grow lin3v08_fold lin3v13_scan lin3v14_cross lin3v14_face.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard lin3e700_space.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e223_cycle lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e221_blocks lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_cycle lin3e223_place lin3e221_blocks lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e700_space lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation guardsF := lin3v14_face.guardsF.
Local Notation frontF := lin3v14_face.frontF.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Theorem front_band n z fr qe h lo hi HI fs v :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> guardsF n z fr qe (S q) h lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 frontF n z qe (S q).
Proof.
 intros k q K (Cm & Hh & _ & G1 & _) V1 V2 QL QH. subst k q.
 pose proof (lin3v06_grow.coarse_all n z K) as (R1 & R2 & R3 & Cn & G).
 unfold lin3v14_face.frontF. cbv zeta. intros q' W.
 unfold lin3v14_face.winF in W. cbv zeta in W. destruct W as [Lo Hi].
 unfold lin3v14_face.rootRowF in Lo,Hi. cbn [lin3i42_low.rowsLowG lin3f27_fold.rowsGrow] in Lo,Hi.
 cbv zeta in R1,R2,R3,Cn,G,G1.
 unfold lin3i48_shape.rootRow in G. cbn [lin3f27_fold.rowsGrow] in G.
 destruct G1 as (_ & _ & _ & _ & Gw & _).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gw) as Sv0. clear Gw.
 assert (Sv:lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) (rootDate (level n))
   (rootDate (level n)/2) (S (lastTurn (level n))-rootDate (level n))<=rootDate (level n)/2+1).
 { revert Sv0. destruct (S (lastTurn (level n))-rootDate (level n)) as [|a].
   - intros _. cbn [lin3e716_iter.savedCount]. lia.
   - intro Sv0. change (lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) (rootDate (level n))
       (rootDate (level n)/2) (S a)) with (lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0)
       (rootDate (level n)) h (S a)). lia. }
 clear Sv0.
 unfold lin3f27_link.rowGrow in G,Hi.
 destruct (lin3v05_band.top_facts (level n) z K) as (HF & HT & L1 & L2 & Hz & _ & _). cbv zeta in HF,HT,L1,L2.
 assert (N:n=z+3) by (unfold level in K;lia).
 destruct (lin3v05_front.cnt_closed (S n)) as [C1 C2].
 replace (S n+2) with (S (5+z)) in C1,C2 by lia. rewrite Nat.pow_succ_r' in C1,C2.
 assert (F5:1024<=4^(5+z)).
 { pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(lia) ltac:(lia)) as H5. change (4^5) with 1024 in H5. exact H5. }
 assert (TL:2*turnsLeft (S n) (18+4*lastTurn (level n)+2)+8*lastTurn (level n)+43>=cntA (S n) false /\
   2*turnsLeft (S n) (18+4*lastTurn (level n)+2)+8*lastTurn (level n)+41<=cntA (S n) false).
 { unfold lin3e705_end.turnsLeft,lin3e705_end.leftCount.
   revert Cn. generalize (cntA (S n) false),(lastTurn (level n)). intros c q Cn.
   destruct (Nat.even c);
    (match goal with |- context [?w/2] => pose proof (Nat.div_mod_eq w 2) as E1;
       pose proof (Nat.mod_upper_bound w 2 ltac:(lia)) as E2;revert E1 E2;generalize (w/2),(w mod 2) end);
    intros a b E1 E2;split;lia. }
 unfold lin3v08_fold.uT in V1,V2.
 set (u:=turnsLeft (S n) (18+4*lastTurn (level n)+2)) in *. clearbody u.
 match type of Sv with ?a<=_ => set (sc1:=a) in *;clearbody sc1 end.
 match type of G with ?a+_+_+_+_+_<=_ => set (sc2:=a) in *;clearbody sc2 end.
 change (dP (lowD (level n) 3)) with (Pnx (PK (level n))) in Lo,G,Hi.
 assert (EY:Pnx (PK (level n))+3+1=4*(PK (level n)+3)) by (unfold Pnx;lia).
 assert (EX:PK (level n)+3=2*P0K (level n)+5) by (unfold PK;lia).
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 assert (EN:Pnx (PK (level n))+3=4*PK (level n)+11) by (unfold Pnx;lia).
 pose proof (Nat.mul_le_mono_r _ _ (PK (level n)+3) F5) as FX.
 revert Lo Hi G Sv QL QH R1 R2 R3 Cn C1 C2 TL EY EX EP EN HF HT L1 L2 Hz N K FX F5 V1 V2 Cm Hh.
 generalize (4^(5+z)),(P0K (level n)),(PK (level n)+3),(Pnx (PK (level n))+3),(dP (profile (level n) (S z))),
  (rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),
  (lin3i42_low.rowsLowG (lin3i48_shape.rowsOf (level n) z)),
  (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf (level n) z)).
 generalize (Pnx (PK (level n))),(PK (level n)).
 intros pn pk F p0 X Y T C q c low grow. intros.
 set (d:=S q-C) in *.
 assert (D:d+C=q+1) by (unfold d;lia).
 assert (A1:2*F+2<=v+4*d) by lia.
 assert (A2:3*(v+4*d)<=22*F) by lia.
 assert (B1:T+3<=F*X) by (rewrite EX;exact L2).
 assert (B2:F*X<=T+3*F).
 { rewrite EX. replace (2*p0+5) with ((2*p0+2)+3) by lia. rewrite Nat.mul_add_distr_l. lia. }
 pose proof (lin3v05_front.lin_lo v d X Y F T A1 B1 EY) as P1.
 pose proof (lin3v05_front.lin_hi v d X Y F T A2 B2 EY) as P2.
 clearbody d. revert Lo Hi G QL QH P1 P2 FX. generalize (v*X),(d*Y),(S (S q)-C),(F*X),(1024*X). intros vX dY e FXp X1k. intros.
 pose proof (Nat.div_mod_eq C 2) as H1. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)) as H2.
 revert G Hi Sv H1 H2. generalize (e*Y),(C/2),(C mod 2). intros eY ch cm. intros. unfold Pnx in *. lia.
Qed.
Lemma turns_near n :
 let q:=lastTurn (level n) in let v:=turnsLeft (S n) (S (18+4*q)) in
 lin3v08_fold.uT n<=v /\ v<=lin3v08_fold.uT n+1.
Proof.
 cbv zeta. unfold lin3v08_fold.uT,lin3e705_end.turnsLeft.
 generalize (cntA (S n) false),(lin3e705_end.leftCount (S n)),(lastTurn (level n)). intros c l q.
 pose proof (Nat.div_mod_eq (c-2*(18+4*q+2)-l) 2) as E1.
 pose proof (Nat.mod_upper_bound (c-2*(18+4*q+2)-l) 2 ltac:(lia)) as E2.
 pose proof (Nat.div_mod_eq (c-2*S (18+4*q)-l) 2) as E3.
 pose proof (Nat.mod_upper_bound (c-2*S (18+4*q)-l) 2 ltac:(lia)) as E4.
 revert E1 E2 E3 E4.
 generalize ((c-2*(18+4*q+2)-l)/2),((c-2*(18+4*q+2)-l) mod 2),((c-2*S (18+4*q)-l)/2),((c-2*S (18+4*q)-l) mod 2).
 intros. lia.
Qed.
Theorem front_crossF n z h lo hi HI fs :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> guardsF n z lin3f27_link.FE (lin3v14_cross.qeCrossF n) (S q) h lo hi HI fs ->
 frontF n z (lin3v14_cross.qeCrossF n) (S q).
Proof.
 intros k q K Gd. destruct (turns_near n) as [T1 T2]. cbv zeta in T1,T2.
 apply (front_band n z _ _ h lo hi HI fs (turnsLeft (S n) (S (18+4*lastTurn (level n)))) K Gd);
  try lia; unfold lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra; cbv zeta; subst k q; lia.
Qed.
Theorem front_crossP n z h lo hi HI fs :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> guardsF n z lin3f27_link.FE (lin3v14_cross.qeCrossP n) (S q) h lo hi HI fs ->
 frontF n z (lin3v14_cross.qeCrossP n) (S q).
Proof.
 intros k q K Gd. destruct (turns_near n) as [T1 T2]. cbv zeta in T1,T2.
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(unfold k,level in K;lia)) as S1.
 replace (S n+4) with (S (level n)) in S1 by (unfold level;lia).
 rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;lia)) in S1.
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 apply (front_band n z _ _ h lo hi HI fs (turnsLeft (S n) (S (18+4*lastTurn (level n)))) K Gd);
  try lia; unfold lin3v14_cross.qeCrossP,lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC; cbv zeta;
  subst k q; revert S1 EP;
  generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))),(turnsLeft (S n) (S (18+4*lastTurn (level n)))*(PK (level n)+3));
  intros lp vX S1 EP; lia.
Qed.
Theorem cross_two_pinch_all n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_site.tailGuard n q CrossTwo ->
 lin3i08_join.trailOK n -> lin3v14_cross.rootF n ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsF n z lin3f27_link.FE (lin3v14_cross.qeCrossP n) (S q) (mk2 C) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Ek K4 Z1 Zc Stop Tg Tr Rt Ew Sh Gd Start Nx.
 exact (lin3v14_cross.cross_two_step_pinch n0 z src lo hi HI fs Ek K4 Z1 Zc Stop Tg Tr Rt Ew Sh Gd
   (front_crossP n z _ lo hi HI fs Ek Gd) Start Nx).
Qed.
Theorem cross_two_fold_all n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let d:=twoExtra (S (S (3+2*q))) in let j:=nextEight (20+8*q+8) in
 let u:=turnsLeft m (S (18+4*q)) in let jj:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_site.tailGuard n q CrossTwo ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> lin3f01_guard.tailArith k q CrossTwo ->
 lin3e223_cycle.gates k (20+8*q+8) (S (S (3+2*q))) -> enables k j d -> ~enables k (j+2) (S d) -> 4<=u ->
 lin3v14_cross.qeCrossF n+jj+2<=lin3e714_train.limit (upperP k) -> (Nat.even u=false -> 0<jj) ->
 lin3v14_cross.rootF n ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsF n z lin3f27_link.FE (lin3v14_cross.qeCrossF n) (S q) (mk2 C) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n m k q C d j u jj Ek K4 Z1 Zc Stop Tg Room Count Ar Gt En Nen U4 Lim Pos Rt Ew Sh Gd Start Nx.
 exact (lin3v14_cross.cross_two_step_fold n0 z src lo hi HI fs Ek K4 Z1 Zc Stop Tg Room Count Ar Gt En Nen U4 Lim Pos
   Rt Ew Sh Gd (front_crossF n z _ lo hi HI fs Ek Gd) Start Nx).
Qed.
