From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e395_band lin3e41_tow lin3e504_hist lin3e584_row lin3e659_bound lin3e663_drift lin3e664_prefix lin3e664_solid lin3e671_law lin3e675_zero lin3e699_guard lin3e705_end lin3e705_gate lin3e707_train lin3e716_iter lin3e716_rear lin3e716_turn lin3e787_site lin3e787_visit lin3e91_chain lin3f27_fold lin3f27_link lin3h97_link lin3i03_meter lin3i22_rear lin3i39_rows lin3i42_low lin3i45_band lin3i47_put lin3i48_level lin3i48_shape lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v06_grow lin3v08_fold lin3v08_size lin3v13_scan lin3v14_face lin3v15_empty lin3v15_faceg lin3v16_wide.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_rear lin3e716_turn lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e787_visit.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_site lin3e91_chain.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e91_chain lin3e787_site lin3e705_gate lin3e716_turn lin3e716_rear lin3e716_iter lin3i45_band.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation stopPass := lin3v14_face.stopPass.
Local Notation guardsF := lin3v14_face.guardsF.
Local Notation frontF := lin3v14_face.frontF.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Definition uWide n : nat := turnsLeft (S n) (tailPairs (lastTurn (level n))).
Definition frWF n : lin3f27_link.front := lin3i39_rows.entryFront (Nat.even (uWide n)).
Definition qeWF n : nat :=
 let k:=level n in let q:=lastTurn k in PK k+4+uWide n*(PK k+3)+tailWait q.
Theorem stop_pass_mergeFour_fold n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k mod 4=3 -> 7<=k -> lin3i48_level.closedW n z ->
 stopPass n z (lin3e395_band.initial_width m (Fb1R m)) (frWF n) (qeWF n) (S (S q)) (C/2).
Proof.
 intros m k q C K4 K (H & Count & (In & Test & M & Fit & Force & Digit) & (U4 & J0 & Jc) & (First & Mk & Cq & Toll & Hx & _)).
 unfold lin3v14_face.stopPass. cbv zeta. intros U w R c Site EU.
 pose proof (lin3i48_shape.rear_rows k U _ _ First Mk Toll Hx EU) as Rear. cbv zeta in Rear.
 destruct (lin3v16_wide.site_front_fold n U c K4 K H Count Site In Test M Fit Force Digit U4 J0 Jc) as (mid & Run & At).
 exists mid. split;[exact Run|]. unfold lin3v14_face.passed. cbv zeta.
 match type of Rear with _=lin3e716_iter.rearAfter ?d ?r ?u0 ?m0 _ ?B =>
   destruct (lin3i47_put.put_rear d r u0 m0 (lastTurn (level n)) B Cq) as (Ew & Es) end.
 unfold qeWF,frWF,uWide. cbv zeta. unfold lin3i48_shape.rowsOf.
 subst m. subst k. subst q C.
 rewrite Es,<-Ew,<-Rear. exact At.
Qed.
Theorem front_band2 n z fr qe h lo hi HI fs v :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> guardsF n z fr qe (S (S q)) h lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 frontF n z qe (S (S q)).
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
   (rootDate (level n)/2) (S (S (lastTurn (level n)))-rootDate (level n))<=rootDate (level n)/2+1).
 { revert Sv0. destruct (S (S (lastTurn (level n)))-rootDate (level n)) as [|a].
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
 set (d:=S (S q)-C) in *.
 assert (D:d+C=q+2) by (unfold d;lia).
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
Lemma turns_wide n :
 lin3v08_fold.uT n<=uWide n+2 /\ uWide n<=lin3v08_fold.uT n+2.
Proof.
 unfold uWide,lin3v08_fold.uT,lin3e705_end.turnsLeft,lin3e705_gate.tailPairs.
 generalize (cntA (S n) false),(lin3e705_end.leftCount (S n)),(lastTurn (level n)). intros c l q.
 pose proof (Nat.div_mod_eq (c-2*(18+4*q+2)-l) 2) as E1.
 pose proof (Nat.mod_upper_bound (c-2*(18+4*q+2)-l) 2 ltac:(lia)) as E2.
 pose proof (Nat.div_mod_eq (c-2*(18+4*S q)-l) 2) as E3.
 pose proof (Nat.mod_upper_bound (c-2*(18+4*S q)-l) 2 ltac:(lia)) as E4.
 revert E1 E2 E3 E4.
 generalize ((c-2*(18+4*q+2)-l)/2),((c-2*(18+4*q+2)-l) mod 2),((c-2*(18+4*S q)-l)/2),((c-2*(18+4*S q)-l) mod 2).
 intros. lia.
Qed.
Theorem front_wideF n z h lo hi HI fs :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> guardsF n z (frWF n) (qeWF n) (S (S q)) h lo hi HI fs -> frontF n z (qeWF n) (S (S q)).
Proof.
 intros k q K Gd. destruct (turns_wide n) as [T1 T2].
 apply (front_band2 n z _ _ h lo hi HI fs (uWide n) K Gd);
  try lia; unfold qeWF,lin3e705_gate.tailWait; cbv zeta; subst k q; lia.
Qed.
Theorem merge_four_fold_all n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3i48_level.entryW n z -> lin3i48_level.closedW n z ->
 guardsF n z (frWF n) (qeWF n) (S (S q)) (C/2) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Ek K4 Z1 Zc Ew Cl Gd Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (Cap:lin3v08_fold.capT n (S z)).
 { apply lin3v08_size.cap_step_two;[lia|].
   apply Nat.even_spec. unfold k,n,level in K4. exists (2*((S (S (S n0))+2)/4)).
   pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. lia. }
 pose proof Cl as (_ & _ & _ & _ & (_ & _ & Cq & _ & _ & X & T3 & F4 & Ab)).
 exact (lin3v14_face.face_step n0 z _ _ _ _ _ src lo hi HI fs Ek N4 Z1 Zc Ew
   (conj X (conj T3 (conj F4 Ab)))
   (stop_pass_mergeFour_fold n z K4 ltac:(fold k;lia) Cl) Gd
   (front_wideF n z _ lo hi HI fs Ek Gd) Cap Start Nx).
Qed.
Definition wideSideF n : Prop :=
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 lin3i45_band.wideFour k q /\ 2*(18+4*q)+12<=cntA m false /\
 (lin3e664_solid.intact d r (S q) h /\ lin3e664_prefix.permit d r (S q) /\ h<=S q /\ lin3e675_zero.fitsRow d r (S q) h /\
  lin3e663_drift.forced d r (S q) /\ lin3e716_turn.digitOK d r (S q)) /\
 4<=uWide n /\ 0<wideMarker d r (S q) /\ wideMarker d r (S q)<=lin3e707_train.ceiling k.
Theorem wide_last_fold n U (c:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 k mod 4=3 -> 7<=k -> wideSideF n -> siteAt n U c ->
 exists mid,c -[tm]->+ mid /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) (frWF n) (qeWF n+wideMarker d r (S q)))
   (den (lin3e716_rear.putRear d r (S q) (wideMarker d r q) (lin3e787_visit.lastRear k U))) mid.
Proof.
 intros m k q d r K4 K (H & Count & (In & Test & M & Fit & Force & Digit) & (U4 & J0 & Jc)) Site.
 exact (lin3v16_wide.site_front_fold n U c K4 K H Count Site In Test M Fit Force Digit U4 J0 Jc).
Qed.
Theorem stop_pass_mergeFour_fold_empty n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k mod 4=3 -> 7<=k -> wideSideF n -> lin3v15_faceg.rootE n ->
 lin3v15_faceg.stopPassG n z (lin3e395_band.initial_width m (Fb1R m)) (frWF n) (qeWF n) (S C)
  (lin3v15_empty.emptySlot k) (S (S q)) (S (mk2 C)).
Proof.
 intros m k q C K4 K Sd (Em & Cq & Toll & Hx).
 unfold lin3v15_faceg.stopPassG. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v15_empty.empty_rear k U _ _ K Em Toll Hx EU) as Rear. cbv zeta in Rear.
 destruct (wide_last_fold n U c K4 K Sd Site) as (mid & Run & At). cbv zeta in At.
 exists mid. split;[exact Run|]. unfold lin3v15_faceg.passedG. cbv zeta.
 match type of Rear with _=lin3e716_iter.rearAfter ?d ?r ?u0 ?m0 _ ?B =>
   destruct (lin3i47_put.put_rear d r u0 m0 (lastTurn (level n)) B Cq) as (Ew & Es) end.
 unfold lin3i48_shape.rowsOf.
 subst m. subst k. subst q C.
 rewrite Es,<-Ew,<-Rear. exact At.
Qed.
Lemma cap_fold n0 z : let n:=S n0 in level n=z+7 -> level n mod 4=3 -> lin3v08_fold.capT n (S z).
Proof.
 intros n Ek K4.
 apply lin3v08_size.cap_step_two;[unfold n,level in Ek;lia|].
 apply Nat.even_spec. unfold n,level in K4. exists (2*((S (S (S n0))+2)/4)).
 pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. lia.
Qed.
Theorem merge_four_fold_empty n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 wideSideF n -> lin3v15_faceg.rootE n ->
 lin3i48_level.entryW n z -> shapeF n z ->
 lin3v15_faceg.guardsFG n z (frWF n) (qeWF n) (S C) (lin3v15_empty.emptySlot k) (S (S q)) (S (mk2 C)) lo hi HI fs ->
 lin3v15_faceg.frontFG n z (qeWF n) (S C) (lin3v15_empty.emptySlot k) (S (S q)) ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Ek K4 Z1 Zc Sd Rt Ew Sh Gd Fr Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 exact (lin3v15_faceg.face_stepG n0 z _ _ _ _ _ _ _ src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (stop_pass_mergeFour_fold_empty n z K4 ltac:(fold k;lia) Sd Rt) Gd Fr (cap_fold n0 z Ek K4) Start Nx).
Qed.
