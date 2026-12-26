From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e705_end lin3e716_fields lin3e716_iter lin3e720_land lin3e729_caller lin3e729_slots lin3e786_switch lin3f27_fold lin3f27_link lin3h97_link lin3i03_meter lin3i08_ten lin3i42_low lin3i48_shape lin3i49_rows lin3r_rules lin3v05_band lin3v05_front lin3v06_grow lin3v08_fold lin3v13_scan lin3v15_faceg lin3v18_facew lin3v18_second lin3x05_face lin3x05_one lin3x05_site lin3x05_slot.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e437_six lin3e504_hist lin3e554_source lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e716_fields.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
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
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation occSite := lin3x05_site.occSite.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Notation guardsFW := lin3v18_facew.guardsFW.
Local Notation winFW := lin3v18_facew.winFW.
Local Notation frontFW := lin3v18_facew.frontFW.
Local Notation slots := lin3e720_land.slots.
Definition secondOcc k : lin3f27_fold.rowD :=
 let d:=lin3e437_six.secondD k in let r:=lin3e554_source.initialUpper k in let x:=lin3e653_start.horizonX k in
 (d,r,x,S (lin3e668_law.finalCall (S (rootDate k))),lin3e729_caller.returnFields d r x).
Lemma final_le C : lin3e668_law.finalCall C<=lin3e668_law.finalCall (S C)<=S (lin3e668_law.finalCall C).
Proof.
 unfold lin3e668_law.finalCall.
 pose proof (Nat.div_mod_eq (C-12) 4). pose proof (Nat.div_mod_eq (S C-12) 4).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (S C-12) 4 ltac:(lia)). lia.
Qed.
Lemma second_ordinary k : 12<=rootDate k -> rootDate k mod 4<>3 -> secondOcc k=lin3i48_shape.secondRow k.
Proof. intros L M. unfold secondOcc,lin3i48_shape.secondRow. cbv zeta. rewrite (lin3x05_slot.final_same _ L M). reflexivity. Qed.
Lemma occ_grow k z : 7<=k ->
 lin3f27_fold.rowsGrow (rowsW k z (secondOcc k))<=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)+4*Pnx (PK k)+rootDate k+20.
Proof.
 intro K. unfold rowsW,lin3v18_facew.rowsW,lin3i48_shape.rowsOf,secondOcc,lin3i48_shape.secondRow. cbv zeta.
 cbn [lin3f27_fold.rowsGrow].
 assert (E2:dP (lin3e437_six.secondD k)=4*Pnx (PK k)+8).
 { rewrite lin3i49_rows.dp2. change (upperP k) with (Pnx (PK k)). unfold Pnx. lia. }
 pose proof (final_le (rootDate k)) as F.
 pose proof (lin3v18_second.horizon_final k K) as Hx.
 assert (F4:lin3e668_law.finalCall (S (rootDate k))<=rootDate k).
 { unfold lin3e668_law.finalCall. apply Nat.Div0.div_le_upper_bound. lia. }
 unfold lin3f27_link.rowGrow.
 set (x:=lin3e653_start.horizonX k) in *. set (d:=lin3e437_six.secondD k) in *. set (r:=lin3e554_source.initialUpper k).
 set (m:=lin3e668_law.finalCall (rootDate k)) in *. set (m':=lin3e668_law.finalCall (S (rootDate k))) in *.
 assert (Sv:lin3e716_iter.savedCount d r x (x/2) (S m'-x)<=S m'/2).
 { replace (S m'-x) with (S (m'-x)) by lia. cbn [lin3e716_iter.savedCount].
   refine (Nat.le_trans _ _ _ (lin3v06_grow.wide_le d r (x+(m'-x))) _). apply Nat.Div0.div_le_mono. lia. }
 pose proof (Nat.div_mod_eq (S m') 2) as H2.
 pose proof (Nat.mul_le_mono_r (S m'-x) (S (S m-x)) (dP d+3) ltac:(lia)) as M. rewrite Nat.mul_succ_l in M.
 revert Sv H2 M. generalize (lin3e716_iter.savedCount d r x (x/2) (S m'-x)),(lin3e716_iter.savedCount d r x (x/2) (S m-x)),
  ((S m'-x)*(dP d+3)),((S m-x)*(dP d+3)),(S m'/2),(S m' mod 2),(x/2). intros. lia.
Qed.
Theorem occ_rear k (U:list run) ws (T:list run) :
 let C:=S (rootDate k) in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> lin3e786_switch.secondToll k=true -> U=lin3f27_fold.rowsRuns ws T ->
 lin3x05_site.occRear k U=
 lin3e716_iter.rearAfter d r C (mk2 C) (S (lastTurn k-C))
  (lin3e729_slots.slotRuns (dP d) (slots k C) (lin3f27_fold.rowsRuns (secondOcc k::ws) T)).
Proof.
 intros C d r K Toll ->. unfold lin3x05_site.occRear. cbv zeta. fold C d r. f_equal.
 unfold lin3x05_one.occBottom. fold C.
 rewrite (lin3i08_ten.second_row k C _ Toll ltac:(unfold C;pose proof (lin3v18_second.horizon_final k K);pose proof (final_le (rootDate k));lia)).
 change (dP d) with (upperP k).
 unfold lin3e716_fields.originalRear,lin3e729_slots.slotRuns. cbv zeta.
 destruct (slots k C) as [[[a G] x] b]. reflexivity.
Qed.
Definition lastPassO n (M:Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let m:=S n in let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 forall U (c:Q*tape),occSite n U c ->
  exists mid,c -[tm]->+ mid /\
   lin3i03_meter.metAt M m (lin3h97_link.frontS 9 (upperP k) fr (qe+wideMarker d r q)) (den (lin3x05_site.occRear k U)) mid.
Theorem pass_occ n z M fr qe :
 let k:=level n in let q:=lastTurn k in let C:=S (rootDate k) in
 7<=k -> C<=q -> lin3e786_switch.secondToll k=true -> lastPassO n M fr qe ->
 lin3x05_face.stopPassO n z M fr qe C (slots k C) (S q) (mk2 C) (secondOcc k).
Proof.
 intros k q C K Cq Toll LP. subst k q C.
 unfold lin3x05_face.stopPassO. cbv zeta. intros U w R c Site EU.
 pose proof (occ_rear (level n) U _ _ K Toll EU) as Rear. cbv zeta in Rear.
 destruct (LP U c Site) as (mid & Run & At).
 exists mid. split;[exact Run|].
 unfold lin3v15_faceg.passedG. cbv zeta.
 replace (S (lastTurn (level n))-S (rootDate (level n))) with (S (lastTurn (level n)-S (rootDate (level n)))) by lia.
 unfold rowsW,lin3v18_facew.rowsW. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 exact At.
Qed.
Theorem front_bandO n z fr qe u0 sv h lo hi HI fs v :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> rootDate k<=u0<=S (rootDate k) ->
 guardsFW n z fr qe u0 sv (S q) h (secondOcc k) lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 frontFW n z qe u0 sv (S q) (secondOcc k).
Proof.
 intros k q K U0 (Cm & Hh & _ & G1 & _) V1 V2 QL QH. subst k q.
 pose proof (occ_grow (level n) z ltac:(lia)) as LG.
 pose proof (lin3v06_grow.coarse_all n z K) as (R1 & R2 & R3 & Cn & G).
 unfold frontFW. cbv zeta. intros q' W.
 unfold winFW in W. cbv zeta in W. destruct W as [Lo Hi].
 cbn [lin3i42_low.rowsLowG lin3f27_fold.rowsGrow] in Lo,Hi.
 cbv zeta in R1,R2,R3,Cn,G,G1.
 unfold lin3i48_shape.rootRow in G. cbn [lin3f27_fold.rowsGrow] in G.
 destruct G1 as (_ & _ & _ & _ & Gw & _).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gw) as Sv0. clear Gw.
 assert (Sv:lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) u0
   (u0/2) (S (lastTurn (level n))-u0)<=u0/2+1).
 { revert Sv0. destruct (S (lastTurn (level n))-u0) as [|a].
   - intros _. cbn [lin3e716_iter.savedCount]. lia.
   - intro Sv0. change (lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) u0
       (u0/2) (S a)) with (lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0)
       u0 h (S a)). lia. }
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
 revert Lo Hi LG. generalize (lin3i42_low.rowsLowG (rowsW (level n) z (secondOcc (level n)))),
  (lin3f27_fold.rowsGrow (rowsW (level n) z (secondOcc (level n)))). intros low' grow' Lo Hi LG.
 revert Lo Hi LG G Sv QL QH R1 R2 R3 Cn C1 C2 TL EY EX EP EN HF HT L1 L2 Hz N K FX F5 V1 V2 Cm Hh U0.
 generalize (4^(5+z)),(P0K (level n)),(PK (level n)+3),(Pnx (PK (level n))+3),(dP (profile (level n) (S z))),
  (rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),
  (lin3i42_low.rowsLowG (lin3i48_shape.rowsOf (level n) z)),
  (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf (level n) z)).
 generalize (Pnx (PK (level n))),(PK (level n)).
 intros pn pk F p0 X Y T C q c low grow. intros.
 set (d:=S q-u0) in *.
 assert (D:d+u0=q+1) by (unfold d;lia).
 assert (A1:2*F+2<=v+4*d) by lia.
 assert (A2:3*(v+4*d)<=22*F) by lia.
 assert (B1:T+3<=F*X) by (rewrite EX;exact L2).
 assert (B2:F*X<=T+3*F).
 { rewrite EX. replace (2*p0+5) with ((2*p0+2)+3) by lia. rewrite Nat.mul_add_distr_l. lia. }
 pose proof (lin3v05_front.lin_lo v d X Y F T A1 B1 EY) as P1.
 pose proof (lin3v05_front.lin_hi v d X Y F T A2 B2 EY) as P2.
 clearbody d. revert Lo Hi LG G QL QH P1 P2 FX. generalize (v*X),(d*Y),(S (S q)-C),(F*X),(1024*X). intros vX dY e FXp X1k. intros.
 pose proof (Nat.div_mod_eq C 2) as H1. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)) as H2.
 pose proof (Nat.div_mod_eq u0 2) as H3. pose proof (Nat.mod_upper_bound u0 2 ltac:(lia)) as H4.
 revert G Hi LG Sv H1 H2 H3 H4. generalize (e*Y),(C/2),(C mod 2),(u0/2),(u0 mod 2). intros eY ch cm uh um. intros. unfold Pnx in *. lia.
Qed.
