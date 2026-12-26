From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e456_mar lin3e504_hist lin3e525_plan lin3e56_memo lin3e570_row lin3e584_row lin3e594_prefix lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_prefix lin3e664_solid lin3e668_law lin3e669_origin lin3e671_law lin3e672_lean lin3e675_zero lin3e695_base lin3e699_guard lin3e700_space lin3e705_end lin3e705_gate lin3e707_train lin3e712_rest lin3e714_train lin3e715_saved lin3e716_iter lin3e716_rear lin3e716_turn lin3e720_land lin3e725_tag lin3e729_slots lin3e72_ind lin3e774_residue lin3e786_switch lin3e787_pair lin3e787_stop lin3e83_law lin3e91_chain lin3ex7_c_w12_level lin3ex7_c_w13_fold lin3ex7_c_w16_fold lin3ex7_c_w16_occrow lin3ex7_pow lin3f10_guard lin3f16_older lin3f27_fold lin3f27_link lin3h97_link lin3i03_meter lin3i05_law lin3i08_pass lin3i09_trail lin3i18_cap lin3i22_rear lin3i39_rows lin3i42_link lin3i42_low lin3i45_ascent lin3i45_band lin3i45_tail lin3i47_metfront lin3i47_put lin3i48_level lin3i48_shape lin3i49_form lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v05_step lin3v06_coarse lin3v06_grow lin3v08_fold lin3v10_fold lin3v13_link lin3v13_scan lin3v15_faceg lin3v16_mfour lin3v18_facew lin3v18_second lin3w01_gen lin3w03_size lin3w11_size lin3w13_rootg lin3w23_marker lin3x01_empty lin3x01_last lin3x05_case lin3x05_cross lin3x05_face lin3x05_guard lin3x05_last lin3x05_pass lin3x05_shape lin3x05_site lin3x05_slot.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e570_row lin3e594_prefix lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e672_lean lin3e675_zero.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_rear lin3e716_turn lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e525_plan lin3e668_law lin3e669_origin lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e695_base.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest.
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
From L3 Require Import lin3e35_kap lin3e223_place lin3e672_lean lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e786_switch lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Local Opaque secondToll pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Local Transparent pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e672_lean lin3e570_row lin3e504_hist lin3e137_cnt lin3e91_chain lin3e669_origin lin3e695_base lin3e525_plan lin3e787_pair lin3e700_space lin3e705_gate lin3e716_turn lin3e716_rear lin3e716_iter lin3e712_rest lin3i45_band lin3i45_ascent lin3i45_tail.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3ex7_c_w12_level.levelT.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Notation guardsFW := lin3v18_facew.guardsFW.
Local Notation winFW := lin3v18_facew.winFW.
Local Notation frontFW := lin3v18_facew.frontFW.
Local Notation slots := lin3e720_land.slots.
Local Notation occCase := lin3x05_site.occCase.
Local Notation occRear := lin3x05_site.occRear.
Local Notation occSite := lin3x05_site.occSite.
Local Notation uWide := lin3v16_mfour.uWide.
Local Open Scope nat_scope.
Theorem occ_plus k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let q:=lastTurn k in let h:=wideMarker d r q in
 7<=k -> occCase k -> 0<wideMarker d r (S q) ->
 S C<q /\ 0<h /\ lin3v13_scan.guardsV d r (S C) (mk2 (S C)) (S (S q)-S C) /\
 (intact d r (S q) h /\ permit d r (S q) /\ h<=S q /\ fitsRow d r (S q) h /\ forced d r (S q) /\ digitOK d r (S q)).
Proof.
 intros C d r q h K Case Pos.
 pose proof (lin3x05_site.case_odd k Case) as Odd. fold C in Odd.
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 pose proof (lin3x05_site.occ_next k C K F Odd) as Ready. cbv zeta in Ready. fold d r in Ready.
 pose proof (lin3x01_empty.empty_before k K) as U. fold C q in U.
 destruct (bottom_ready k K) as [V _]. fold d r in V.
 assert (Lq:0<h).
 { destruct (Ready (q-S C)) as (_ & _ & Fo & _). replace (S C+(q-S C)) with q in Fo by lia.
   pose proof (proj2 (next_bar d r q 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as B. unfold h. lia. }
 destruct (lin3x05_guard.occ_layers k K Lq Odd (lin3x05_guard.case_cap k K Case)) as (Cq & Sw). fold C d r q in Cq,Sw.
 pose proof (Ready (S (q-S C))) as Kp. cbn [lin3e716_iter.savedCount] in Kp.
 replace (S C+S (q-S C)) with (S q) in Kp by lia. replace (S C+(q-S C)) with q in Kp by lia. fold h in Kp.
 split;[exact Cq|]. split;[exact Lq|]. split.
 - replace (S (S q)-S C) with (S (S (q-S C))) by lia.
   intros a A. destruct (Nat.eq_dec a (S (q-S C))) as [E|E];[|exact (Sw a ltac:(lia))].
   subst a. cbv zeta. cbn [lin3e716_iter.savedCount].
   replace (S C+S (q-S C)) with (S q) by lia. replace (S C+(q-S C)) with q by lia. fold h.
   split;[exact Pos|]. split;[exact Kp|].
   split;[exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|]. left. left.
   destruct (Ready (q-S C)) as (_ & _ & Fo & _). replace (S C+(q-S C)) with q in Fo by lia.
   pose proof (proj2 (next_bar d r q 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as B.
   change (lin3e663_rate.retreat 0) with 17 in B. fold h in B. lia.
 - destruct Kp as (M & Fit & Fo & Di & Pe).
   split;[exact (proj1 (proj2 (lin3e664_prefix.usable d r q V)))|]. exact (conj Pe (conj M (conj Fit (conj Fo Di)))).
Qed.
Theorem occ_wide_pass n U c :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 let u:=turnsLeft m (tailPairs q) in let j:=wideMarker d r (S q) in
 k mod 4=2 -> 7<=k -> wideFour k q -> 2*(18+4*q)+12<=cntA m false ->
 occSite n U c ->
 intact d r (S q) h -> permit d r (S q) -> h<=S q -> fitsRow d r (S q) h ->
 forced d r (S q) -> digitOK d r (S q) ->
 4<=u -> 0<j -> j<=lin3e707_train.ceiling k ->
 exists dst,c -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) (lin3i48_level.frOf n) (lin3i48_level.qeOf n+j)) (den (putRear d r (S q) h (occRear k U))) dst.
Proof.
 intros m k q d r h u j K4 K H Count (_ & _ & Sel) In Test M Fit Force Digit U4 J0 Jc.
 fold k q in Sel. rewrite (wide_stop k q H) in Sel.
 change (pairSite n q (occRear k U) MergeFour c) in Sel.
 pose proof (room_to_cross n K) as Room. fold k q in Room.
 destruct (bottom_ready k K) as [V Rap]. pose proof (root_lined k K) as L.
 fold d r in V,Rap. fold d in L.
 set (rear:=occRear k U) in *.
 assert (Old:kept d r (S q) h rear [(passGaps d r (S q) h,None,None)] rear).
 { split;[exact In|]. reflexivity. }
 destruct (turn_kept d r (S q) h rear _ rear V Rap L Test Old M Fit Force Digit)
   as (Y & pre & T1 & post & Eq & Act & Solid & Out).
 change (walks (dP d) (rowIn d r (S q)) pre Y post T1) in Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 assert (E0:den (trailRuns (previousGaps k q) rear) 0inf=denZ (upperP k) pre Y).
 { unfold denZ. change (upperP k) with (dP d). rewrite <-Eq. reflexivity. }
 destruct (site_wide_tail n q rear c pre post Y T1 Room (chooses_wide k q K H) Count Sel E0 Act)
   as (mid & Run & Pay & At).
 assert (Out':runsZ (upperP (level n)) post T1=
   trailRuns (previousGaps (level n) (S (lastTurn (level n)))) (putRear d r (S q) h rear)) by exact Out.
 cbv zeta in At. rewrite Out' in At. clear Out Out' Eq Act E0.
 destruct (lin3i05_law.two_left n K4) as (Ev & Two). fold m in Ev,Two.
 pose proof (chooses_wide k q K H) as Lift.
 destruct (lin3e715_saved.saved_gaps k (S q) K) as (Len & Tg). fold d r j in Len.
 assert (Ne:previousGaps k (S q)<>[]).
 { intro C. rewrite C in Len. cbn in Len. lia. }
 destruct (lin3i47_metfront.met_wide_front n q (Fb1R m) _ _ mid Ev Two Room Count Lift U4 Pay Tg Ne
   ltac:(rewrite Len;exact Jc) At) as (dst & Go & End).
 fold m k u in End. rewrite Len in End.
 exists dst. exact (conj (progress_trans _ _ _ _ Run Go) End).
Qed.
Theorem occ_wide_stop n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=S (rootDate k) in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 k=z+7 -> k mod 4=2 -> wideFour k q -> occCase k -> 0<wideMarker d r (S q) -> lin3e786_switch.secondToll k=true ->
 lin3x05_face.stopPassO n z (lin3i08_pass.startMeter m (Fb1R m)) (lin3i48_level.frOf n) (lin3i48_level.qeOf n) C (slots k C) (S (S q)) (mk2 C) (secondOcc k).
Proof.
 intros m k q C d r Kz K4 W Case Pos Toll. assert (K:7<=k) by (clear - Kz;lia).
 destruct (occ_plus k K Case Pos) as (Cq & _ & _ & (In & Test & M & Fit & Force & Digit)). fold C d r q in Cq,In,Test,M,Fit,Force,Digit.
 destruct (lin3x01_last.wide_turns n z Kz) as [U _].
 pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(lia) ltac:(lia)) as F5. change (4^5) with 1024 in F5.
 unfold lin3x05_face.stopPassO. cbv zeta. intros U0 w R c Site EU.
 pose proof (lin3x05_pass.occ_rear k U0 _ _ K Toll EU) as Rear. cbv zeta in Rear. fold k C d r q in Rear.
 destruct (occ_wide_pass n U0 c K4 K W (lin3w01_gen.trail_count n z Kz) Site In Test M Fit Force Digit
   ltac:(unfold lin3v16_mfour.uWide in U;clear - U F5;lia) Pos (lin3w01_gen.marker_ceiling n z Kz)) as (mid & Run & At).
 fold k q d r in At.
 exists mid. split;[exact Run|].
 unfold lin3v15_faceg.passedG. cbv zeta. fold k q d r m.
 destruct (lin3i47_put.put_rear d r C (mk2 C) q
   (lin3e729_slots.slotRuns (dP d) (slots k C) (lin3f27_fold.rowsRuns (rowsW k z (secondOcc k)) (runsZ (dP (profile k (S z))) w R))) ltac:(clear - Cq;lia)) as (Ew & Es).
 rewrite Es,<-Ew. unfold rowsW,lin3v18_facew.rowsW. rewrite <-Rear. exact At.
Qed.
Theorem occ_guard2 k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let q:=lastTurn k in
 7<=k -> occCase k -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z -> 2*(8*k+64)<=C ->
 0<wideMarker d r (S q) -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S (S q))+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ mk2 (S C)<=S C/2+1 /\
 lin3v13_link.rowGuardV 9 d r (S C) (mk2 (S C)) (S (S q)) (slots k (S C)) (fr,3) lo hi.
Proof.
 intros C d r q K Case X4 Big Lq Nf Lo Hi.
 pose proof (lin3x05_site.case_odd k Case) as Odd. fold C in Odd.
 destruct (lin3x05_guard.occ_slots k K ltac:(fold C;lia) Odd X4) as [Bg _].
 destruct (occ_plus k K Case Lq) as (Cq & _ & Sw & _). fold C d r q in Cq,Sw.
 split;[exact Cq|]. split;[exact (lin3v10_fold.marker_half (S C))|].
 assert (Et:S (S q)-S C=S (S q-S C)) by lia.
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et in *.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (mk2 (S C)) (S (S q-S C))=wideMarker d r (S q)).
 { cbn [lin3e716_iter.savedCount]. replace (S C+(S q-S C)) with (S q) by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k (S C) K ltac:(lia))|].
 split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags d r (S q) (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r (S q));[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r (S q))=(fr,3)).
 { destruct (wideMarker d r (S q));[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
Theorem front_bandO2 n z fr qe u0 sv h lo hi HI fs v :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> rootDate k<=u0<=S (rootDate k) ->
 guardsFW n z fr qe u0 sv (S (S q)) h (secondOcc k) lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 frontFW n z qe u0 sv (S (S q)) (secondOcc k).
Proof.
 intros k q K U0 (Cm & Hh & _ & G1 & _) V1 V2 QL QH. subst k q.
 pose proof (lin3x05_pass.occ_grow (level n) z ltac:(lia)) as LG.
 pose proof (lin3v06_grow.coarse_all n z K) as (R1 & R2 & R3 & Cn & G).
 unfold frontFW. cbv zeta. intros q' W.
 unfold winFW in W. cbv zeta in W. destruct W as [Lo Hi].
 cbn [lin3i42_low.rowsLowG lin3f27_fold.rowsGrow] in Lo,Hi.
 cbv zeta in R1,R2,R3,Cn,G,G1.
 unfold lin3i48_shape.rootRow in G. cbn [lin3f27_fold.rowsGrow] in G.
 destruct G1 as (_ & _ & _ & _ & Gw & _).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gw) as Sv0. clear Gw.
 assert (Sv:lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) u0
   (u0/2) (S (S (lastTurn (level n)))-u0)<=u0/2+1).
 { revert Sv0. destruct (S (S (lastTurn (level n)))-u0) as [|a].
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
 set (d:=S (S q)-u0) in *.
 assert (D:d+u0=q+2) by (unfold d;lia).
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
Theorem occ_sizes2 n z qe h : level n=z+7 ->
 let k:=level n in let q:=lastTurn k in let C:=S (rootDate k) in let T:=dP (profile k (S z)) in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 let u:=turnsLeft (S n) h in let gr:=lin3f27_link.rowGrow d r C (S (S q)) in let gs:=lin3f27_fold.rowsGrow (rowsW k z (secondOcc k)) in
 18+4*q<=h<=18+4*q+4 ->
 PK k+3+u*(PK k+3)<=qe -> qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 T+39+(2*(3+z)+1)<=qe /\ qe+gr+gs+gs+4<=lin3e714_train.limit (Pnx (upperP k)) /\ qe+gr+3<=lin3e714_train.limit (upperP k) /\
 qe+wideMarker d r (S q)+2<=lin3e714_train.limit (upperP k).
Proof.
 intros Kz k q C T d r u gr gs Hh Q1 Q2. assert (K:7<=k) by (unfold k;clear - Kz;lia).
 destruct (lin3w11_size.stop_sizes n z qe h (S (S q)) Kz Hh (conj (le_S _ _ (le_n _)) (le_n _)) Q1 Q2) as (A & B & B2). cbv zeta in A,B,B2. fold k q d r T in A,B,B2.
 pose proof (lin3x05_pass.occ_grow k z K) as G. fold gs in G.
 pose proof (lin3w03_size.limit_up k z Kz) as L. fold T in L.
 pose proof (lin3w03_size.root_floor k z) as F. fold T in F.
 pose proof (lin3v06_coarse.dates_digits n z Kz) as (D1 & D2 & D3 & D4). cbv zeta in D1,D2,D3,D4. fold k q in D1,D2,D3,D4.
 pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls.
 assert (F5:1024<=4^(5+z)).
 { pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(lia) ltac:(lia)) as H5. change (4^5) with 1024 in H5. exact H5. }
 assert (Cq:S (rootDate k)<q) by (revert D2 D3 F5;generalize (4^(5+z));clear;intros;lia).
 assert (L2:2*lin3e714_train.limit (upperP k)<=lin3e714_train.limit (Pnx (upperP k))).
 { unfold lin3e714_train.limit. replace (4*Pnx (upperP k)+16) with (2*(2*(4*upperP k+16)-8)) by (unfold Pnx;lia).
   generalize (upperP k). clear. intro p. rewrite !Nat.pow_2_r. nia. }
 assert (Eg:gr+(dP d+3)<=lin3f27_link.rowGrow d r (rootDate k) (S (S q))+1 /\ wideMarker d r (S q)<=gr).
 { unfold gr,C,lin3f27_link.rowGrow.
   replace (S (S q)-S (rootDate k)) with (S (S q-S (rootDate k))) by (clear - Cq;lia).
   replace (S (S q)-rootDate k) with (S (S (S q-S (rootDate k)))) by (clear - Cq;lia).
   cbn [lin3e716_iter.savedCount].
   replace (S (rootDate k)+(S q-S (rootDate k))) with (S q) by (clear - Cq;lia).
   replace (rootDate k+S (S q-S (rootDate k))) with (S q) by (clear - Cq;lia).
   pose proof (Nat.div_mod_eq (rootDate k) 2) as E1. pose proof (Nat.div_mod_eq (S (rootDate k)) 2) as E2.
   pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(clear;lia)) as E3. pose proof (Nat.mod_upper_bound (S (rootDate k)) 2 ltac:(clear;lia)) as E4.
   rewrite (Nat.mul_succ_l (S (S q-S (rootDate k)))).
   set (w:=S (S q-S (rootDate k))*(dP d+3)). clearbody w. set (j:=wideMarker d r (S q)). clearbody j. set (p:=dP d). clearbody p.
   set (a1:=rootDate k/2) in *. set (a2:=S (rootDate k)/2) in *. set (b1:=rootDate k mod 2) in *. set (b2:=S (rootDate k) mod 2) in *. clearbody a1 a2 b1 b2.
   clear - E1 E2 E3 E4. lia. }
 destruct Eg as (Eg & Ew). change (dP d) with (Pnx (PK k)) in Eg.
 assert (Pq:q<=Pnx (PK k)) by (unfold Pnx,PK;clear - Ls;lia).
 change (upperP k) with (Pnx (PK k)) in F. unfold Pnx at 1 in F.
 split;[exact A|].
 revert B B2 G L F L2 Eg Ew Cq Pq. fold k in q.
 generalize (lin3f27_link.rowGrow d r (rootDate k) (S (S q))) (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)) (wideMarker d r (S q))
  (lin3e714_train.limit (upperP k)) (lin3e714_train.limit (Pnx (upperP k))) (Pnx (PK k)) (rootDate k).
 clearbody gr gs T q. clear. intros. lia.
Qed.
Theorem occ_rowsO2 n z X F U2 U3 U4 us qe h :
 let k:=level n in let q:=lastTurn k in let u:=turnsLeft (S n) h in
 7<=k -> k=z+7 -> rootDate k mod 4=3 -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w12_level.cutT k 0 U2 (F+2)%Z X=true ->
 lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 18+4*q<=h<=18+4*q+4 -> PK k+3+u*(PK k+3)<=qe -> qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 let C:=S (rootDate k) in let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S (S q)) in
 Pnx (upperP k)+39<=qe-(2*(3+z)+1)+2*(3+z)+1 /\ qe+gr+3<=lin3e714_train.limit (upperP k) /\
 lin3x05_last.rowsO n z (lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)) qe (qe-(2*(3+z)+1)) qe (qe+gr+lin3f27_fold.rowsGrow (rowsW k z (secondOcc k))) gr (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q u K Kz M3 Band EX EF T T2 Fl Hh Q1 Q2.
 destruct (occ_sizes2 n z qe h Kz Hh Q1 Q2) as (S1 & S2 & S3 & _). fold k in S1,S2,S3. fold q in S1,S2,S3.
 pose proof (lin3w03_size.root_floor k z) as Rf.
 assert (C12:12<=rootDate k).
 { pose proof (lin3x05_shape.root_big n z Kz) as Bg. fold k in Bg. clear - Bg;lia. }
 assert (Fr:lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S (rootDate k)))=(lin3f27_link.FE,3)).
 { destruct (lin3x05_guard.occ_slots k K C12 ltac:(clear - M3;pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia) Band) as (_ & [(M1 & _)|(_ & A)]);[|exact A].
   exfalso. clear - M1 M3. lia. }
 destruct (lin3ex7_c_w12_level.parts k z X F U2 U3 U4 us K Kz T) as (_ & B2 & _).
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (V2 & _).
 pose proof (lin3ex7_c_w16_occrow.row_twoG k X (S (lin3e668_law.finalCall (S (rootDate k)))) (F+2)%Z U2 K EX V2
   ltac:(rewrite (lin3x05_slot.final_next _ C12 M3);clear - EF;lia) (lin3v18_second.horizon_final k K) T2 B2) as R2.
 cbv zeta. fold k. fold q.
 split;[|split;[exact S3|]].
 { revert S1 Rf. clear. generalize (dP (profile k (S z))) (Pnx (upperP k)). intros. lia. }
 rewrite Fr. unfold lin3x05_last.rowsO. cbv zeta. fold k.
 split;[|split;[apply le_n|split;[clear - S1;lia|]]].
 - apply (lin3w03_size.all_okL2 (rowsW k z (secondOcc k)) (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z) 10%Z (Pnx (upperP k)) (lin3f27_link.FE,3)).
   + pose proof (lin3ex7_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T lin3f27_link.FE) as Rows.
     unfold lin3i48_shape.rowsOf,lin3i48_shape.secondRow in Rows. cbv zeta in Rows. cbn [lin3w03_size.rowsAll2] in Rows. destruct Rows as (_ & _ & _ & Rest).
     destruct (R2 lin3f27_link.FE) as (G2 & E2).
     unfold lin3v18_facew.rowsW,secondOcc,lin3ex7_c_w13_fold.rowFs. cbv zeta. cbn [lin3w03_size.rowsAll2].
     split;[reflexivity|]. split;[exact G2|]. split;[exact E2|exact Rest].
   + rewrite lin3v18_facew.rowsW_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
   + clear - S2. lia.
 - exact (lin3ex7_c_w13_fold.last_front U2 U3 U4 us z _ Fl).
Qed.
Theorem occ_wide_level n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 wideFour k q -> rootDate k mod 4=3 -> lin3x05_case.lowBand k \/ lin3e774_residue.middle (dP (lowD k 3)) (lin3x05_guard.contact k) ->
 (64<=pK k)%Z -> pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w12_level.cutT k 0 U2 (F+2)%Z X=true ->
 lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q Kz K4 Z1 Zb W M3 Band X64 EX EF T T2 Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3w13_rootg.zero_wide k K X64 W) as Pos.
 pose proof (lin3w23_marker.last_marker k K X64) as Lq.
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 assert (Rt:lin3x05_cross.occRoot k).
 { destruct Band as [L|M];[exact (lin3x05_shape.occ_root_low n z Kz M3 L Tl Lq)|exact (lin3x05_shape.occ_root_middle n z Kz M3 M Tl Lq)]. }
 pose proof (lin3ex7_c_w16_fold.occ_entry n z X F U2 U3 U4 us K Kz EX EF T Rt) as Ew.
 destruct Rt as (Case & X4 & Big & _ & _).
 destruct (lin3x01_last.wide_turns n z Kz) as [_ _].
 assert (Eu:uWide n=turnsLeft (S n) (18+4*q+4)).
 { unfold uWide,lin3v16_mfour.uWide,lin3e705_gate.tailPairs. fold k q. f_equal. clear. lia. }
 assert (Eq:lin3i48_level.qeOf n=lin3e456_mar.sweep_size (S n)+PK k+3+turnsLeft (S n) (18+4*q+4)*(PK k+3)+tailWait q).
 { rewrite <-Eu. reflexivity. }
 assert (Hh:18+4*q<=18+4*q+4<=18+4*q+4) by (clear;lia).
 assert (Q1:PK k+3+turnsLeft (S n) (18+4*q+4)*(PK k+3)<=lin3i48_level.qeOf n) by (rewrite Eq;clear;lia).
 assert (Q2:lin3i48_level.qeOf n<=lin3e456_mar.sweep_size (S n)+4*PK k+11+turnsLeft (S n) (18+4*q+4)*(PK k+3)+2*q+20).
 { rewrite Eq. unfold lin3e705_gate.tailWait. generalize (turnsLeft (S n) (18+4*q+4)*(PK k+3)). clear. intros. lia. }
 destruct (occ_rowsO2 n z X F U2 U3 U4 us _ _ K Kz M3 X4 EX EF T T2 Fl Hh Q1 Q2) as (Lo & Hi & (Ok & Sum & Win & Fs)). fold k q in Lo,Hi,Ok,Sum,Win,Fs.
 assert (Nf:lin3i48_level.frOf n<>lin3f27_link.FV).
 { unfold lin3i48_level.frOf,lin3i39_rows.entryFront. cbv zeta. destruct (negb _);discriminate. }
 destruct (occ_guard2 k (lin3i48_level.frOf n) _ _ K Case X4 Big Pos Nf Lo Hi) as (Cq & Hm & G).
 assert (Gd:guardsFW n z (lin3i48_level.frOf n) (lin3i48_level.qeOf n) (S (rootDate k)) (slots k (S (rootDate k))) (S (S q)) (mk2 (S (rootDate k))) (secondOcc k)
   (lin3i48_level.qeOf n-(2*(3+z)+1)) (lin3i48_level.qeOf n)
   (lin3i48_level.qeOf n+lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) (S (rootDate k)) (S (S q))+lin3f27_fold.rowsGrow (rowsW k z (secondOcc k))) (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z)).
 { unfold guardsFW,lin3v18_facew.guardsFW. cbv zeta. fold k q.
   split;[clear - Cq;lia|]. split;[exact Hm|]. split;[exact Nf|]. split;[exact G|]. split;[exact Ok|]. split;[exact Sum|]. split;[exact Win|exact Fs]. }
 assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 assert (O:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 pose proof (lin3v16_mfour.turns_wide n) as (T1 & T1').
 assert (QW:uWide n*(PK k+3)+2*q+7<=lin3i48_level.qeOf n /\ lin3i48_level.qeOf n<=uWide n*(PK k+3)+2*q+16*(PK k+3)+40).
 { rewrite Eq,<-Eu. pose proof (lin3i18_cap.scale_rel (S n) ltac:(clear - N4;lia)) as S1.
   replace (S n+4) with (S (level n)) in S1 by (unfold level;clear;lia).
   rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;clear;lia)) in S1.
   assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
   unfold lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC,lin3e705_gate.tailWait. fold k in S1,EP.
   revert S1 EP. generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))) (uWide n*(PK k+3)). clear. intros. lia. }
 pose proof (front_bandO2 n z _ _ _ _ _ _ _ _ _ (uWide n) Kz (conj (le_S _ _ (le_n _)) (le_n _)) Gd T1 T1' (proj1 QW) (proj2 QW)) as Fr.
 exact (lin3x05_face.face_stepO n0 z _ _ _ _ _ _ _ _ src _ _ _ _ Kz N4 Z1 Zb Ew
   (lin3ex7_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (occ_wide_stop n z Kz K4 W Case Pos Tl) Gd Fr
   (lin3v05_end.cap_step n (S z) ltac:(clear - N4;lia) O) Start Nx).
Qed.
End WidthS.
