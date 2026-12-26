From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3f18_sweep lin3x05_case lin3x05_shape lin3w43_face lin3xf1_pass lin3e437_six lin3e554_source lin3e9_unit lin3xe6_wide lin3x01_empty lin3x05_pass lin3x05_face lin3x05_last lin3x05_guard lin3x05_site lin3x54_wide lin3w48_c_w32_wide lin3w35_second lin3w35_link lin3x47_face lin3x47_link lin3x47_root lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_law lin3e699_guard lin3e714_train lin3e716_iter lin3e720_land lin3e786_test lin3e83_law lin3ex4_pass lin3f27_fold lin3f27_link lin3i08_join lin3i22_rear lin3i42_link lin3i48_level lin3i48_shape lin3i49_form lin3r_rules lin3v05_end lin3v08_fold lin3v10_fold lin3v10_gen lin3v14_cross lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_last lin3v18_facew lin3w03_size lin3w11_size lin3w12_guards lin3w22_mid lin3w23_marker lin3w35_face lin3w43_face lin3w43_step lin3w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w16_fold lin3w48_c_w17_rest lin3w48_c_w18_low lin3w48_c_w18_pinch lin3w48_c_w24_two lin3w48_c_w29_pinch lin3w48_c_w35_fold lin3w48_c_w43_level lin3w54_face lin3w54_wlevel lin3x05_case lin3x05_cross lin3x05_shape lin3x47_root lin3x47_step lin3ex4_root lin3xd7_spent lin3v18_second lin3e786_switch lin3i49_rows lin3f10_guard lin3w12_rowg lin3xd7_root lin3e137_cnt lin3e196_num lin3e196_train lin3e212_short lin3e35_kap lin3e456_mar lin3e56_memo lin3e705_end lin3e705_gate lin3e707_train lin3e716_rear lin3e72_ind lin3e787_visit lin3h97_link lin3i03_meter lin3i08_pass lin3i18_cap lin3i39_rows lin3i42_low lin3i47_metsite lin3i47_put lin3v05_band lin3v05_front lin3v05_step lin3v06_grow lin3v08_fold lin3v10_fold lin3v13_link lin3v13_scan lin3v16_mfour lin3w01_gen lin3w01_seed lin3w13_rootg lin3w48_c_z01_wide lin3x01_last lin3i45_band lin3e221_loop lin3e257_budget.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial lin3e695_law lin3e696_last lin3e696_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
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
From L3 Require Import lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e696_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e83_law.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e716_iter.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation profile := lin3e584_row.profile.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3w48_c_w12_level.levelT.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation restT := lin3w48_c_w17_rest.restT.
Local Notation rowFs := lin3w48_c_w13_fold.rowFs.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation F1 := lin3f27_link.F1.
Local Notation uT := lin3v08_fold.uT.
Local Notation rowsE := lin3w54_face.rowsE.
Local Open Scope nat_scope.
From L3 Require Import lin3b2_rle lin3e91_chain lin3e35_kap lin3e705_end lin3e137_cnt lin3e787_site.
Local Open Scope nat_scope.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Notation secondLow := lin3v18_second.secondLow.
Local Notation stopPassW := lin3v18_facew.stopPassW.
Local Notation guardsFW := lin3v18_facew.guardsFW.
Local Notation frontFW := lin3v18_facew.frontFW.
Local Notation slots := lin3e720_land.slots.
Local Notation uWide := lin3v16_mfour.uWide.
(* lin3xf1_root: THE LEVEL STEPS OVER A STOP THAT LEAVES THE ROOT ROW AT VISIT COUNT S (S q) (lin3xf1_pass.both2: Wide and Lift, pinch and fold), ROW TWO PAID (or Tight), over every root class:
   first (any date), empty, extra, occupied Low / Mid / High.  The twins of lin3ex4_root's steps, one visit later.  Level a variable.  Row two unpaid over a first root is lin3xe6_wide.first_low2. *)
Local Notation both2 := lin3xf1_pass.both2.
Local Notation widePass := lin3xe6_wide.widePass.
Local Notation widePassO := lin3xf1_pass.widePassO.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowsG := lin3v15_last.rowsG.
Local Notation occCase := lin3x05_site.occCase.
Theorem front_band2T n z qe u0 sv h v :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> rootDate k<=u0<=S (rootDate k) -> u0<S (S q) -> h<=u0/2+1 -> lin3v13_scan.guardsV (lowD k 3) (lin3e504_hist.due k 0) u0 h (S (S q)-u0) ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 lin3v15_faceg.frontFG n z qe u0 sv (S (S q)).
Proof.
 intros k q K U0 Cm Hh Gw V1 V2 QL QH. subst k q.
 pose proof (lin3v06_grow.coarse_all n z K) as (R1 & R2 & R3 & Cn & G).
 unfold lin3v15_faceg.frontFG. cbv zeta. intros q' W.
 unfold lin3v15_faceg.winFG in W. cbv zeta in W. destruct W as [Lo Hi].
 cbn [lin3i42_low.rowsLowG lin3f27_fold.rowsGrow] in Lo,Hi.
 cbv zeta in R1,R2,R3,Cn,G.
 unfold lin3i48_shape.rootRow in G. cbn [lin3f27_fold.rowsGrow] in G.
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
 revert Lo Hi G Sv QL QH R1 R2 R3 Cn C1 C2 TL EY EX EP EN HF HT L1 L2 Hz N K FX F5 V1 V2 Cm Hh U0.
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
 clearbody d. revert Lo Hi G QL QH P1 P2 FX. generalize (v*X),(d*Y),(S (S q)-C),(F*X),(1024*X). intros vX dY e FXp X1k. intros.
 pose proof (Nat.div_mod_eq C 2) as H1. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)) as H2.
 pose proof (Nat.div_mod_eq u0 2) as H3. pose proof (Nat.mod_upper_bound u0 2 ltac:(lia)) as H4.
 revert G Hi Sv H1 H2 H3 H4. generalize (e*Y),(C/2),(C mod 2),(u0/2),(u0 mod 2). intros eY ch cm uh um. intros. unfold Pnx in *. lia.
Qed.
Theorem guards_tight2 n z X F U2 U3 U4 us (fr:lin3f27_link.front) qe :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let T:=dP (profile k (S z)) in
 let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S (S q)) in let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (finalK k)=F -> lin3w48_c_w24_two.paidT k X F U2=true -> lin3w48_c_w17_rest.restT k z X U2 U3 U4 us=true ->
 (2*(8*Z.of_nat k+64)<=U2)%Z -> fronts U4 us z=lin3f27_link.F1 ->
 lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q -> 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) (S q) -> fr<>lin3f27_link.FV ->
 T+39+(2*(3+z)+1)<=qe /\ qe+gr+gs+gs+16<=48*T /\ qe+gr+gs<=16*T ->
 lin3w35_face.guardsFT n z fr qe C (lin3e720_land.slots k C) (S (S q)) (lin3e259_index.markerAt 2 C) (lin3i48_shape.secondRow k)
  (qe-(2*(3+z)+1)) qe (qe+gr+gs) (lin3w48_c_w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q C T gr gs K Kz EX EF Tp Tr B2 Fl First Big Lq Pos Nf (S1 & S2 & _).
 destruct (lin3w48_c_w24_two.paid_facts k X F U2 K EX EF Tp) as (V2 & _ & _ & J5 & Ends).
 destruct (lin3w48_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. fold T in Lu.
 pose proof (lin3w03_size.root_floor k z) as Rf. fold T in Rf.
 assert (Ed:dP (lowD k 3)=upperP k) by exact (lin3i08_join.root_scale k).
 destruct (lin3w48_c_z01_wide.first_guard2 k fr (qe-(2*(3+z)+1)+2*(3+z)+1) qe K First Big Lq Pos Nf
   ltac:(rewrite Ed;clear - S1 Rf;lia) ltac:(rewrite Ed;fold C q gr;clear - S2 Lu;lia)) as (Cq & G). fold C q in Cq,G.
 destruct (lin3w48_c_w12_level.slot_at (lin3e653_start.horizonX k) U2 V2 ltac:(clear - B2 V2;lia)) as (S3 & Es).
 destruct (lin3w35_second.second_tight k 10%Z f _ _ K ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia)
   ltac:(clear - B2 V2;lia) ltac:(clear - J5;lia) S3 Es Ends) as (G2 & F2).
 pose proof (lin3w48_c_w35_fold.rows_rest k z X U2 U3 U4 us (lin3w12_rowg.frontOf (slotOf U2)) K Kz EX V2 Tr) as Up.
 pose proof (lin3i49_form.limit_mono (upperP k) (Pnx (upperP k)) ltac:(unfold Pnx;clear;lia)) as LM.
 pose proof (lin3i49_form.limit_mono (Pnx (upperP k)) (Pnx (Pnx (upperP k))) ltac:(unfold Pnx;clear;lia)) as LM2.
 pose proof (lin3v18_facew.rowsW_len k z (lin3i48_shape.secondRow k)) as Len.
 pose proof (lin3i48_shape.scale_top k z) as Top. fold T in Top.
 assert (Eg:gs=lin3f27_link.rowGrow (secondD k) (initialUpper k) (lin3e653_start.horizonX k) (S (finalK k))+lin3f27_fold.rowsGrow (lin3w48_c_w35_fold.rowsUp k z)) by reflexivity.
 assert (Le:length (lin3w48_c_w35_fold.rowsUp k z)=2+z) by (unfold lin3v18_facew.rowsW in Len;cbn [length] in Len;unfold lin3w48_c_w35_fold.rowsUp;cbn [length];clear - Len;lia).
 unfold lin3w35_face.guardsFT. cbv zeta. fold k. fold C q. fold gr.
 change (lin3v18_facew.rowsW k z (lin3i48_shape.secondRow k)) with (lin3i48_shape.rowsOf k z). fold gs. rewrite Fr.
 split;[clear - Cq;lia|]. split;[exact (lin3v10_fold.marker_half C)|]. split;[exact Nf|]. split;[exact G|].
 split.
 - change (lin3i48_shape.rowsOf k z) with (lin3i48_shape.secondRow k::lin3w48_c_w35_fold.rowsUp k z).
   unfold lin3i48_shape.secondRow,lin3w48_c_w13_fold.rowFs. cbv zeta. cbn [lin3w35_link.okT].
   split;[reflexivity|]. split;[clear - J5;lia|]. split;[|split;[exact F2|]].
   + apply G2.
     * change (Pnx (Pnx (upperP k))+39<=qe-(2*(3+z)+1)).
       pose proof (lin3i49_form.lift_le (2+z) (Pnx (Pnx (upperP k)))) as Li. cbn [Nat.add lin3f27_fold.liftP] in Top,Li. clear - Li Top S1. lia.
     * change (dP (secondD k)) with (Pnx (upperP k)). clear - S2 Lu LM Eg. lia.
   + apply (lin3w03_size.all_okL2 _ _ _ _ _ _ _ Up).
     * rewrite Le. cbn [Nat.add lin3f27_fold.liftP] in Top|-*. clear - Top S1. lia.
     * clear - S2 Lu LM LM2 Eg. lia.
 - split;[clear;lia|]. split;[clear - S1;lia|]. apply lin3w48_c_w13_fold.last_front. exact Fl.
Qed.
Local Notation contact := lin3x05_guard.contact.
Theorem occ_plusA k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let q:=lastTurn k in let h:=wideMarker d r q in
 7<=k -> C mod 2=1 -> (contact k<=AP (dP d))%Z -> 0<wideMarker d r (S q) ->
 S C<q /\ 0<h /\ lin3v13_scan.guardsV d r (S C) (mk2 (S C)) (S (S q)-S C) /\
 (lin3e664_solid.intact d r (S q) h /\ lin3e664_prefix.permit d r (S q) /\ h<=S q /\ lin3e675_zero.fitsRow d r (S q) h /\ lin3e663_drift.forced d r (S q) /\ lin3e716_turn.digitOK d r (S q)).
Proof.
 intros C d r q h K Odd XA Pos.
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 pose proof (lin3x05_site.occ_next k C K F Odd) as Ready. cbv zeta in Ready. fold d r in Ready.
 pose proof (lin3x01_empty.empty_before k K) as U. fold C q in U.
 destruct (lin3e669_origin.bottom_ready k K) as [V _]. fold d r in V.
 assert (Lq:0<h).
 { destruct (Ready (q-S C)) as (_ & _ & Fo & _). replace (S C+(q-S C)) with q in Fo by lia.
   pose proof (proj2 (lin3e663_drift.next_bar d r q 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as B. unfold h. lia. }
 destruct (lin3x05_guard.occ_layers k K Lq Odd XA) as (Cq & Sw). fold C d r q in Cq,Sw.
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
   pose proof (proj2 (lin3e663_drift.next_bar d r q 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as B.
   change (lin3e663_rate.retreat 0) with 17 in B. fold h in B. lia.
 - destruct Kp as (M & Fit & Fo & Di & Pe).
   split;[exact (proj1 (proj2 (lin3e664_prefix.usable d r q V)))|]. exact (conj Pe (conj M (conj Fit (conj Fo Di)))).
Qed.
Theorem occ_guard2A k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let q:=lastTurn k in
 7<=k -> C mod 2=1 -> (contact k<=AP (dP d))%Z -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z -> 2*(8*k+64)<=C ->
 0<wideMarker d r (S q) -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S (S q))+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ mk2 (S C)<=S C/2+1 /\
 lin3v13_link.rowGuardV 9 d r (S C) (mk2 (S C)) (S (S q)) (slots k (S C)) (fr,3) lo hi.
Proof.
 intros C d r q K Odd XA X4 Big Lq Nf Lo Hi.
 destruct (lin3x05_guard.occ_slots k K ltac:(fold C;lia) Odd X4) as [Bg _].
 destruct (occ_plusA k K Odd XA Lq) as (Cq & _ & Sw & _). fold C d r q in Cq,Sw.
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
Theorem full_guard2 k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let q:=lastTurn k in
 7<=k -> ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> 0<wideMarker d r (S q) -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S (S q))+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ lin3e259_index.markerAt 2 C<=S C/2+1 /\
 lin3v13_link.rowGuardV 9 d r (S C) (lin3e259_index.markerAt 2 C) (S (S q)) (slots k C) (fr,3) lo hi.
Proof.
 intros C d r q K NF Fu Big Lq Pos Nf Lo Hi.
 destruct (lin3x47_root.full_layers k K Lq NF Fu) as (Cq & Sw0). fold C d r q in Cq,Sw0.
 assert (Case:lin3f18_sweep.seedCase k (S C) (lin3e259_index.markerAt 2 C)) by (right;left;split;[exact NF|split;[exact Fu|split;reflexivity]]).
 destruct (lin3f18_sweep.seed_keep k _ _ K Case) as [_ Ready]. fold C d r in Ready.
 pose proof (Ready (S (q-S C))) as Kp. cbn [lin3e716_iter.savedCount] in Kp.
 replace (S C+S (q-S C)) with (S q) in Kp by lia. replace (S C+(q-S C)) with q in Kp by lia.
 pose proof (lin3x01_empty.layer_plus k (S C) (lin3e259_index.markerAt 2 C) K ltac:(fold q;lia) Sw0 Kp Pos) as Sw. fold d r q in Sw.
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 pose proof (lin3v15_root.root_slots_any k C K F ltac:(lia)) as Bg.
 split;[exact Cq|].
 split;[rewrite lin3x47_root.mk_succ;lia|].
 assert (Et:S (S q)-S C=S (S q-S C)) by lia.
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et in *.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (lin3e259_index.markerAt 2 C) (S (S q-S C))=wideMarker d r (S q)).
 { unfold lin3e716_iter.savedCount. replace (S C+(S q-S C)) with (S q) by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k (S C) K ltac:(lia))|].
 split;[exact (lin3v13_scan.guards_V _ _ _ _ _ Sw)|].
 split;[exact (lin3e725_tag.emitted_tags d r (S q) (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r (S q));[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r (S q))=(fr,3)).
 { destruct (wideMarker d r (S q));[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
Lemma grow_full2 k :
 let C:=rootDate k in let q:=lastTurn k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 S C<q ->
 lin3x47_link.growP d r (S C) (mk2 C) (S (S q))<=lin3f27_link.rowGrow d r C (S (S q)) /\
 lin3f27_link.rowGrow d r (S C) (S (S q))+dP d+3=lin3x47_link.growP d r (S C) (mk2 C) (S (S q))+1.
Proof.
 intros C q d r Cq. unfold lin3x47_link.growP,lin3f27_link.rowGrow.
 rewrite lin3x47_root.mk_succ.
 replace (S (S q)-S C) with (S (S (q-S C))) by lia. replace (S (S q)-C) with (S (S (S (q-S C)))) by lia.
 unfold lin3e716_iter.savedCount. replace (S C+S (q-S C)) with (S q) by lia. replace (C+S (S (q-S C))) with (S q) by lia.
 pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
 pose proof (Nat.div_mod_eq (S C) 2). pose proof (Nat.mod_upper_bound (S C) 2 ltac:(lia)).
 split;lia.
Qed.
Theorem front_band2P n z fr qe u0 sv g h lo hi HI fs v :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> rootDate k<=u0<=S (rootDate k) -> lin3x47_face.guardsFP n z fr qe u0 sv g (S (S q)) h lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 lin3x47_face.frontFP n z qe u0 sv (S (S q)) h.
Proof.
 intros k q K U0 (Cm & Hh & _ & G1 & _) V1 V2 QL QH. subst k q.
 pose proof (lin3v06_grow.coarse_all n z K) as (R1 & R2 & R3 & Cn & G).
 unfold lin3x47_face.frontFP. cbv zeta. intros q' W.
 unfold lin3x47_face.winFP in W. cbv zeta in W. destruct W as [Lo Hi].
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
 unfold lin3f27_link.rowGrow in G. unfold lin3x47_link.growP in Hi.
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
 revert Lo Hi G Sv QL QH R1 R2 R3 Cn C1 C2 TL EY EX EP EN HF HT L1 L2 Hz N K FX F5 V1 V2 Cm Hh U0.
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
 clearbody d. revert Lo Hi G QL QH P1 P2 FX. generalize (v*X),(d*Y),(S (S q)-C),(F*X),(1024*X). intros vX dY e FXp X1k. intros.
 pose proof (Nat.div_mod_eq C 2) as H1. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)) as H2.
 pose proof (Nat.div_mod_eq u0 2) as H3. pose proof (Nat.mod_upper_bound u0 2 ltac:(lia)) as H4.
 revert G Hi Sv H1 H2 H3 H4 Hh. generalize (e*Y),(C/2),(C mod 2),(u0/2),(u0 mod 2). intros eY ch cm uh um. intros. unfold Pnx in *. lia.
Qed.
Theorem pass2_empty n z M fr qe : let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 7<=k -> lin3v15_faceg.rootE n -> widePass n M fr qe ->
 lin3v15_faceg.stopPassG n z M fr qe (S C) (lin3v15_empty.emptySlot k) (S (S q)) (S (mk2 C)).
Proof.
 intros k q C K (Em & Cq & Toll & Hx) LP. subst k q C.
 unfold lin3v15_faceg.stopPassG. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v15_empty.empty_rear (level n) U _ _ K Em Toll Hx EU) as Rear. cbv zeta in Rear.
 destruct (LP U c Site) as (mid & Run & At). exists mid. split;[exact Run|]. unfold lin3v15_faceg.passedG. cbv zeta.
 match type of Rear with _=lin3e716_iter.rearAfter ?d ?r ?u0 ?m0 _ ?B => destruct (lin3i47_put.put_rear d r u0 m0 (lastTurn (level n)) B Cq) as (Ew & Es) end.
 unfold lin3i48_shape.rowsOf. rewrite Es,<-Ew,<-Rear. exact At.
Qed.
Theorem pass2_full n z M fr qe : let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 lin3x47_step.rootX n -> widePass n M fr qe ->
 lin3x47_face.stopPassP n z M fr qe (S C) (slots k C) (lin3x47_root.fullPay k) (S (S q)) (mk2 C).
Proof.
 intros k q C (NF & Fu & Cq & Toll & Hx) LP. subst k q C.
 unfold lin3x47_face.stopPassP. cbv zeta. intros U w R c Site EU.
 pose proof (lin3x47_root.full_rear (level n) U _ _ NF Fu Toll Hx EU) as Rear. cbv zeta in Rear.
 destruct (LP U c Site) as (mid & Run & At). exists mid. split;[exact Run|]. unfold lin3x47_face.passedP. cbv zeta.
 match type of Rear with _=lin3e716_iter.rearAfter ?d ?r ?u0 ?m0 _ ?B => destruct (lin3i47_put.put_rear d r u0 m0 (lastTurn (level n)) B Cq) as (Ew & Es) end.
 unfold lin3i48_shape.rowsOf. rewrite Es,<-Ew,<-Rear. exact At.
Qed.
Theorem pass2_occ n z M fr qe : let k:=level n in let q:=lastTurn k in let C:=S (rootDate k) in
 7<=k -> C<=q -> lin3e786_switch.secondToll k=true -> widePassO n M fr qe ->
 lin3x05_face.stopPassO n z M fr qe C (slots k C) (S (S q)) (mk2 C) (secondOcc k).
Proof.
 intros k q C K Cq Toll LP. subst k q C.
 unfold lin3x05_face.stopPassO. cbv zeta. intros U w R c Site EU.
 pose proof (lin3x05_pass.occ_rear (level n) U _ _ K Toll EU) as Rear. cbv zeta in Rear.
 destruct (LP U c Site) as (mid & Run & At). exists mid. split;[exact Run|]. unfold lin3v15_faceg.passedG. cbv zeta.
 match type of Rear with _=lin3e716_iter.rearAfter ?d ?r ?u0 ?m0 _ ?B => destruct (lin3i47_put.put_rear d r u0 m0 (lastTurn (level n)) B Cq) as (Ew & Es) end.
 unfold lin3v18_facew.rowsW. rewrite Es,<-Ew,<-Rear. exact At.
Qed.
Section Root.
Variables (n0 z:nat) (src:Q*tape) (X F U2 U3 U4:Z) (us:list Z) (M:Z) (fr:lin3f27_link.front) (qe h:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=1073741824)%Z.
Hypothesis P64 : (64<=pK k)%Z.
Hypothesis Big : 2*(8*k+64)<=C.
Hypothesis EX : pK k=X.
Hypothesis EF : Z.of_nat (finalK k)=F.
Hypothesis Fl : fronts U4 us z=F1.
Hypothesis LP : both2 n M fr qe.
Hypothesis Sz : lin3ex4_pass.sizeP n z M fr qe h.
Hypothesis Pos : 0<wideMarker d r (S q).
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Nx : nextAt n0 z false (Wk n z) src.
Local Notation stepG := (exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst).
Local Notation lo := (qe-(2*(3+z)+1)).
Local Notation K7 := (lin3ex4_root.K7 n0 z Kz).
Local Notation markQ := (lin3ex4_root.markQ n0 z Kz P64).
Lemma n4 : 4<=n. Proof. clear - Kz Z1. unfold level in Kz. lia. Qed.
Lemma sizeG2 : let T:=dP (profile k (S z)) in let gr:=lin3f27_link.rowGrow d r C (S (S q)) in
 let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 T+39+(2*(3+z)+1)<=qe /\ qe+gr+gs+gs+16<=48*T /\ qe+gr+gs<=16*T.
Proof. destruct Sz as (_ & Hh & (W1 & W2) & _). exact (lin3w11_size.stop_sizes n z qe h (S (S q)) Kz Hh (conj (le_S _ _ (le_n _)) (le_n _)) W1 W2). Qed.
Lemma band2 u0 sv m : C<=u0<=S C -> u0<S (S q) -> m<=u0/2+1 -> lin3v13_scan.guardsV d r u0 m (S (S q)-u0) -> lin3v15_faceg.frontFG n z qe u0 sv (S (S q)).
Proof.
 intros U Cm Hm Gw. destruct Sz as (_ & _ & _ & (V1 & V2) & (Q1 & Q2) & _).
 exact (front_band2T n z qe u0 sv m _ Kz U Cm Hm Gw V1 V2 Q1 Q2).
Qed.
Theorem first_paid2 : lin3e695_law.rootFirst k C -> levelT k z X F U2 U3 U4 us=true -> stepG.
Proof.
 intros First T. destruct (lin3ex4_root.frontC n0 z Kz Big) as (f & Fr). destruct Sz as (Nf & _ & _ & _ & _ & Cap).
 destruct (lin3w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Kz EX EF T) as (_ & Tl & _).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf. pose proof (lin3i08_join.root_scale k) as Ed. pose proof (lin3ex4_root.lim_mono n0) as LM.
 destruct sizeG2 as (S1 & S2 & _).
 destruct (lin3w48_c_z01_wide.first_guard2 k fr (lo+2*(3+z)+1) qe K7 First Big markQ Pos Nf ltac:(rewrite Ed;clear - S1 Rf;lia) ltac:(rewrite Ed;clear - S2 Lu;lia)) as (Cq & G).
 assert (Gd:lin3v15_faceg.guardsFG n z fr qe C (slots k C) (S (S q)) (mk2 C) lo qe
   (qe+lin3f27_link.rowGrow d r C (S (S q))+lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)) (rowFs U2 U3 U4 us z)).
 { unfold lin3v15_faceg.guardsFG. cbv zeta. rewrite Fr.
   split;[clear - Cq;lia|]. split;[exact (lin3v10_fold.marker_half C)|]. split;[exact Nf|]. split;[exact G|]. split;[|split;[apply le_n|split;[clear - S1;lia|exact (lin3w48_c_w13_fold.last_front U2 U3 U4 us z _ Fl)]]].
   apply (lin3w03_size.all_okL2 _ _ _ _ _ _ _ (lin3w48_c_w12_level.level_rows k z X F U2 U3 U4 us K7 Kz EX EF T f)).
   - rewrite lin3i48_shape.rows_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
   - clear - S2 Lu LM. lia. }
 pose proof G as (_ & _ & _ & _ & Gw & _).
 exact (lin3v15_faceg.face_stepG n0 z M fr qe C _ _ _ src _ _ _ _ Kz n4 Z1 Zb
  (lin3w48_c_w12_level.entry_of n z X F U2 U3 U4 us K7 Kz EX EF T (or_introl First)) (lin3w48_c_w12_level.shape_of n z X F U2 U3 U4 us K7 Kz EX EF T)
  (lin3xe6_wide.pass2_paid n z M fr qe (conj First (conj (Nat.lt_le_incl _ _ Cq) (conj Tl (lin3v10_gen.horizon_call k K7)))) (proj1 LP)) Gd
  (band2 C _ _ (conj (le_n _) (le_S _ _ (le_n _))) (proj1 Gd) (lin3v10_fold.marker_half C) Gw) Cap Start Nx).
Qed.
Theorem first_tight2 : lin3e695_law.rootFirst k C -> C<=q -> lin3w48_c_w24_two.paidT k X F U2=true -> restT k z X U2 U3 U4 us=true -> (2*(8*Z.of_nat k+64)<=U2)%Z -> stepG.
Proof.
 intros First Cq Tp Tr B2. destruct Sz as (Nf & _ & _ & _ & _ & Cap).
 destruct (lin3w48_c_w24_two.paid_facts k X F U2 K7 EX EF Tp) as (E2 & Tl & S2 & _).
 pose proof (guards_tight2 n z X F U2 U3 U4 us fr qe K7 Kz EX EF Tp Tr B2 Fl First Big markQ Pos Nf sizeG2) as Gd.
 pose proof Gd as (Cm & Hm & _ & (_ & _ & _ & _ & Gw & _) & _).
 exact (lin3w35_face.face_stepT n0 z M fr qe C _ _ _ (lin3i48_shape.secondRow k) src _ _ _ _ Kz n4 Z1 Zb
  (lin3ex4_root.rest_entry n0 z X U2 U3 U4 us Kz EX E2 Tr S2 (or_introl First)) (lin3ex4_root.rest_shape n0 z X U2 U3 U4 us Kz EX E2 Tr)
  (lin3xe6_wide.pass2_paid n z M fr qe (conj First (conj Cq (conj Tl (lin3v10_gen.horizon_call k K7)))) (proj1 LP)) Gd
  (band2 C _ _ (conj (le_n _) (le_S _ _ (le_n _))) Cm Hm Gw) Cap Start Nx).
Qed.
Theorem void_paid2 : lin3e670_initial.rootEmpty k C -> levelT k z X F U2 U3 U4 us=true -> stepG.
Proof.
 intros Em T. destruct (lin3ex4_root.void_front n0 z Kz Big Em) as (f & Fr). destruct Sz as (Nf & _ & _ & _ & _ & Cap).
 destruct (lin3w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Kz EX EF T) as (_ & Tl & _).
 destruct (lin3x01_empty.empty_plus k K7 Em Pos) as (Cq & _).
 pose proof (lin3w48_c_w29_pinch.grow_next d r C (S q) (le_S _ _ Cq)) as Gn.
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf. pose proof (lin3i08_join.root_scale k) as Ed. pose proof (lin3ex4_root.lim_mono n0) as LM.
 destruct sizeG2 as (S1 & S2 & _).
 assert (Gd:lin3v15_faceg.guardsFG n z fr qe (S C) (lin3v15_empty.emptySlot k) (S (S q)) (S (mk2 C)) lo qe
   (qe+lin3f27_link.rowGrow d r (S C) (S (S q))+lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)) (rowFs U2 U3 U4 us z)).
 { apply (lin3x01_last.guards_empty2 n z fr qe _ _ _ _ K7 Em Big Pos Nf).
   - rewrite Ed. clear - S1 Rf. lia.
   - rewrite Ed. clear - S2 Lu Gn. lia.
   - rewrite Fr. unfold rowsG. cbv zeta. split;[|split;[apply le_n|split;[clear - S1;lia|exact (lin3w48_c_w13_fold.last_front U2 U3 U4 us z _ Fl)]]].
     apply (lin3w03_size.all_okL2 _ _ _ _ _ _ _ (lin3w48_c_w12_level.level_rows k z X F U2 U3 U4 us K7 Kz EX EF T f)).
     + rewrite lin3i48_shape.rows_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
     + clear - S2 Lu LM Gn. lia. }
 pose proof Gd as (Cm & Hm & _ & (_ & _ & _ & _ & Gw & _) & _).
 exact (lin3v15_faceg.face_stepG n0 z M fr qe (S C) _ _ _ src _ _ _ _ Kz n4 Z1 Zb
  (lin3w48_c_w12_level.entry_of n z X F U2 U3 U4 us K7 Kz EX EF T (or_intror (or_intror Em))) (lin3w48_c_w12_level.shape_of n z X F U2 U3 U4 us K7 Kz EX EF T)
  (pass2_empty n z M fr qe K7 (conj Em (conj (Nat.lt_le_incl _ _ Cq) (conj Tl (lin3v10_gen.horizon_call k K7)))) (proj1 LP)) Gd
  (band2 (S C) _ _ (conj (le_S _ _ (le_n _)) (le_n _)) Cm Hm Gw) Cap Start Nx).
Qed.
Theorem extra_paid2 : ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> levelT k z X F U2 U3 U4 us=true -> stepG.
Proof.
 intros NF Fu T. destruct (lin3ex4_root.frontC n0 z Kz Big) as (f & Fr). destruct Sz as (Nf & _ & _ & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Kz EX EF T) as (_ & Tl & _).
 destruct (lin3x47_root.full_layers k K7 markQ NF Fu) as (Cq & _).
 destruct (grow_full2 k Cq) as (Ge & Gq).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf. pose proof (lin3i08_join.root_scale k) as Ed. pose proof (lin3ex4_root.lim_mono n0) as LM.
 destruct sizeG2 as (S1 & S2 & _).
 destruct (full_guard2 k fr (lo+2*(3+z)+1) (qe+dP d+3) K7 NF Fu Big markQ Pos Nf ltac:(rewrite Ed;clear - S1 Rf;lia) ltac:(rewrite Ed in Gq|-*;clear - S2 Lu Ge Gq;lia)) as (_ & Hm & G).
 assert (Gd:lin3x47_face.guardsFP n z fr qe (S C) (slots k C) (lin3x47_root.fullPay k) (S (S q)) (mk2 C) lo qe
   (qe+lin3x47_link.growP d r (S C) (mk2 C) (S (S q))+lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)) (rowFs U2 U3 U4 us z)).
 { unfold lin3x47_face.guardsFP. cbv zeta. rewrite Fr.
   split;[clear - Cq;lia|]. split;[exact Hm|]. split;[exact Nf|]. split;[exact G|]. split;[intros y Y;exact (lin3x47_root.full_ends k y K7 NF Fu Y)|].
   split;[|split;[apply le_n|split;[clear - S1;lia|exact (lin3w48_c_w13_fold.last_front U2 U3 U4 us z _ Fl)]]].
   apply (lin3w03_size.all_okL2 _ _ _ _ _ _ _ (lin3w48_c_w12_level.level_rows k z X F U2 U3 U4 us K7 Kz EX EF T f)).
   - rewrite lin3i48_shape.rows_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
   - clear - S2 Lu LM Ge. lia. }
 exact (lin3x47_face.face_stepP n0 z M fr qe (S C) (slots k C) (lin3x47_root.fullPay k) (S (S q)) (mk2 C) src _ _ _ _ Kz n4 Z1 Zb
  (lin3w48_c_w12_level.entry_of n z X F U2 U3 U4 us K7 Kz EX EF T (or_intror (or_introl Fu))) (lin3w48_c_w12_level.shape_of n z X F U2 U3 U4 us K7 Kz EX EF T)
  (pass2_full n z M fr qe (conj NF (conj Fu (conj (Nat.lt_le_incl _ _ Cq) (conj Tl (lin3v10_gen.horizon_call k K7))))) (proj1 LP)) Gd
  (front_band2P n z fr qe (S C) _ _ _ _ _ _ _ _ Kz (conj (le_S _ _ (le_n _)) (le_n _)) Gd V1 V2 Q1 Q2) Cap Start Nx).
Qed.
(* one step for every occupied root, from the rows' facts of lin3x54_wide / lin3w48_c_w32_wide at S (S q) *)
Theorem occ_any2 fs : C mod 2=1 -> (contact k<=AP (dP d))%Z -> (contact k<=4*4^Z.of_nat (upperP k))%Z ->
 lin3w43_face.enterOcc n -> levelT k z X F U2 U3 U4 us=true ->
 (let gr:=lin3f27_link.rowGrow d r (S C) (S (S q)) in
  Pnx (upperP k)+39<=lo+2*(3+z)+1 /\ qe+gr+3<=lin3e714_train.limit (upperP k) /\
  lin3x05_last.rowsO n z (lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))) qe lo qe (qe+gr+lin3f27_fold.rowsGrow (rowsW k z (secondOcc k))) gr fs) -> stepG.
Proof.
 intros Odd XA X4 En T (Lo & Hi & (Ok & Sum & Win & Fs)). destruct Sz as (Nf & _ & _ & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Kz EX EF T) as (_ & Tl & S2 & _). pose proof (lin3i08_join.root_scale k) as Ed.
 destruct (occ_guard2A k fr (lo+2*(3+z)+1) qe K7 Odd XA X4 Big Pos Nf ltac:(rewrite Ed;exact Lo) ltac:(rewrite Ed;exact Hi)) as (Cq & Hm & G).
 assert (Gd:guardsFW n z fr qe (S C) (slots k (S C)) (S (S q)) (mk2 (S C)) (secondOcc k) lo qe
   (qe+lin3f27_link.rowGrow d r (S C) (S (S q))+lin3f27_fold.rowsGrow (rowsW k z (secondOcc k))) fs).
 { unfold lin3v18_facew.guardsFW. cbv zeta.
   split;[clear - Cq;lia|]. split;[exact Hm|]. split;[exact Nf|]. split;[exact G|]. split;[exact Ok|]. split;[exact Sum|]. split;[exact Win|exact Fs]. }
 exact (lin3w43_face.face_step_any n0 z M fr qe (S C) (slots k (S C)) (S (S q)) (mk2 (S C)) (secondOcc k) src _ _ _ _ Kz n4 Z1 Zb
  (conj (lin3w48_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Kz EX EF T) (conj S2 En)) (lin3w48_c_w12_level.shape_of n z X F U2 U3 U4 us K7 Kz EX EF T)
  (pass2_occ n z M fr qe K7 (Nat.lt_le_incl _ _ Cq) Tl (proj2 LP)) Gd
  (lin3w48_c_w32_wide.front_bandO2 n z _ _ _ _ _ _ _ _ _ _ Kz (conj (le_S _ _ (le_n _)) (le_n _)) Gd V1 V2 Q1 Q2) Cap Start Nx).
Qed.
Theorem occ_high2 : C mod 4=1 -> lin3w48_c_w43_level.highBand k -> levelT k z X F U2 U3 U4 us=true -> stepG.
Proof.
 intros M1 Band T. destruct Sz as (_ & Hh & (W1 & W2) & _).
 destruct (lin3w48_c_w43_level.high_facts k K7 M1 Band) as (Pr & XA & X4).
 exact (occ_any2 _ (proj1 Pr) XA X4 (lin3w43_face.enter_high n K7 M1 Pr) T (lin3x54_wide.occ_rowsO1 n z X F U2 U3 U4 us qe h K7 Kz M1 X4 EX EF T Fl Hh W1 W2)).
Qed.
Lemma enter_case : occCase k -> lin3w43_face.enterOcc n.
Proof. intros Cs U c At. exact (lin3x05_site.occ_site n U c K7 Cs At). Qed.
Theorem occ_one2 : C mod 4=1 -> lin3x05_case.lowBand k -> levelT k z X F U2 U3 U4 us=true -> stepG.
Proof.
 intros M1 Band T. destruct Sz as (_ & Hh & (W1 & W2) & _). destruct (lin3x05_case.case_one k K7 M1 Band) as (Cs & X4).
 exact (occ_any2 _ (lin3x05_site.case_odd k Cs) (lin3x05_guard.case_cap k K7 Cs) X4 (enter_case Cs) T (lin3x54_wide.occ_rowsO1 n z X F U2 U3 U4 us qe h K7 Kz M1 X4 EX EF T Fl Hh W1 W2)).
Qed.
Theorem occ_three2 : C mod 4=3 -> lin3x05_case.lowBand k \/ lin3w22_mid.midBand k -> levelT k z X F U2 U3 U4 us=true -> lin3w48_c_w12_level.cutT k 0 U2 (F+2)%Z X=true -> stepG.
Proof.
 intros M3 Band T T2. destruct Sz as (_ & Hh & (W1 & W2) & _).
 destruct (lin3w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Kz EX EF T) as (_ & Tl & _).
 assert (Rt:lin3x05_cross.occRoot k).
 { destruct Band as [L|Mi];[exact (lin3x05_shape.occ_root_low n z Kz M3 L Tl markQ)|exact (lin3x05_shape.occ_root_middle n z Kz M3 Mi Tl markQ)]. }
 destruct Rt as (Cs & X4 & _).
 exact (occ_any2 _ (lin3x05_site.case_odd k Cs) (lin3x05_guard.case_cap k K7 Cs) X4 (enter_case Cs) T (lin3w48_c_w32_wide.occ_rowsO2 n z X F U2 U3 U4 us qe h K7 Kz M3 X4 EX EF T T2 Fl Hh W1 W2)).
Qed.
End Root.
