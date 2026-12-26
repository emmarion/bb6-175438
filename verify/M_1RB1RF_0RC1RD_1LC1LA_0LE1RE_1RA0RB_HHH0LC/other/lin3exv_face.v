From L3 Require lin3exv_law lin3exv_rows lin3exv_edge lin3exv_dates.
From L3 Require lin3exv_two lin3exv_saved lin3xp7_face lin3x05_cross.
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
From L3 Require lin3xp7_gone lin3xo5_root lin3xb7_link lin3xi2_link lin3v18_facew lin3v15_faceg lin3x05_face lin3x05_pass lin3x05_last lin3x05_cross lin3x05_guard lin3x05_site lin3x05_shape lin3x05_slot lin3w48_c_w16_fold lin3w48_c_w12_level lin3w48_c_w43_level lin3w23_marker lin3ex4_pass lin3ex4_root lin3v14_face lin3v11_rear lin3i21_kind lin3i48_level lin3i48_shape lin3e756_wide lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3f49_tail lin3e769_width lin3e785_join lin3e690_price lin3v05_end lin3i44_tape lin3i03_meter lin3h97_link lin3w03_size lin3i08_join.
Local Notation profile := lin3e584_row.profile.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation occSite := lin3x05_site.occSite.
Local Notation occCase := lin3x05_site.occCase.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Notation frontFW := lin3v18_facew.frontFW.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation slots := lin3e720_land.slots.
Local Notation winFW := lin3v18_facew.winFW.
Local Notation entryO := lin3x05_face.entryO.
Local Notation stopPassO := lin3x05_face.stopPassO.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation levelT := lin3w48_c_w12_level.levelT.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation routeOK := lin3xp7_face.routeOK.
Local Notation route_link := lin3xp7_face.route_link.
Local Notation face_stepR := lin3xp7_face.face_stepR.
Local Notation front_bandR := lin3xp7_face.front_bandR.
(* lin3exv_face (work/lin3exv/gen.py): the occupied step of lin3xp7_face with row two gone (occ_stepS), and the two cases together (occ_three_all). *)
Section Root.
Variables (n0 z:nat) (src:Q*tape) (X F U2 U3 U4:Z) (us:list Z) (M:Z) (fr:lin3f27_link.front) (qe h:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=1073741824)%Z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis EX : lin3e83_law.pK k=X.
Hypothesis EF : Z.of_nat (finalK k)=F.
Hypothesis Fl : fronts U4 us z=lin3f27_link.F1.
Hypothesis LP : lin3ex4_pass.both n M fr qe.
Hypothesis Sz : lin3ex4_pass.sizeP n z M fr qe h.
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Nx : nextAt n0 z false (Wk n z) src.
(* marker 0 gone *)
Theorem occ_stepS : C mod 4=3 -> lin3x05_cross.occRoot k -> levelT k z X F U2 U3 U4 us=true -> lin3exv_edge.spentMark (secondD k) (initialUpper k) (S (finalK k)) ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros M3 Rt T G. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold level in Kz;lia).
 destruct Sz as (Nf & Hh & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 pose proof Rt as (Case & X4 & Big & Lq & Toll).
 assert (C12:12<=C) by (clear - Big;lia).
 destruct (lin3w48_c_w16_fold.occ_sizes n z qe h Kz Hh W1 W2) as (S1 & S2 & S3 & _).
 pose proof (lin3w03_size.root_floor k z) as Rf.
 assert (Fr:lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.FE,3)).
 { destruct (lin3x05_guard.occ_slots k K C12 ltac:(clear - M3;pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia) X4) as (_ & [(M1 & _)|(_ & A)]);[|exact A].
   exfalso. clear - M1 M3. lia. }
 set (lo:=qe-(2*(3+z)+1)).
 assert (Win:lo+2*(3+z)+1<=qe<=qe) by (unfold lo;clear - S1;lia).
 destruct (lin3x05_guard.occ_guard k fr (lo+2*(3+z)+1) qe K Case X4 Big Lq Nf
   ltac:(change (dP (lowD k 3)) with (upperP k);unfold lo;revert S1 Rf;clear;generalize (dP (profile k (S z))) (Pnx (upperP k));intros;lia) S3) as (Cq & H2 & Gu & _).
 assert (Lk:lin3xb7_link.linkOK 10%Z (Pnx (upperP k)) (lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))) (lin3f27_link.F1,3) lo
   (qe+lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) (S C) (S q)) (rowsW k z (secondOcc k))).
 { rewrite Fr. apply (lin3exv_two.link_rowsOS k z X F U2 U3 U4 us lin3f27_link.FE lo _ K Kz M3 C12 EX EF T G Fl);[discriminate|unfold lo;clear - S1;lia|].
   clear - S2. lia. }
 pose proof (route_link n z M fr qe (S C) (slots k (S C)) (S q) (mk2 (S C)) (secondOcc k) lo qe ltac:(clear - Cq;lia) H2 Nf Gu Lk Win) as Ro.
 exact (face_stepR n0 z M fr qe (S C) (slots k (S C)) (S q) (mk2 (S C)) (secondOcc k) src Kz N4 Z1 Zb
   (lin3w48_c_w16_fold.occ_entry n z X F U2 U3 U4 us K Kz EX EF T Rt) (lin3w48_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (lin3x05_pass.pass_occ n z M fr qe K ltac:(clear - Cq;lia) Toll (proj2 LP)) Ro
   (front_bandR n z fr qe (S C) (slots k (S C)) (mk2 (S C)) _ _ _ Kz ltac:(clear;lia) ltac:(clear - Cq;lia) H2 Gu V1 V2 Q1 Q2) Cap Start Nx).
Qed.
(* THE OCCUPIED STEP at C = 3 mod 4 for every contact up to 4 X: no test on row two's marker 0 at the added date *)
Theorem occ_three_all : C mod 4=3 -> lin3x05_cross.occRoot k -> levelT k z X F U2 U3 U4 us=true ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros M3 Rt T. assert (K:7<=k) by (clear - Kz;lia).
 assert (C12:20<=C) by (pose proof (proj1 (proj2 (proj2 Rt))) as Bg;clear - Bg K;lia).
 destruct (lin3exv_dates.two_total k K M3 C12 (proj1 (proj2 Rt))) as [Sv|G];[|exact (occ_stepS M3 Rt T G)].
 destruct Sz as (Nf & Hh & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 exact (lin3x05_cross.occ_any_step n0 z M fr qe _ src _ _ _ _ Kz Z1 Zb (proj2 LP) Nf Rt (lin3w48_c_w16_fold.occ_entry n z X F U2 U3 U4 us K Kz EX EF T Rt)
  (lin3w48_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T) (lin3exv_saved.occ_rowsS n z X F U2 U3 U4 us qe h K Kz M3 (proj1 (proj2 Rt)) EX EF T Sv Fl Hh W1 W2) V1 V2 Q1 Q2 Cap Start Nx).
Qed.
End Root.
