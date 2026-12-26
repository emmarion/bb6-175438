From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e259_index lin3e456_mar lin3e504_hist lin3e573_order lin3e584_row lin3e594_prefix lin3e659_bound lin3e668_law lin3e669_align lin3e669_origin lin3e671_law lin3e675_zero lin3e678_scale lin3e696_law lin3e696_room lin3e699_guard lin3e705_end lin3e712_rest lin3e714_train lin3e716_iter lin3e716_seed lin3e720_land lin3e725_tag lin3e772_index lin3e773_lower lin3e786_switch lin3e787_pair lin3e787_shift lin3e787_visit lin3e83_law lin3e9_unit lin3ex4_pass lin3f01_enter lin3f01_trail lin3f10_guard lin3f27_fold lin3f27_link lin3i09_trail lin3i22_rear lin3i42_link lin3i48_shape lin3i49_form lin3v05_end lin3v08_fold lin3v10_fold lin3v13_link lin3v14_face lin3v18_facew lin3w03_size lin3w22_mid lin3w23_marker lin3w43_face lin3w43_root lin3w43_step lin3w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w16_fold lin3w48_c_w17_rest lin3w54_face lin3x05_cross lin3x05_guard lin3x05_last lin3x05_pass lin3x05_shape lin3x47_step lin3xh1_contact lin3xh1_guard lin3xv5_slot.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_law lin3e699_guard lin3e714_train lin3e716_iter lin3e720_land lin3e786_test lin3e83_law lin3ex4_pass lin3f27_fold lin3f27_link lin3i08_join lin3i22_rear lin3i42_link lin3i48_level lin3i48_shape lin3i49_form lin3r_rules lin3v05_end lin3v08_fold lin3v10_fold lin3v10_gen lin3v14_cross lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_last lin3v18_facew lin3w03_size lin3w11_size lin3w12_guards lin3w22_mid lin3w23_marker lin3w35_face lin3w43_face lin3w43_step lin3w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w16_fold lin3w48_c_w17_rest lin3w48_c_w18_low lin3w48_c_w18_pinch lin3w48_c_w24_two lin3w48_c_w29_pinch lin3w48_c_w35_fold lin3w48_c_w43_level lin3w54_face lin3w54_wlevel lin3x05_case lin3x05_cross lin3x05_shape lin3x47_root lin3x47_step.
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
From L3 Require Import lin3e35_kap lin3e705_end.
Local Open Scope nat_scope.
Local Notation slots := lin3e720_land.slots.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation capF := lin3v14_face.capF.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Transparent lin3e675_zero.fitsRow.
(* lin3xv5_root (lin3xv5): lin3xh1_guard.slots_w and lin3xh1_root.guard_w at C = 1 mod 4 for a contact up to 6 * 4^P (lin3xv5_slot.slot_oneV), in the place of 11/2 * 4^P. *)
Theorem slots_v k :
 let C:=rootDate k in 7<=k -> 12<=C -> C mod 4=1 -> (lin3x05_guard.contact k<=6*4^Z.of_nat (upperP k))%Z ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k (S C)) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.F1,3).
Proof.
 intros C K L M X. pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 assert (XE:(lin3e505_pay.exitPay k C (markerAt 2 C)<=6*4^Z.of_nat (upperP k))%Z).
 { unfold lin3e505_pay.exitPay. rewrite <-(lin3e669_origin.bottom_cash k C ltac:(lia)). exact X. }
 exact (lin3xv5_slot.slot_oneV k C K F L M XE).
Qed.
Theorem guard_v k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> C mod 4=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (dP d))%Z -> (lin3x05_guard.contact k<=6*4^Z.of_nat (upperP k))%Z -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r (S C) (S q)+3<=lin3e714_train.limit (dP d) ->
 S C<q /\ markerAt 2 (S C)<=S C/2+1 /\
 lin3v13_link.rowGuardV 9 d r (S C) (markerAt 2 (S C)) (S q) (slots k (S C)) (fr,3) lo hi /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.F1,3).
Proof.
 intros C d r q K M XA X6 Big Lq Nf Lo Hi.
 assert (Odd:C mod 2=1).
 { clear - M. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). lia. }
 destruct (slots_v k K ltac:(fold C;lia) M X6) as [Bg Fr].
 destruct (lin3x05_guard.occ_layers k K Lq Odd XA) as (Cq & Sw). fold C d r q in Cq,Sw.
 split;[exact Cq|]. split;[exact (lin3v10_fold.marker_half (S C))|]. split;[|exact Fr].
 assert (Et:S q-S C=S (q-S C)) by lia.
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et.
 assert (Sv:lin3e716_iter.savedCount d r (S C) (markerAt 2 (S C)) (S (q-S C))=wideMarker d r q).
 { unfold lin3e716_iter.savedCount. replace (S C+(q-S C)) with q by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k (S C) K ltac:(lia))|].
 split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r q);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r q)=(fr,3)).
 { destruct (wideMarker d r q);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
