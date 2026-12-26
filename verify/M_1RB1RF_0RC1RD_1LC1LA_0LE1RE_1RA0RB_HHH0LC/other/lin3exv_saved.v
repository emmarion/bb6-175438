From L3 Require lin3exv_law lin3exv_rows lin3exv_edge lin3exv_dates.
From L3 Require lin3exv_two lin3x05_slot.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e41_tow lin3e456_mar lin3e504_hist lin3e584_row lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e714_train lin3e716_iter lin3e720_land lin3e787_stop lin3e83_law lin3f01_guard lin3f01_site lin3f16_older lin3f27_fold lin3f27_link lin3i09_gate lin3i09_last lin3i22_rear lin3i42_link lin3i48_shape lin3r_rules lin3v05_end lin3v05_front lin3v06_coarse lin3v14_cross lin3v18_facew lin3v18_second lin3w03_size lin3w11_size lin3w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w16_occrow lin3x05_case lin3x05_cross lin3x05_face lin3x05_guard lin3x05_last lin3x05_pass lin3x05_shape lin3x05_slot.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e668_law lin3e671_law.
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
From L3 Require Import lin3e137_cnt lin3e223_cycle lin3e223_place lin3e221_blocks lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e700_space lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3w48_c_w12_level.levelT.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Notation slots := lin3e720_land.slots.
Local Open Scope nat_scope.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation wideMarker := lin3e659_bound.wideMarker.
(* lin3exv_saved (work/lin3exv/gen.py): lin3w48_c_w16_fold.occ_rowsO with cutT at the date F+2 replaced by the fact that marker 0 of row two is saved at F+1. *)
Theorem occ_rowsS n z X F U2 U3 U4 us qe h :
 let k:=level n in let q:=lastTurn k in let u:=turnsLeft (S n) h in
 7<=k -> k=z+7 -> rootDate k mod 4=3 -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> 0<wideMarker (secondD k) (initialUpper k) (S (finalK k)) ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 18+4*q<=h<=18+4*q+4 -> PK k+3+u*(PK k+3)<=qe -> qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 lin3x05_cross.occRows n z qe (qe-(2*(3+z)+1)) qe
  (qe+lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) (S (rootDate k)) (S q)+lin3f27_fold.rowsGrow (rowsW k z (secondOcc k))) (lin3w48_c_w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q u K Kz M3 Band EX EF T T2 Fl Hh Q1 Q2.
 destruct (lin3w48_c_w16_fold.occ_sizes n z qe h Kz Hh Q1 Q2) as (S1 & S2 & S3 & _). fold k in S1,S2,S3. fold q in S1,S2,S3.
 pose proof (lin3w03_size.root_floor k z) as Rf.
 assert (C12:12<=rootDate k).
 { pose proof (lin3x05_shape.root_big n z Kz) as Bg. fold k in Bg. clear - Bg;lia. }
 assert (Fr:lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S (rootDate k)))=(lin3f27_link.FE,3)).
 { destruct (lin3x05_guard.occ_slots k K C12 ltac:(clear - M3;pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia) Band) as (_ & [(M1 & _)|(_ & A)]);[|exact A].
   exfalso. clear - M1 M3. lia. }
 destruct (lin3w48_c_w12_level.parts k z X F U2 U3 U4 us K Kz T) as (_ & B2 & _).
 destruct (lin3w48_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (V2 & _).
 pose proof (lin3exv_two.row_twoS k X F U2 K EX V2 EF (proj1 (lin3w48_c_w12_level.parts k z X F U2 U3 U4 us K Kz T)) B2 T2) as R2.
 rewrite <-(lin3x05_slot.final_next _ C12 M3) in R2.
 unfold lin3x05_cross.occRows. cbv zeta. fold k. fold q.
 change (dP (lowD k 3)) with (upperP k).
 split;[|split;[exact S3|]].
 { revert S1 Rf. clear. generalize (dP (profile k (S z))) (Pnx (upperP k)). intros. lia. }
 rewrite Fr. unfold lin3x05_last.rowsO. cbv zeta. fold k.
 split;[|split;[apply le_n|split;[clear - S1;lia|]]].
 - apply (lin3w03_size.all_okL2 (rowsW k z (secondOcc k)) (lin3w48_c_w13_fold.rowFs U2 U3 U4 us z) 10%Z (Pnx (upperP k)) (lin3f27_link.FE,3)).
   + pose proof (lin3w48_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T lin3f27_link.FE) as Rows.
     unfold lin3i48_shape.rowsOf,lin3i48_shape.secondRow in Rows. cbv zeta in Rows. cbn [lin3w03_size.rowsAll2] in Rows. destruct Rows as (_ & _ & _ & Rest).
     destruct (R2 lin3f27_link.FE) as (G2 & E2).
     unfold lin3v18_facew.rowsW,secondOcc,lin3w48_c_w13_fold.rowFs. cbv zeta. cbn [lin3w03_size.rowsAll2].
     split;[reflexivity|]. split;[exact G2|]. split;[exact E2|exact Rest].
   + rewrite lin3v18_facew.rowsW_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
   + clear - S2. lia.
 - exact (lin3w48_c_w13_fold.last_front U2 U3 U4 us z _ Fl).
Qed.
