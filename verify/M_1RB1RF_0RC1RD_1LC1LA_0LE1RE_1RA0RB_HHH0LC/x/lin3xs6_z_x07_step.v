(* lin3xs6_z_x07_step: lin3x07_step WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x07_step. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e227_upper lin3e41_tow lin3e51_wakef lin3e525_tick lin3e572_start lin3e584_row lin3e626_kind lin3e739_pay lin3e769_width lin3e93_sweep lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h100_zone lin3xs6_z_h100_zone lin3i22_rear lin3i25_sizes lin3i42_end lin3r_rules lin3v05_band lin3v05_end lin3v11_tierows lin3xs6_z_v11_tierows lin3v17_line lin3v17_lsize lin3xs6_z_v17_lsize lin3x03_root lin3x07_lend lin3xs6_z_x07_lend lin3x07_site lin3xs6_z_x07_site.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e525_tick lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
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
From L3 Require Import lin3e223_place lin3e227_upper lin3e525_tick.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e223_place lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3x07_step.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation profile := lin3e584_row.profile.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation farX := lin3i25_sizes.farX.
Local Notation exitSize := lin3e226_space.exitSize.
Theorem line_end_sizedV n CR v0 mm z (M:N->Z) fr qe (FbN:N) ws l P0 zn (R:list run) (c:Q*tape) lo hi gs y g u bb s p v :
 let ka:=level n in let T:=dP (profile ka (S z)) in let Cc:=Pnx T in
 let e:=exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in let f:=farX e C (ka-4) in
 let wz:=ws++lin3i42_end.tieRows l zn in
 ka=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3xs6_z_x07_site.lineStopV n CR v0 M mm fr qe ->
 lin3x03_root.atRefusalV n CR v0 FbN ws (runsZ P0 zn R) c ->
 lin3i42_end.presentAll P0 l zn ->
 lin3xs6_z_x07_lend.guardsLV n CR v0 mm fr qe wz lo hi ->
 length wz=3+z -> lin3f27_fold.liftP (length l) P0=T ->
 lin3v11_tierows.rowsFrontG2 (lin3xs6_z_x07_lend.frontV v0) wz=(lin3f27_link.F1,bb) ->
 skipn (length l) zn=(gs++[lin3e525_tick.sixGap T],Some y,Some g)::lin3e572_start.singleton Cc u -> length gs=5 ->
 Forall (lin3h100_zone.between T T) gs -> lin3h100_zone.between T (2*T+6) y ->
 (lin3e105_skel.rN y=1 \/ lin3e105_skel.rN y=3) ->
 lin3e51_wakef.bchk (2*T+3) g=true -> lin3h100_zone.between T (Pnx T) (g-lin3e51_wakef.bneed (2*T+3)) ->
 lin3e105_skel.rN (g-lin3e51_wakef.bneed (2*T+3))=3 ->
 lin3e739_pay.looseBand Cc (Z.to_N (u-lin3e227_upper.tollL Cc)) ->
 lin3e626_kind.suffix s p=den R 0inf -> (forall one,s<>lin3e626_kind.Swept one) ->
 lin3v17_lsize.handWin n v -> Cc+(2+v+f)<=p<=Cc+(2+v+f)+2 ->
 (forall q',lin3xs6_z_x07_lend.winV n CR v0 mm qe wz q' -> 2*T<=q'<=16*T) ->
 (M FbN<=p4 (lin3e769_width.upperLimit (level (S n)) (S z) false-7))%Z ->
 c0 -[tm]->+ c ->
 exists dst,c -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros ka T Cc e C f wz K Z1 Zc Pass H Pz Gd Len ET2 EF Etop Lg Gs Yb Yr Chk Wb Wr LB Sf NS HW Pw Fr Cap Start.
 assert (N4:4<=n) by (unfold ka,level in K;lia).
 pose proof (lin3v17_line.lift_top ka z (length wz) K Len) as ET. fold T in ET.
 destruct (lin3v05_band.top_facts ka z K) as (_ & HT & _). cbv zeta in HT. fold T in HT.
 refine (lin3xs6_z_x07_lend.line_endV n CR v0 mm M fr qe FbN ws l P0 zn R c lo hi T gs y g u bb s p (jxOf n) (S z) (Wk (S n) (S z))
   N4 _ Pass H Pz Gd ET ET2 EF Etop ltac:(clear - HT;lia) Gs Yb Yr Chk Wb Wr LB Sf (lin3v05_end.ice_exp n ltac:(lia)) _ Cap Start).
 - fold wz. rewrite Len. clear - Zc. lia.
 - intros q' Wn. fold wz in Wn. fold wz. rewrite Len,Lg.
   destruct (lin3xs6_z_v17_lsize.line_sizes n z v s p R q' K Z1 Zc HW (Fr q' Wn) Pw Sf NS) as (A1 & A2 & A3 & A4 & A5).
   fold ka T Cc in A1,A2,A3,A4,A5.
   split;[exact A1|]. split;[clear -A2;lia|]. split;[exact A3|].
   split;[replace (10+Z.of_nat (3+z)+2)%Z with (13+Z.of_nat z+2)%Z by lia;exact A4|exact A5].
Qed.
Definition lineRowsV n CR v0 mm z fr qe (RowsP:list lin3f27_fold.rowD->Prop) : Prop :=
 let T:=dP (profile (level n) (S z)) in
 forall wz,RowsP wz -> exists lo hi bb,
  lin3xs6_z_x07_lend.guardsLV n CR v0 mm fr qe wz lo hi /\ length wz=3+z /\ lin3v11_tierows.rowsFrontG2 (lin3xs6_z_x07_lend.frontV v0) wz=(lin3f27_link.F1,bb) /\
  (forall q',lin3xs6_z_x07_lend.winV n CR v0 mm qe wz q' -> 2*T<=q'<=16*T).
