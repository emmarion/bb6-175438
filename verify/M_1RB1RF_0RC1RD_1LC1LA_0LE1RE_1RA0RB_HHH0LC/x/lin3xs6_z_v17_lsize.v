(* lin3xs6_z_v17_lsize: lin3v17_lsize WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v17_lsize. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e35_kap lin3e38_lvl lin3e395_band lin3e41_tow lin3e56_memo lin3e584_plan lin3e584_row lin3e626_kind lin3e681_scale lin3e684_depth lin3e687_row lin3e714_train lin3xs6_z_e714_train lin3e72_ind lin3e761_width lin3e769_width lin3e93_sweep lin3i08_kind lin3i18_cap lin3i22_rear lin3i25_sizes lin3v05_band lin3v05_end lin3v11_loose lin3xs6_z_v11_loose lin3v14_face lin3xs6_z_v14_face.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e223_place lin3e35_kap lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3v17_lsize.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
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
Local Notation altitude := lin3e584_plan.altitude.
Local Notation dbAt := lin3e687_row.dbAt.
Local Transparent lin3e223_place.upperP.
Theorem line_sizes n z v s p (R:list run) q' :
 let ka:=level n in let T:=dP (profile ka (S z)) in let Cc:=Pnx T in
 let e:=lin3e226_space.exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in
 let f:=lin3i25_sizes.farX e C (ka-4) in
 ka=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 handWin n v -> 2*T<=q'<=16*T ->
 Cc+(2+v+f)<=p<=Cc+(2+v+f)+2 -> lin3e626_kind.suffix s p=den R 0inf ->
 (forall one,s<>lin3e626_kind.Swept one) ->
 64<=q' /\ Z.to_nat (13+Z.of_nat z-536870912)+(T+40)<=q'+5 /\ q'+5+3*T+12<=lin3e714_train.limit T /\
 lin3xs6_z_v11_loose.looseRoomG (13+Z.of_nat z+2) Cc (q'+5+3*T+9) /\
 match s with
 | lin3e626_kind.FrozenV => lin3i22_rear.iceArithG (S n) (jxOf n) (S z) false (PEof Cc) (q'+5+3*T+9+Cc+3) p
 | _ => lin3i08_kind.endKind n (S z) false (Wk (S n) (S z)) R (PEof Cc) (q'+5+3*T+9+Cc+3)
 end.
Proof.
 intros ka T Cc e C f K Z1 Zc HW Q Pw Sf NS.
 destruct (lin3xs6_z_v14_face.top_any n z q' K Zc Q) as (A1 & A2 & A3 & A4).
 split;[exact A1|]. split;[exact A2|]. split;[exact A3|]. split;[exact A4|].
 destruct (virtual_index n z v K HW) as (Lo & Hi & Ge). fold ka T e C f in Lo,Hi,Ge.
 set (u:=2+v+f-altitude ka (S z)) in *.
 assert (Pw2:u+altitude ka (S z)+Cc<=p<=u+altitude ka (S z)+Cc+4) by (unfold u;clear - Pw Ge;lia).
 destruct s as [one| | |].
 - exfalso. exact (NS one eq_refl).
 - exact (lin3v05_end.end_train n z R q' u p K Z1 Q Lo Hi Pw2 Sf).
 - exact (lin3v05_end.end_plain n z R q' u p K Z1 Q Lo Hi Pw2 Sf).
 - exact (lin3v05_end.end_ice n z q' u p K Z1 Q Lo Hi Pw2).
Qed.
