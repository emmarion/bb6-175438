(* lin3ya0_z_w48_c_w16_merge: lin3w48_c_w16_merge, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e257_measured lin3e35_kap lin3e41_tow lin3e456_mar lin3e504_hist lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e774_residue lin3e83_law lin3f27_link lin3xs6_z_f27_link lin3i09_last lin3i22_rear lin3r_rules lin3v04_band lin3v05_end lin3v08_exit lin3xs6_z_v08_exit lin3v08_fold lin3xs6_z_v08_fold lin3w02_s16gen lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3ya0_z_w48_c_w16_fold lin3x05_case lin3x05_cross lin3xs6_z_x05_cross lin3x05_guard lin3xs6_z_x05_guard lin3x05_merge lin3xs6_z_x05_merge lin3x05_shape.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e257_measured lin3e504_hist lin3e668_law lin3e671_law.
From L3 Require Import lin3e699_guard.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e699_guard lin3e671_law.
From L3 Require Import lin3e83_law lin3e35_kap.
From L3 Require Import lin3e504_hist.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_w16_merge.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3ya0_z_w48_c_w12_level.levelT.
Local Open Scope nat_scope.
Theorem occ_fold_merge_step n0 z (full:bool) (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3v08_fold.bandT k q full -> rootDate k mod 4=3 ->
 lin3x05_case.lowBand k \/ lin3e774_residue.middle (dP (lowD k 3)) (lin3x05_guard.contact k) ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3ya0_z_w48_c_w12_level.cutT k 0 U2 (F+2)%Z X=true ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q Kz K4 Z1 Zb B M3 Band EX EF T T2 Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (band_marker k q full K eq_refl B) as Lq.
 destruct (lin3ya0_z_w48_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 assert (Rt:lin3x05_cross.occRoot k).
 { destruct Band as [L|M];[exact (lin3x05_shape.occ_root_low n z Kz M3 L Tl Lq)|exact (lin3x05_shape.occ_root_middle n z Kz M3 M Tl Lq)]. }
 pose proof (proj1 (proj2 Rt)) as X4.
 assert (Hh:18+4*q<=18+4*q+2<=18+4*q+4) by (clear;lia).
 assert (Q1:PK k+3+lin3v08_fold.uT n*(PK k+3)<=lin3v08_fold.qeT n full).
 { unfold lin3v08_fold.qeT,lin3v08_exit.shortSize. cbv zeta. fold k. generalize (lin3v08_fold.uT n*(PK k+3)). intro x.
   destruct full;destruct (Nat.even (lin3v08_fold.uT n));clear;lia. }
 assert (Q2:lin3v08_fold.qeT n full<=lin3e456_mar.sweep_size (S n)+4*PK k+11+lin3v08_fold.uT n*(PK k+3)+2*q+20).
 { unfold lin3v08_fold.qeT,lin3v08_exit.shortSize. cbv zeta. fold k. fold q. generalize (lin3v08_fold.uT n*(PK k+3)). intro x.
   destruct full;destruct (Nat.even (lin3v08_fold.uT n));clear;lia. }
 destruct (lin3xs6_z_w48_c_w16_fold.occ_sizes n z _ _ Kz Hh Q1 Q2) as (_ & _ & _ & Lim).
 refine (lin3xs6_z_x05_merge.occ_merge_fold n0 z full src _ _ _ _ Kz K4 Z1 Zb B _ Rt
   (lin3ya0_z_w48_c_w16_fold.occ_entry n z X F U2 U3 U4 us K Kz EX EF T Rt)
   (lin3ya0_z_w48_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (lin3ya0_z_w48_c_w16_fold.occ_rowsO n z X F U2 U3 U4 us _ _ K Kz M3 X4 EX EF T T2 Fl Hh Q1 Q2) Start Nx).
 revert Lim. fold n k q. clear. intro. lia.
Qed.
End WidthS.
