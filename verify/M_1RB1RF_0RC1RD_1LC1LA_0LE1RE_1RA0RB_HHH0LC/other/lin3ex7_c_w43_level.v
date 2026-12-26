From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e41_tow lin3e456_mar lin3e504_hist lin3e584_row lin3e668_law lin3e669_origin lin3e671_law lin3e699_guard lin3e705_end lin3e720_land lin3e772_index lin3e773_lower lin3e787_stop lin3e83_law lin3e9_unit lin3ex7_c_w12_level lin3ex7_c_w13_fold lin3ex7_c_w16_fold lin3ex7_c_w16_merge lin3ex7_pow lin3f27_fold lin3f27_link lin3i22_rear lin3i42_link lin3i48_shape lin3r_rules lin3v05_end lin3v08_exit lin3v08_fold lin3v18_facew lin3w03_size lin3w22_mid lin3w43_face lin3w43_root lin3w43_step lin3x05_cross lin3x05_guard lin3x05_last lin3x05_pass lin3x05_shape.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e668_law lin3e669_origin lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e20_zone.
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
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e669_origin.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3ex7_c_w12_level.levelT.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Notation slots := lin3e720_land.slots.
Local Open Scope nat_scope.
Definition highBand k : Prop := let A:=lin3e772_index.chargeAt (dP (lowD k 3)) (lin3x05_guard.contact k) in let P:=dP (lowD k 3) in
 (8*4^Z.of_nat P+3*Z.of_nat P+12<=A /\ A<=16*4^Z.of_nat P)%Z.
Theorem high_facts k : 7<=k -> rootDate k mod 4=1 -> highBand k ->
 lin3w43_root.highPrice k (rootDate k) /\ (lin3x05_guard.contact k<=AP (dP (lowD k 3)))%Z /\ (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z.
Proof.
 intros K M [Lo Hi]. pose proof (proj1 (lin3e669_origin.bottom_ready k K)) as V.
 assert (Odd:rootDate k mod 2=1).
 { clear - M. pose proof (Nat.div_mod_eq (rootDate k) 4). pose proof (Nat.div_mod_eq (rootDate k) 2). pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia)). lia. }
 pose proof (proj1 (proj2 V)) as Reg.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (dP (lowD k 3))) ltac:(lia) ltac:(lia)) as Pw.
 assert (X0:(0<=lin3x05_guard.contact k)%Z).
 { pose proof (lin3w22_mid.upper_big k K) as G. change (upperP k) with (dP (lowD k 3)) in G. change (2^20)%Z with 1048576%Z in G. unfold lin3e772_index.chargeAt in Lo. clear - Lo G. lia. }
 assert (Pr:lin3e773_lower.retryPrice (lowD k 3) (lin3x05_guard.contact k)).
 { split;[exact X0|]. right. cbv zeta. split;[exact Lo|]. clear - Hi Pw. lia. }
 split;[exact (conj Odd Pr)|]. split;[exact (proj1 (lin3e773_lower.retry_limits _ _ Reg Pr))|].
 change (upperP k) with (dP (lowD k 3)). unfold lin3e772_index.chargeAt in Hi. clear - Hi. lia.
Qed.
Theorem rows_one n z X F U2 U3 U4 us qe h :
 let k:=level n in let q:=lastTurn k in let u:=turnsLeft (S n) h in
 7<=k -> k=z+7 -> rootDate k mod 4=1 -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true ->
 lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 18+4*q<=h<=18+4*q+4 -> PK k+3+u*(PK k+3)<=qe -> qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 lin3x05_cross.occRows n z qe (qe-(2*(3+z)+1)) qe
  (qe+lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) (S (rootDate k)) (S q)+lin3f27_fold.rowsGrow (rowsW k z (secondOcc k))) (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q u K Kz M1 Band EX EF T Fl Hh Q1 Q2.
 destruct (lin3ex7_c_w16_fold.occ_sizes n z qe h Kz Hh Q1 Q2) as (S1 & S2 & S3 & _). fold k in S1,S2,S3. fold q in S1,S2,S3.
 pose proof (lin3w03_size.root_floor k z) as Rf.
 assert (C12:12<=rootDate k).
 { pose proof (lin3x05_shape.root_big n z Kz) as Bg. fold k in Bg. clear - Bg;lia. }
 assert (Fr:lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S (rootDate k)))=(lin3f27_link.F1,3)).
 { destruct (lin3x05_guard.occ_slots k K C12 ltac:(clear - M1;pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia) Band) as (_ & [(_ & A)|(M3 & _)]);[exact A|].
   exfalso. clear - M1 M3. lia. }
 assert (So:secondOcc k=lin3i48_shape.secondRow k) by (apply (lin3x05_pass.second_ordinary k C12);clear - M1;lia).
 unfold lin3x05_cross.occRows. cbv zeta. fold k. fold q.
 change (dP (lowD k 3)) with (upperP k).
 split;[|split;[exact S3|]].
 { revert S1 Rf. clear. generalize (dP (profile k (S z))) (Pnx (upperP k)). intros. lia. }
 rewrite Fr. unfold lin3x05_last.rowsO. cbv zeta. fold k.
 split;[|split;[apply le_n|split;[clear - S1;lia|]]].
 - apply (lin3w03_size.all_okL2 (rowsW k z (secondOcc k)) (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z) 10%Z (Pnx (upperP k)) (lin3f27_link.F1,3)).
   + rewrite So,lin3v18_facew.rowsW_old. exact (lin3ex7_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T lin3f27_link.F1).
   + rewrite lin3v18_facew.rowsW_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
   + clear - S2. lia.
 - exact (lin3ex7_c_w13_fold.last_front U2 U3 U4 us z _ Fl).
Qed.
Theorem occ_fold_merge_high n0 z (full:bool) (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3v08_fold.bandT k q full -> rootDate k mod 4=1 -> highBand k ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true ->
 lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q Kz K4 Z1 Zb B M1 Band EX EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3ex7_c_w16_merge.band_marker k q full K eq_refl B) as Lq.
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & Ok & _).
 destruct (high_facts k K M1 Band) as (Pr & XA & X4).
 assert (Rt:lin3w43_step.occRootA k).
 { split;[exact (proj1 Pr)|]. split;[exact XA|]. split;[exact X4|]. split;[exact (lin3x05_shape.root_big n z Kz)|exact (conj Lq Tl)]. }
 assert (Hh:18+4*q<=18+4*q+2<=18+4*q+4) by (clear;lia).
 assert (Q1:PK k+3+lin3v08_fold.uT n*(PK k+3)<=lin3v08_fold.qeT n full).
 { unfold lin3v08_fold.qeT,lin3v08_exit.shortSize. cbv zeta. fold k. generalize (lin3v08_fold.uT n*(PK k+3)). intro x.
   destruct full;destruct (Nat.even (lin3v08_fold.uT n));clear;lia. }
 assert (Q2:lin3v08_fold.qeT n full<=lin3e456_mar.sweep_size (S n)+4*PK k+11+lin3v08_fold.uT n*(PK k+3)+2*q+20).
 { unfold lin3v08_fold.qeT,lin3v08_exit.shortSize. cbv zeta. fold k. fold q. generalize (lin3v08_fold.uT n*(PK k+3)). intro x.
   destruct full;destruct (Nat.even (lin3v08_fold.uT n));clear;lia. }
 destruct (lin3ex7_c_w16_fold.occ_sizes n z _ _ Kz Hh Q1 Q2) as (_ & _ & _ & Lim).
 refine (lin3w43_step.merge_fold_any n0 z full src _ _ _ _ Kz K4 Z1 Zb B _ Rt
   (conj (lin3ex7_c_w12_level.level_entry k z X F U2 U3 U4 us K Kz EX EF T) (conj Ok (lin3w43_face.enter_high n K M1 Pr)))
   (lin3ex7_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (rows_one n z X F U2 U3 U4 us _ _ K Kz M1 X4 EX EF T Fl Hh Q1 Q2) Start Nx).
 revert Lim. fold n k q. clear. intro. lia.
Qed.
End WidthS.
