From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e368_origin lin3e41_tow lin3e584_row lin3e83_law lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3h94_tail lin3i22_rear lin3r_rules lin3v05_end lin3v20_mid lin3w09_root lin3w10_size lin3x10_good lin3x11_line lin3x11_root lin3x11_turn lin3x11_twentyone.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e368_origin lin3e83_law lin3e35_kap.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation m21 := lin3x11_root.m21.
Local Notation QL := (lin3h92_meter.lastTurnL (level 17)).
Local Notation up := (upperP (level 17)).
Local Notation T21 := (dP (lin3e584_row.profile (level 17) 15)).
Local Notation u21 := (lin3h94_tail.turnsLeftO true (S 17) (S (S (lin3h05_origin.pairsO true QL)))).
Local Notation root21 := (lin3f27_link.rowGrow (lin3e257_measured.lowD (level 17) 3) (@lin3h15_e504_hist.due true (level 17) 0) (4*m21+14) (S QL)).
Lemma date21 : Z.of_nat QL=936841322246%Z.
Proof. change (level 17) with 21. rewrite lin3x11_turn.last21. exact lin3x11_turn.q21_val. Qed.
Lemma pow_z a : Z.of_nat (4^a)=(4^Z.of_nat a)%Z. Proof. rewrite Nat2Z.inj_pow. reflexivity. Qed.
Lemma short_turns n : let q:=lin3h92_meter.lastTurnL (level n) in let u:=lin3h94_tail.turnsLeftO true (S n) (S (S (lin3h05_origin.pairsO true q))) in
 8*q+40<=lin3e137_cnt.cntA (S n) true -> lin3e137_cnt.cntA (S n) true<=2*u+8*q+39 /\ 2*u+8*q+37<=lin3e137_cnt.cntA (S n) true.
Proof.
 intros q u H. unfold u,lin3h94_tail.turnsLeftO,lin3h94_tail.leftCountO,lin3h05_origin.pairsO. change (lin3e368_origin.origin true) with 1.
 revert H. generalize (lin3e137_cnt.cntA (S n) true) q. clear. intros c q H.
 destruct (Nat.even c);
  (match goal with |- context [?w/2] => pose proof (Nat.div_mod_eq w 2) as E1;
     pose proof (Nat.mod_upper_bound w 2 ltac:(lia)) as E2;revert E1 E2;generalize (w/2) (w mod 2) end);
  intros a b E1 E2;split;lia.
Qed.
Lemma turns21 : (467429284120<=Z.of_nat u21<=467429284140)%Z.
Proof.
 pose proof (lin3w10_size.cntO_bounds (S 17)) as C. pose proof (pow_z (S 17+2)) as E.
 change (4^Z.of_nat (S 17+2))%Z with 1099511627776%Z in E. pose proof date21 as Q.
 assert (Cn:(8429589146260<=Z.of_nat (lin3e137_cnt.cntA (S 17) true)<=8429589146276)%Z).
 { revert C E. generalize (4^(S 17+2)) (lin3e137_cnt.cntA (S 17) true). clear. intros. lia. }
 pose proof (short_turns 17) as Tb. cbv zeta in Tb.
 assert (Le:8*QL+40<=lin3e137_cnt.cntA (S 17) true) by (revert Q Cn;generalize QL (lin3e137_cnt.cntA (S 17) true);clear;intros;lia).
 specialize (Tb Le).
 revert Tb Q Cn. generalize QL (lin3e137_cnt.cntA (S 17) true) u21. clear. intros. lia.
Qed.
Theorem sizes21 : lin3x11_line.sizesShort 17 m21 14.
Proof.
 unfold lin3x11_line.sizesShort. pose proof turns21 as U. pose proof date21 as Q. pose proof lin3x11_root.m21_val as M.
 pose proof lin3x11_turn.scale21 as P. change (lin3e83_law.pK 21) with (Z.of_nat (P0K (level 17))) in P.
 pose proof (pow_z (5+14)) as F. change (4^Z.of_nat (5+14))%Z with 274877906944%Z in F.
 revert U Q M P F. generalize u21 QL m21 (P0K (level 17)) (4^(5+14)). clear. intros. lia.
Qed.
Theorem merge_root21 : lin3x10_good.mergeWin 17 (4*m21+13) -> lin3x10_good.mergeRootW 17 m21.
Proof.
 intro W. split;[|split;[exact lin3x11_root.over21|split;[exact lin3x11_root.late21|split;[exact lin3x11_root.lean21|exact W]]]].
 intros Q H. apply lin3x11_root.limit21. clear - H. lia.
Qed.
Theorem twentyone_rest lc lt qs hc P g ws all fs bb (src dst0:Q*tape) :
 lin3w09_root.midOrbitR 17 m21 29 lc lt qs hc P g ws ->
 lin3x10_good.mergeWin 17 (4*m21+13) ->
 (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+14 ->
 lin3w10_size.rowsFree 10 (Pnx up) (lin3f27_link.F1,3) all fs -> List.last fs (lin3f27_link.F1,3)=(lin3f27_link.F1,bb) ->
 lin3f27_fold.rowsGrow all+root21<=8*T21 ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x11_twentyone.exitTwo 16 13 dst0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 17 15 false (lin3v05_end.Wk 18 15) dst.
Proof.
 intros Orb Wn Sh Len Free Last Gr Start Run Ex.
 refine (lin3x11_twentyone.twentyone_from m21 lc lt qs hc P g ws src dst0 _ Orb (merge_root21 Wn) lin3x11_root.room21 lin3x11_turn.two_short21 _ _ Start Run Ex).
 - pose proof lin3x11_root.m21_val as M. revert M. generalize m21. clear. intros. lia.
 - change (level 17) with 21. exact (lin3x11_root.zero21 (lin3h92_meter.lastTurnL 21) date21).
 - exact (lin3x11_line.miss_rows_short 17 m21 14 all eq_refl sizes21 Gr _ fs bb Sh Len Free Last).
Qed.
