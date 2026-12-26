From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e41_tow lin3e573_order lin3e584_row lin3e9_unit lin3ex6_mid lin3ex6_open lin3ex6u_c_w09_stepr lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3h94_tail lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v20_mid lin3v23_chain lin3v23_low lin3w03_size lin3x03_mid lin3x07_four lin3x07_site lin3x08_ready lin3x14_line lin3x14_rest lin3x14_root lin3x14_rootg lin3x14_turn lin3x21_open.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e573_order.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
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
From L3 Require Import lin3r_rules lin3e9_unit lin3e20_zone.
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
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
From L3 Require Import lin3x14_rest.
Theorem line_from_lift lowa lowb n0 z s m j hh rc cb lc lt qs hc P g ws all fs bb (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=1073741824)%Z -> S k=4*s+5 -> Nat.even s=false -> 9<=S k<=S k ->
 lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=4*m+13 ->
 lin3x07_site.rootDatesV (S n) (4*m+14) -> (forall Q,Q<4*m+14 -> lin3h05_origin.roomAtO true (S n) Q) -> lin3x07_four.fourLift (S n) ->
 (lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) (S QL) 0<=lin3e9_unit.AP (upperP (S k)))%Z ->
 lin3x14_line.sizesLift (S n) (S z) (4*m+14) ->
 lin3ex6_mid.midOrbitR (S n) m j lc lt qs hc P g ws ->
 (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+S z ->
 lin3w03_size.rowsAll2 10 (Pnx (upperP (S k))) (F1,3) all fs -> List.last fs (F1,3)=(F1,bb) ->
 rowsGrow all+rowGrow (d0 (S n)) (r0 (S n)) (4*m+14) (S (S QL))<=8*dP (lin3e584_row.profile (S k) (S (S z))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 -> lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k QL Ek Z1 Zc ES Od K17 J Cert Lf HD Big RD Room FL Zero Sz Orb Sh Len Free Last Gr Start Run Out Hand.
 assert (EL:level (S n)=4*s+5) by (rewrite <-ES;reflexivity).
 assert (K1:level (S n)=S z+7) by (change (level (S n)) with (S k);clear - Ek;lia).
 assert (K7:7<=level (S n)) by (clear - K1;lia).
 assert (K4:k mod 4=0).
 { assert (E:k=(s+1)*4) by (clear - ES;lia). rewrite E. apply Nat.Div0.mod_mul. }
 pose proof (lin3x08_ready.ready_ordinary (S n) _ K7 RD) as Rd.
 assert (Rg:lin3x14_line.rootGuardLift (S n) (S z) (4*m+14) (lin3x03_mid.cutRow (S n) m 2)).
 { unfold lin3x14_line.rootGuardLift. destruct (lin3x14_line.root_window (S n) (S z) (4*m+14) all K1 Sz Gr) as (Lo & Hi). fold QL in Hi.
   pose proof RD as (Lim & _ & _ & Late). fold QL in Late.
   assert (E:4*m+14=S (4*m+13)) by (clear;lia). rewrite E in *.
   exact (lin3x14_rootg.root_guard (S n) m (S QL) K7 Rd (fun Q H=>Lim Q (proj2 (Nat.lt_succ_r _ _) H)) (Nat.lt_le_incl _ _ (Nat.lt_lt_succ_r _ _ Late)) Zero Big
     FE _ _ ltac:(discriminate) Lo Hi). }
 refine (lin3ex6u_c_w09_stepr.pair_step_lowRR lowa lowb n0 z hh rc cb m (4*m+14) (lin3x03_mid.cutRow (S n) m 2) j (S (S QL)) FE (lin3x07_four.qeLift (S n))
   lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 J Cert Lf Orb (root_part (S n) m K7 HD RD Room) _ _ Start Run Out).
 - exact (lin3x07_four.line_stop_liftV_FE (S n) (4*m+14) _ s EL Od (proj1 K17) RD FL).
 - exact (lin3x14_line.line_rows_lift (S n) (S z) (4*m+14) _ all K1 Sz Gr _ fs (F1,3) bb Sh Len
     (proj2 (lin3x14_rootg.root_slot (S n) m K7 (fun Q H=>proj1 RD Q (Nat.le_lt_trans _ (4*m+13) (4*m+14) H ltac:(clear;lia))))) Free Last Rg).
Qed.
Local Notation m25 := lin3x14_root.m25.
Local Notation QL := (lastTurnL (level 21)).
Local Notation up := (upperP (level 21)).
Local Notation u25 := (lin3h94_tail.turnsLeftO true (S 21) (S (S (S (S (lin3h05_origin.pairsO true QL)))))).
Local Notation T25 := (dP (lin3e584_row.profile (level 21) 19)).
Local Notation root25 := (rowGrow (d0 21) (r0 21) (4*m25+14) (S (S QL))).
Theorem twentyfive_rest lc lt qs hc P g ws all fs bb (src dst0:Q*tape) :
 lin3ex6_mid.midOrbitR 21 m25 33 lc lt qs hc P g ws ->
 (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+18 ->
 lin3w03_size.rowsAll2 10 (Pnx up) (F1,3) all fs -> List.last fs (F1,3)=(F1,bb) -> rowsGrow all+root25<=8*T25 ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> exit24 dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt 21 19 false (Wk 22 19) dst.
Proof.
 intros Orb Sh Len Free Last Gr Start Run (Out & Hand).
 assert (M:(1000<=m25)%nat) by (pose proof lin3x14_root.m25_val as M;revert M;generalize m25;clear;intros;lia).
 exact (line_from_lift _ _ 19 17 5 m25 33 _ _ _ lc lt qs hc P g ws all fs bb src dst0 eq_refl ltac:(clear;lia) ltac:(clear;lia) eq_refl eq_refl ltac:(clear;unfold level;lia)
   I I ltac:(intro B25;exfalso;revert B25;clear;unfold level;lia) ltac:(clear - M;unfold level;lia) ltac:(clear - M;unfold level;lia)
   lin3x14_root.dates25 lin3x14_root.room25 lin3x14_turn.four_lift25 lin3x14_root.zero25 sizes25 Orb Sh Len Free Last Gr Start Run Out Hand).
Qed.
