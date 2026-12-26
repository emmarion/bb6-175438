From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ex4_root lin3exk_carry lin3w48_c_w43_level lin3x05_site lin3x05_three lin3e548_cut lin3w43_root lin3e773_lower lin3e669_origin lin3x05_cross lin3x05_shape lin3w48_c_w16_fold lin3w22_mid lin3e772_index lin3e786_switch lin3e9_unit lin3x05_guard.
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
(* lin3xo5_root (stage lin3xo5): an OCCUPIED root of kind High (contact charge A with 8X+3P+12 <= A <= 16X, X = 4^P, i.e. 15A/X in 120..240) at a root date 3 mod 4,
   on any regular route whose stop gives `both` and `sizeP`.  Twin of lin3ex4_root.occ_three: only the root's band differs.
   Root step: lin3x05_three.occupied_three (merge at the root and carry into row two; contact <= 4X), whose price premise mergePrice is lin3exk_carry.high_merges
   (lin3e773_retry: below 16X+3P the head first counts down to index LpN (S P), then merges with the same costs).  The level is a variable; no tape law is new here. *)
Theorem high_facts3 k : 7<=k -> rootDate k mod 4=3 -> lin3w48_c_w43_level.highBand k ->
 lin3w43_root.highPrice k (rootDate k) /\ (lin3x05_guard.contact k<=lin3e9_unit.AP (dP (lowD k 3)))%Z /\ (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z.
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
Theorem case_three_high k : 7<=k -> rootDate k mod 4=3 -> lin3w48_c_w43_level.highBand k -> lin3e786_switch.secondToll k=true ->
 lin3x05_site.occCase k /\ (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z.
Proof.
 intros K M B T. destruct (high_facts3 k K M B) as (Pr & _ & F). split;[right|exact F].
 split;[exact M|]. split;[exact (lin3exk_carry.high_merges k _ K (lin3e671_law.root_date k K) Pr)|]. exact (conj F T).
Qed.
Theorem occ_root_high n z : let k:=level n in k=z+7 -> rootDate k mod 4=3 -> lin3w48_c_w43_level.highBand k -> lin3e786_switch.secondToll k=true ->
 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) (lastTurn k) -> lin3x05_cross.occRoot k.
Proof.
 intros k K M B T L. destruct (case_three_high k ltac:(lia) M B T) as [Cs X].
 split;[exact Cs|]. split;[exact X|]. split;[exact (lin3x05_shape.root_big n z K)|exact (conj L T)].
Qed.
Section Root.
Variables (n0 z:nat) (src:Q*tape) (X F U2 U3 U4:Z) (us:list Z) (M:Z) (fr:lin3f27_link.front) (qe h:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=1073741824)%Z.
Hypothesis P64 : (64<=pK k)%Z.
Hypothesis EX : pK k=X.
Hypothesis EF : Z.of_nat (finalK k)=F.
Hypothesis Fl : fronts U4 us z=F1.
Hypothesis LP : lin3ex4_pass.both n M fr qe.
Hypothesis Sz : lin3ex4_pass.sizeP n z M fr qe h.
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Nx : nextAt n0 z false (Wk n z) src.
Theorem occ_three_high : C mod 4=3 -> lin3w48_c_w43_level.highBand k -> levelT k z X F U2 U3 U4 us=true -> lin3w48_c_w12_level.cutT k 0 U2 (F+2)%Z X=true ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros M3 Band T T2. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq.
 destruct Sz as (Nf & Hh & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3w48_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 pose proof (occ_root_high n z Kz M3 Band Tl Lq) as Rt.
 exact (lin3x05_cross.occ_any_step n0 z M fr qe _ src _ _ _ _ Kz Z1 Zb (proj2 LP) Nf Rt (lin3w48_c_w16_fold.occ_entry n z X F U2 U3 U4 us K Kz EX EF T Rt)
  (lin3w48_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T) (lin3w48_c_w16_fold.occ_rowsO n z X F U2 U3 U4 us qe h K Kz M3 (proj1 (proj2 Rt)) EX EF T T2 Fl Hh W1 W2) V1 V2 Q1 Q2 Cap Start Nx).
Qed.
End Root.
