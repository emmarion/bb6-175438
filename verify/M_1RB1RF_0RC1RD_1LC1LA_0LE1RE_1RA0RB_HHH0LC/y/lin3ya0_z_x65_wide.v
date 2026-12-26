(* lin3ya0_z_x65_wide: lin3x65_wide, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e504_hist lin3e584_row lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e705_end lin3e705_gate lin3e720_land lin3e83_law lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3i08_join lin3i22_rear lin3i39_rows lin3i45_band lin3i48_level lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3r_rules lin3v05_end lin3v14_face lin3xs6_z_v14_face lin3v16_mfour lin3xs6_z_v16_mfour lin3w01_gen lin3w03_size lin3xs6_z_w03_size lin3w11_size lin3xs6_z_w11_size lin3w13_rootg lin3w23_marker lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w18_pinch lin3ya0_z_w48_c_w18_pinch lin3w48_c_z01_wide lin3xs6_z_w48_c_z01_wide lin3ya0_z_w48_c_z01_wide lin3x01_last lin3xs6_z_x01_last.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
From L3 Require Import lin3e695_law.
From L3 Require Import lin3e699_guard.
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
From L3 Require Import lin3e699_guard lin3e671_law.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap lin3e705_end.
From L3 Require Import lin3e504_hist lin3e705_gate lin3i45_band.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3x65_wide.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3ya0_z_w48_c_w12_level.levelT.
Local Notation slots := lin3e720_land.slots.
Local Notation uWide := lin3v16_mfour.uWide.
Local Open Scope nat_scope.
Theorem fold_wide_first_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 wideFour k q -> lin3e695_law.rootFirst k C -> C mod 2=0 -> 2*(8*k+64)<=C ->
 (64<=pK k)%Z -> pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb W First M2 Big X64 EX EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3w13_rootg.zero_wide k K X64 W) as Pos.
 pose proof (lin3w23_marker.last_marker k K X64) as Lq.
 destruct (lin3ya0_z_w48_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 assert (Eq:lin3v16_mfour.qeWF n=PK k+4+uWide n*(PK k+3)+(lin3e705_gate.tailWait q)) by reflexivity.
 assert (Eu:uWide n=turnsLeft (S n) (18+4*q+4)).
 { unfold uWide,lin3v16_mfour.uWide,lin3e705_gate.tailPairs. fold k q. f_equal. clear. lia. }
 set (qe:=lin3v16_mfour.qeWF n) in *.
 set (gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S (S q))).
 set (gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)).
 assert (Sz:Z.to_nat (13+Z.of_nat z-536870912)+(dP (profile k (S z))+39+(2*(3+z)+1))<=qe /\ qe+gr+gs+gs+16<=48*dP (profile k (S z)) /\ qe+gr+gs<=16*dP (profile k (S z))).
 { apply (lin3xs6_z_w11_size.stop_sizes n z qe (18+4*q+4) (S (S q)) Kz).
   - fold k q. clear. lia.
   - fold k q. clear. lia.
   - fold k q. rewrite Eq,Eu. clear. lia.
   - fold k q. rewrite Eq,Eu. unfold lin3e705_gate.tailWait. generalize (turnsLeft (S n) (18+4*q+4)*(PK k+3)). clear. intros. lia. }
 destruct Sz as (S1 & S2 & _).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu.
 pose proof (lin3w03_size.root_floor k z) as Rf.
 assert (Ed:dP (lowD k 3)=upperP k) by exact (lin3i08_join.root_scale k).
 assert (Nf:lin3v16_mfour.frWF n<>lin3f27_link.FV).
 { unfold lin3v16_mfour.frWF,lin3i39_rows.entryFront. destruct (Nat.even _);discriminate. }
 destruct (lin3xs6_z_w48_c_z01_wide.first_guard2 k (lin3v16_mfour.frWF n) (qe-(2*(3+z)+1)+2*(3+z)+1) qe K First Big Lq Pos Nf
   ltac:(rewrite Ed;clear - S1 Rf;lia) ltac:(rewrite Ed;fold C q gr;clear - S2 Lu;lia)) as (Cq & G). fold C q in Cq,G.
 destruct (lin3w48_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 assert (Mk:mk2 C=C/2).
 { unfold lin3e259_index.markerAt. pose proof (Nat.div_mod_eq C 2). pose proof (Nat.div_mod_eq (C+1) 2). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(clear;lia)). lia. }
 assert (Gd:lin3xs6_z_v14_face.guardsF n z (lin3v16_mfour.frWF n) qe (S (S q)) (C/2) (qe-(2*(3+z)+1)) qe (qe+gr+gs) (lin3w48_c_w13_fold.rowFs U2 U3 U4 us z)).
 { unfold lin3xs6_z_v14_face.guardsF. cbv zeta. fold k C q. rewrite <-Mk.
   split;[clear - Cq;lia|]. split;[apply Nat.le_add_r|]. split;[exact Nf|]. split;[exact G|]. split;[|split;[apply le_n|split;[clear - S1;lia|]]].
   - rewrite Fr. apply (lin3xs6_z_w03_size.all_okL2 _ _ _ _ _ _ _ (lin3ya0_z_w48_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T f)).
     + rewrite lin3i48_shape.rows_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
     + fold gs. pose proof (lin3i49_form.limit_mono (upperP k) (Pnx (upperP k)) ltac:(unfold Pnx;clear;lia)) as LM. clear - S2 Lu LM. lia.
   - exact (lin3w48_c_w13_fold.last_front U2 U3 U4 us z _ Fl). }
 pose proof (lin3ya0_z_w48_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T) as Sh.
 assert (Cl:lin3i48_level.closedW n z).
 { destruct Sh as (Ex & R3 & R4 & Ra).
   destruct (lin3x01_last.wide_turns n z Kz) as [U _].
   pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(clear;lia) ltac:(clear;lia)) as F5. change (4^5) with 1024 in F5.
   exact (lin3w01_gen.closedW_from n z Kz W ltac:(unfold lin3v16_mfour.uWide in U;clear - U F5;lia) Pos First M2 Tl Ex R3 R4 Ra). }
 exact (lin3xs6_z_v16_mfour.merge_four_fold_all n0 z src _ _ _ _ Kz K4 Z1 Zb
   (lin3ya0_z_w48_c_w12_level.entry_of n z X F U2 U3 U4 us K Kz EX EF T (or_introl First)) Cl Gd Start Nx).
Qed.
End WidthS.
