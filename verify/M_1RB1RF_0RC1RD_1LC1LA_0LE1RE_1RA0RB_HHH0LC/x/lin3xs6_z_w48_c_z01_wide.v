(* lin3xs6_z_w48_c_z01_wide: lin3w48_c_z01_wide WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w48_c_z01_wide. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e456_mar lin3e504_hist lin3e56_memo lin3e584_row lin3e659_bound lin3e663_drift lin3e663_rate lin3e668_law lin3e669_origin lin3e671_law lin3e695_law lin3e699_guard lin3e705_end lin3e705_gate lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e720_land lin3e725_tag lin3e72_ind lin3e83_law lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3i08_join lin3i09_trail lin3i18_cap lin3i22_rear lin3i39_rows lin3i42_link lin3xs6_z_i42_link lin3i45_band lin3i48_level lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3r_rules lin3v05_end lin3v05_step lin3v13_link lin3xs6_z_v13_link lin3v13_root lin3xs6_z_v13_root lin3v14_face lin3xs6_z_v14_face lin3v14_pass lin3xs6_z_v14_pass lin3v15_root lin3xs6_z_v15_root lin3v16_mfour lin3xs6_z_v16_mfour lin3w01_gen lin3w01_seed lin3w03_size lin3xs6_z_w03_size lin3w11_size lin3xs6_z_w11_size lin3w13_rootg lin3w23_marker lin3w48_c_w12_level lin3xs6_z_w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w18_pinch lin3xs6_z_w48_c_w18_pinch lin3x01_last lin3xs6_z_x01_last.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound lin3e663_drift.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e669_origin lin3e671_law.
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
From L3 Require Import lin3e504_hist lin3e669_origin lin3e705_gate lin3e716_iter lin3i45_band.
From L3 Require Import lin3w48_c_z01_wide.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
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
Local Notation levelT := lin3xs6_z_w48_c_w12_level.levelT.
Local Notation slots := lin3e720_land.slots.
Local Notation uWide := lin3v16_mfour.uWide.
Local Open Scope nat_scope.
Theorem first_guard2 k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let q:=lastTurn k in
 7<=k -> lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker d r q ->
 0<wideMarker d r (S q) -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r C (S (S q))+3<=lin3e714_train.limit (dP d) ->
 C<q /\ lin3xs6_z_v13_link.rowGuardV 9 d r C (mk2 C) (S (S q)) (slots k C) (fr,3) lo hi.
Proof.
 intros C d r q K First Big Lq Pos Nf Lo Hi.
 pose proof (lin3v15_root.root_slots_any k C K (lin3e671_law.root_date k K) ltac:(lia)) as Bg.
 rewrite <-(lin3i08_join.root_scale k) in Bg.
 destruct (lin3v13_root.root_layersV k K Lq First) as (Cq & Sw). fold C d r q in Cq,Sw.
 pose proof (lin3w01_seed.first_keep k K First (S (q-C))) as Kp. cbv zeta in Kp. fold C d r in Kp. cbn [lin3e716_iter.savedCount] in Kp.
 replace (C+S (q-C)) with (S q) in Kp by lia. replace (C+(q-C)) with q in Kp by lia.
 split;[exact Cq|].
 assert (Et:S (S q)-C=S (S q-C)) by lia.
 unfold lin3xs6_z_v13_link.rowGuardV. cbv zeta. rewrite Et.
 assert (Sv:lin3e716_iter.savedCount d r C (mk2 C) (S (S q-C))=wideMarker d r (S q)).
 { cbn [lin3e716_iter.savedCount]. replace (C+(S q-C)) with (S q) by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3xs6_z_f10_guard.rOK;lia|]. split;[unfold lin3xs6_z_f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k C K Big)|].
 split.
 { replace (S (S q-C)) with (S (S (q-C))) by lia. intros a A. destruct (Nat.eq_dec a (S (q-C))) as [E|E];[|exact (Sw a ltac:(lia))].
   subst a. cbv zeta. cbn [lin3e716_iter.savedCount].
   replace (C+S (q-C)) with (S q) by lia. replace (C+(q-C)) with q by lia.
   split;[exact Pos|]. split;[exact Kp|].
   split;[exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|]. left. left.
   destruct (bottom_ready k K) as [V _]. fold d r in V.
   assert (Fo:forced d r (S q)) by exact (proj1 (proj2 (proj2 Kp))).
   destruct (Sw (q-C) ltac:(lia)) as (_ & Kq & _). replace (C+(q-C)) with q in Kq by lia. destruct Kq as (_ & _ & Fq & _).
   pose proof (proj2 (next_bar d r q 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fq)) as B.
   change (lin3e663_rate.retreat 0) with 17 in B. lia. }
 split;[exact (lin3e725_tag.emitted_tags d r (S q) (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r (S q));[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r (S q))=(fr,3)).
 { destruct (wideMarker d r (S q));[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
Theorem pinch_wide_first_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 wideFour k q -> lin3e695_law.rootFirst k C -> C mod 2=0 -> 2*(8*k+64)<=C ->
 (64<=pK k)%Z -> pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb W First M2 Big X64 EX EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3w13_rootg.zero_wide k K X64 W) as Pos.
 pose proof (lin3w23_marker.last_marker k K X64) as Lq.
 destruct (lin3xs6_z_w48_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 assert (Eu:uWide n=turnsLeft (S n) (18+4*q+4)).
 { unfold uWide,lin3v16_mfour.uWide,lin3e705_gate.tailPairs. fold k q. f_equal. clear. lia. }
 assert (Eq:lin3i48_level.qeOf n=lin3e456_mar.sweep_size (S n)+PK k+3+turnsLeft (S n) (18+4*q+4)*(PK k+3)+tailWait q).
 { rewrite <-Eu. reflexivity. }
 set (qe:=lin3i48_level.qeOf n) in *.
 set (gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S (S q))).
 set (gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)).
 assert (Sz:Z.to_nat (13+Z.of_nat z-536870912)+(dP (profile k (S z))+39+(2*(3+z)+1))<=qe /\ qe+gr+gs+gs+16<=48*dP (profile k (S z)) /\ qe+gr+gs<=16*dP (profile k (S z))).
 { apply (lin3xs6_z_w11_size.stop_sizes n z qe (18+4*q+4) (S (S q)) Kz).
   - fold k q. clear. lia.
   - fold k q. clear. lia.
   - fold k q. rewrite Eq. clear. lia.
   - fold k q. rewrite Eq. unfold lin3e705_gate.tailWait. generalize (turnsLeft (S n) (18+4*q+4)*(PK k+3)). clear. intros. lia. }
 destruct Sz as (S1 & S2 & _).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu.
 pose proof (lin3w03_size.root_floor k z) as Rf.
 assert (Ed:dP (lowD k 3)=upperP k) by exact (lin3i08_join.root_scale k).
 assert (Nf:lin3i48_level.frOf n<>lin3f27_link.FV).
 { unfold lin3i48_level.frOf,lin3i39_rows.entryFront. cbv zeta. destruct (negb _);discriminate. }
 destruct (first_guard2 k (lin3i48_level.frOf n) (qe-(2*(3+z)+1)+2*(3+z)+1) qe K First Big Lq Pos Nf
   ltac:(rewrite Ed;clear - S1 Rf;lia) ltac:(rewrite Ed;fold C q gr;clear - S2 Lu;lia)) as (Cq & G). fold C q in Cq,G.
 destruct (lin3w48_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 assert (Mk:mk2 C=C/2).
 { unfold lin3e259_index.markerAt. pose proof (Nat.div_mod_eq C 2). pose proof (Nat.div_mod_eq (C+1) 2). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(clear;lia)). lia. }
 assert (Gd:lin3xs6_z_v14_face.guardsF n z (lin3i48_level.frOf n) qe (S (S q)) (C/2) (qe-(2*(3+z)+1)) qe (qe+gr+gs) (lin3w48_c_w13_fold.rowFs U2 U3 U4 us z)).
 { unfold lin3xs6_z_v14_face.guardsF. cbv zeta. fold k C q. rewrite <-Mk.
   split;[clear - Cq;lia|]. split;[apply Nat.le_add_r|]. split;[exact Nf|]. split;[exact G|]. split;[|split;[apply le_n|split;[clear - S1;lia|]]].
   - rewrite Fr. apply (lin3xs6_z_w03_size.all_okL2 _ _ _ _ _ _ _ (lin3xs6_z_w48_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T f)).
     + rewrite lin3i48_shape.rows_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
     + fold gs. pose proof (lin3i49_form.limit_mono (upperP k) (Pnx (upperP k)) ltac:(unfold Pnx;clear;lia)) as LM. clear - S2 Lu LM. lia.
   - exact (lin3w48_c_w13_fold.last_front U2 U3 U4 us z _ Fl). }
 assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 assert (O:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 pose proof (lin3v16_mfour.turns_wide n) as (T1 & T1').
 assert (QW:uWide n*(PK k+3)+2*q+7<=qe /\ qe<=uWide n*(PK k+3)+2*q+16*(PK k+3)+40).
 { rewrite Eq,<-Eu. pose proof (lin3i18_cap.scale_rel (S n) ltac:(clear - N4;lia)) as S3.
   replace (S n+4) with (S (level n)) in S3 by (unfold level;clear;lia).
   rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;clear;lia)) in S3.
   assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
   unfold lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC,lin3e705_gate.tailWait. fold k in S3,EP.
   revert S3 EP. generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))) (uWide n*(PK k+3)). clear. intros. lia. }
 pose proof (lin3xs6_z_v16_mfour.front_band2 n z _ _ _ _ _ _ _ (uWide n) Kz Gd T1 T1' (proj1 QW) (proj2 QW)) as Fb.
 pose proof (lin3xs6_z_w48_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T) as Sh.
 assert (Cl:lin3i48_level.closedW n z).
 { destruct Sh as (Ex & R3 & R4 & Ra).
   destruct (lin3x01_last.wide_turns n z Kz) as [U _].
   pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(clear;lia) ltac:(clear;lia)) as F5. change (4^5) with 1024 in F5.
   exact (lin3w01_gen.closedW_from n z Kz W ltac:(unfold lin3v16_mfour.uWide in U;clear - U F5;lia) Pos First M2 Tl Ex R3 R4 Ra). }
 exact (lin3xs6_z_v14_face.face_step n0 z _ _ _ _ _ src _ _ _ _ Kz N4 Z1 Zb
   (lin3xs6_z_w48_c_w12_level.entry_of n z X F U2 U3 U4 us K Kz EX EF T (or_introl First)) Sh
   (lin3xs6_z_v14_pass.stop_pass_mergeFour n z K4 K Cl) Gd Fb
   (lin3v05_end.cap_step n (S z) ltac:(clear - N4;lia) O) Start Nx).
Qed.
