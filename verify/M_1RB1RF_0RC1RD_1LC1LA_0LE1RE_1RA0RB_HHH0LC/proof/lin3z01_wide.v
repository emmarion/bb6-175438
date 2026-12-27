From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land
 e259_to_i38_budget e318_to_e675_turn e343_to_e695_law e445_to_i49_final e450_to_xi2_site e477_to_f03_head e499_to_e512_hit e56_to_e57_ev
 e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e714_to_x04_gap e725_space_to_space e72_to_e76_stop e734_to_x03_tape
 e742_to_v05_band e756_to_i22_rear e774_to_xf2_cut e786_to_v10_fold e82_to_e456_cap e83_to_e89_tokj ex4_to_xf1_pass ex4_to_xv5_root f17_to_h93_rows
 i02_to_v14_face i03_to_zf0_contact i04_to_x47_face i12_to_w12_guards v15_to_x01_empty w12_to_w14_rootg.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e35_kap lin3e41_tow lin3e456_mar lin3e705_end lin3r_rules lin3w11_size.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e41_tow.
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound lin3e663_drift.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require lin3e221_loop.
Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e669_origin lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Import lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules.
Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require lin3e35_kap.
Import lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require lin3e35_kap lin3e705_end.
Import lin3e223_place lin3e83_law lin3e35_kap lin3e705_end.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Import lin3e504_hist lin3e669_origin lin3e705_gate lin3e716_iter.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation slots := lin3e720_land.slots.
Local Open Scope nat_scope.
Theorem first_guard2 k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let q:=lastTurn k in
 6<=k -> lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker d r q ->
 0<wideMarker d r (S q) -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r C (S (S q))+3<=lin3e714_train.limit (dP d) ->
 C<q /\ lin3v13_link.rowGuardV 9 d r C (mk2 C) (S (S q)) (slots k C) (fr,3) lo hi.
Proof.
 intros C d r q K First Big Lq Pos Nf Lo Hi.
 pose proof (lin3v15_root.root_slots_any k C K (lin3e671_law.root_date k K) ltac:(lia)) as Bg.
 rewrite <-(lin3i08_join.root_scale k) in Bg.
 destruct (lin3v13_root.root_layersV k K Lq First) as (Cq & Sw). fold C d r q in Cq,Sw.
 pose proof (lin3w01_seed.first_keep k K First (S (q-C))) as Kp. cbv zeta in Kp. fold C d r in Kp. cbn [lin3e716_iter.savedCount] in Kp.
 replace (C+S (q-C)) with (S q) in Kp by lia. replace (C+(q-C)) with q in Kp by lia.
 split;[exact Cq|].
 assert (Et:S (S q)-C=S (S q-C)) by lia.
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et.
 assert (Sv:lin3e716_iter.savedCount d r C (mk2 C) (S (S q-C))=wideMarker d r (S q)).
 { cbn [lin3e716_iter.savedCount]. replace (C+(S q-C)) with (S q) by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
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
