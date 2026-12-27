(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie
 e232_to_e493_land e239_to_e506_start e259_to_i38_budget e30_to_e40_chk e318_to_e675_turn e343_to_e695_law e39_to_w08_pow e409_to_h50_bridge
 e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e547_to_h17_limit e565_to_exv_law
 e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e679_to_e695_base e687_to_x04_spent e697_to_h22_four e714_to_x04_gap
 e715_to_v19_ctwo e724_to_f80_f23_bottom e725_space_to_space e734_to_x03_tape e736_to_x05_slot e741_to_v11_wordall e74_to_e196_spill e756_to_i22_rear
 e786_to_v10_fold f17_to_h93_rows i02_to_v14_face i03_to_v13_slot i03_to_zf0_contact i12_to_w12_guards i24_to_x05_three.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3i09_trail.
Import lin3e20_zone lin3e41_tow lin3e257_measured lin3e504_hist lin3e35_kap lin3e38_lvl lin3e39_inst lin3e669_origin lin3e725_tag lin3e695_base.
Local Opaque lin3e27_geo.lam2 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e699_guard.lastTurn lin3e137_cnt.cntA P0K.
Theorem root_row_ok k u0 :
 6<=k -> 2*(8*k+64)<=u0 -> lin3h97_row.rowOK (lowD k 3) (lin3e504_hist.due k 0) u0.
Proof.
 intros K U. destruct (bottom_ready k K) as [V A].
 assert (Pl:plainRow (lowD k 3) (lin3e504_hist.due k 0)).
 { split;[exact V|]. split.
   - change (dP (lowD k 3)) with (Pnx (PK k)). apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold Pnx. lia.
   - intro x. change (dlam (lowD k 3)) with (lamT 0). change (dkap (lowD k 3)) with (kapT k 0).
     exact (lin3e735_plain.tier_residue k 0 K x). }
 destruct (lin3h95_scale.root_lean (lowD k 3) (lin3e504_hist.due k 0) k u0 K eq_refl eq_refl eq_refl Pl A U)
   as (_ & Pa & Mi & Le).
 split;[|split;[exact (root_lined k K)|exact (conj Pa (conj Mi Le))]].
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F. change (976<=dP (lowD k 3)) in F. lia.
Qed.
End lin3i09_trail.

Module lin3i04_ten.
Import List lin3e584_row lin3e764_clock lin3e765_back lin3e653_find lin3e565_tail.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY
 lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund limitAt
 lin3e653_site.fourthAge.
Lemma index_step k j :
 indexAge k (S j)=thirdLength (limitAt (lin3e584_row.profile k (S j)) (lin3e584_plan.amount k (S j)) (indexAge k j)).
Proof. unfold indexAge. cbn [ordinary]. destruct (ordinary k j) as [m s]. reflexivity. Qed.
End lin3i04_ten.

Module lin3v13_root.
Import lin3e714_train lin3e718_law lin3e20_zone lin3e41_tow lin3e659_bound lin3e663_drift lin3e664_head lin3e675_zero lin3e716_iter lin3e257_measured
 lin3e259_index lin3e504_hist lin3e669_origin lin3e695_law lin3e719_init lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate
 lin3e720_land lin3f16_older lin3f18_sweep.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lastTurn.
Local Transparent lin3e675_zero.fitsRow.
Theorem root_layersV k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 6<=k -> 0<wideMarker d r q -> rootFirst k C ->
 C<q /\ lin3v13_scan.guardsV d r C (markerAt 2 C) (S (q-C)).
Proof.
 intros C d r q K Lm First.
 assert (Case:seedCase k C (markerAt 2 C)) by (left;split;[exact First|split;reflexivity]).
 destruct (seed_keep k C (markerAt 2 C) K Case) as [Range Ready]. fold C d r in Range,Ready.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (room_past k C K F) as Rm. pose proof (proj1 (turn_spec k K)) as Ts. fold q in Ts.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (bottom_ready k K) as [V A].
 assert (Pos:forall a,a<=q-C -> 0<wideMarker d r (C+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (C+a) 0 (q-(C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (C+a+(q-(C+a))) with q in I by lia. lia. }
 split;[lia|].
 intros a J. cbv zeta.
 split;[exact (Pos a ltac:(lia))|]. split;[exact (Ready a)|]. split.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. exact (initial_marks k K).
   + rewrite Nat.add_succ_r. exact (previous_valid k (C+a) K).
 - destruct a as [|a];cbn [savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Ready 0) as (_ & Fit & _). cbn [savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d r C) (markerAt 2 C)) as [Lt|Ge];[left;exact Lt|right].
     split;[lia|exact Y].
   + left. left. destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (next_bar d r (C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
     rewrite (Nat.add_succ_r C a) in Z |- *. lia.
Qed.
Theorem root_guardV k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 6<=k -> rootFirst k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 lin3i42_link.botOKG (dP d) (lin3f27_link.FE,3) (slots k C) ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r C (S q)+3<=lin3e714_train.limit (dP d) ->
 C<q /\
 lin3v13_link.rowGuardV 9 d r C (markerAt 2 C) (S q) (slots k C) (fr,3) lo hi.
Proof.
 intros C d r q K First Big Lq Nf Bg Lo Hi.
 destruct (root_layersV k K Lq First) as (Cq & Sw). fold C d r q in Cq,Sw.
 split;[exact Cq|].
 assert (Et:S q-C=S (q-C)) by lia.
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et.
 assert (Sv:lin3e716_iter.savedCount d r C (markerAt 2 C) (S (q-C))=wideMarker d r q).
 { unfold lin3e716_iter.savedCount. replace (C+(q-C)) with q by lia. reflexivity. }
 rewrite Sv.
 split;[unfold lin3f10_guard.rOK;lia|]. split;[unfold lin3f10_guard.rOK;lia|].
 split;[exact (proj1 (lin3i09_trail.root_row_ok k C K Big))|].
 split;[intros _;exact (lin3i09_trail.root_row_ok k C K Big)|].
 split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags d r q (lin3i49_form.plain_root k K))|].
 split;[destruct (wideMarker d r q);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d r q)=(fr,3)).
 { destruct (wideMarker d r q);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact Bg|]. split;[exact Lo|exact Hi].
Qed.
End lin3v13_root.

Module lin3v15_root.
Import lin3e714_train lin3e20_zone lin3e41_tow lin3e659_bound lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e548_cut lin3e668_law
 lin3e695_law lin3e699_guard lin3e671_law lin3e720_land.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lastTurn.
Theorem root_slots_three k C :
 6<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k C) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)=(lin3f27_link.F1,3).
Proof.
 intros K F L M.
 destruct (lin3i24_root.third_facts k C K F L M) as (_ & Pair).
 rewrite (lin3i24_root.third_slots k C ltac:(lia) L M). cbv zeta.
 split;[|reflexivity].
 split;[reflexivity|]. split;[reflexivity|exact Pair].
Qed.
Theorem root_slots_zeroG k C :
 6<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=0 ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k C) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)=(lin3f27_link.FE,3).
Proof.
 intros K F L M. rewrite (lin3i20_kinds.slots_zero k C L M). cbv zeta.
 set (u:=S (finalCall C)).
 assert (V:4*u+7<C).
 { unfold u,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 split;[|reflexivity].
 split;[exact (lin3i20_kinds.rich_tagged _ _ (lin3e724_origin.return_price k C u K F V))|exact I].
Qed.
Theorem root_slots_any k C :
 6<=k -> lin3e548_cut.firstOver k C -> 12<=C ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k C).
Proof.
 intros K F L.
 pose proof (Nat.mod_upper_bound C 4 ltac:(lia)) as B.
 destruct (C mod 4) as [|[|[|[|x]]]] eqn:M;[| | | |lia].
 - exact (proj1 (root_slots_zeroG k C K F L M)).
 - exact (proj1 (lin3v10_slot.root_slots_one k C K F L M)).
 - pose proof (lin3i09_slots.root_slots_two k C K F L M) as W.
   rewrite (lin3i09_slots.slots_two k C L M) in W |- *. cbv zeta in W |- *.
   destruct W as (_ & W). exact (conj eq_refl W).
 - exact (proj1 (root_slots_three k C K F L M)).
Qed.
Theorem root_guard_any k (fr:lin3f27_link.front) lo hi :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 6<=k -> rootFirst k C -> 2*(8*k+64)<=C ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r C (S q)+3<=lin3e714_train.limit (dP d) ->
 C<q /\
 lin3v13_link.rowGuardV 9 d r C (markerAt 2 C) (S q) (slots k C) (fr,3) lo hi.
Proof.
 intros C d r q K First Big Lq Nf Lo Hi.
 pose proof (root_slots_any k C K (root_date k K) ltac:(lia)) as Bg.
 rewrite <-(lin3i08_join.root_scale k) in Bg.
 exact (lin3v13_root.root_guardV k fr lo hi K First Big Lq Nf Bg Lo Hi).
Qed.
End lin3v15_root.

Module lin3x47_face.
Import List lin3e257_measured lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e525_tick lin3e223_place lin3e504_hist lin3e787_site
 lin3e716_iter.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lin3e699_guard.lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition paidBase P (g:N) (sv:lin3e257_budget.fields) (X:list run) : list run :=
 trailRuns [lin3e525_tick.sixGap P] (lin3e20_zone.runsA P (Some g) (lin3e729_slots.slotRuns P sv X)).
End lin3x47_face.
