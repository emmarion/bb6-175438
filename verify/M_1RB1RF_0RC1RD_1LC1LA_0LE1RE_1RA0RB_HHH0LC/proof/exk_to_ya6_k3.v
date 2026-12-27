(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import d0_to_e12_ret e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third e20_to_ex5_tie e221_to_e613_wide
 e224_to_e483_uniform e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e252_to_e391_range e259_to_i38_budget e26_to_e485_digits
 e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e343_to_e695_law e38_to_e772_index e39_to_w08_pow
 e409_to_h50_bridge e426_to_f44_endv e437_to_e566_core e445_to_i49_final e450_to_xi2_site e491_to_e706_join e499_to_e512_hit e547_to_h17_limit
 e565_to_exv_law e586_to_e762_edge e629_to_e636_short e630_to_e674_lift e644_to_e648_wide e649_to_ya6_rows e650_to_xv4_visit e652_to_i37_row
 e674_to_i47_put e678_to_e716_rear e732_to_v12_mid e736_to_x05_slot e74_to_e196_spill e756_to_i22_rear e764_to_xy4_read e774_to_xy4_slot2
 e786_to_v10_fold e83_to_e89_tokj exv_to_yb1_paid f17_to_h93_rows i24_to_x05_three v18_to_w43_level w22_to_xh1_guard w41_to_xt7_root xi2_to_xt2_prod
 xv5_to_ya6_two.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3exk_carry.
(* Date 3 mod 4 off the line, contact up to 23/4 X: the visit merges at the root and carries on into row two. The conclusion has the form occAt. How row
   two takes the extra visit is a hypothesis, discharged below in the two known cases. *)
(* the merge condition holds in the whole range of retryPrice (15 A <= 112 X, or 8X+3P+12 <= A with 15 A <= 352 X): below 16X+3P the head goes back to the block edge first, then merges *)
Import List lin3e221_loop lin3e549_bounds lin3e570_row lin3e91_chain lin3e38_lvl lin3e437_six lin3e554_source lin3e650_second lin3e548_cut
 lin3e659_bound lin3e504_hist lin3e257_measured lin3e9_unit lin3e323_base lin3e671_law lin3e504_class lin3e323_land lin3e594_prefix lin3e664_solid
 lin3e664_prefix lin3e669_origin lin3e669_align lin3e673_free lin3e558_quiet lin3e544_head lin3e772_index lin3e8_arith lin3e672_lean lin3e668_law
 lin3e38_sz lin3e20_zone lin3e11_inv lin3e530_ledger lin3e259_index lin3e573_order lin3e658_lower lin3e665_early lin3e653_start lin3v09_root
 lin3e35_hcr lin3e127_toti lin3e772_bounds lin3e716_rear lin3e716_turn lin3e716_iter lin3e716_fields lin3e720_law lin3e505_pay lin3e730_pass
 lin3e786_switch lin3e786_fields lin3v12_mid lin3e774_residue lin3e774_land lin3e720_second lin3x05_slot lin3x05_one lin3e695_edge lin3e695_low
 lin3e695_line lin3e549_second lin3x05_three lin3r_rules lin3e34_tr lin3e9_inv lin3e17_valb lin3e525_tick lin3e15_ucls lin3e223_place lin3e41_tow.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lin3e644_drive.depthTests
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue initialUpper lin3e554_guard.upperValue lin3e584_plan.amount lin3e642_pay.visits_left
 lin3e565_tail.thirdLength lin3e653_site.stamp lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX
 horizonY lin3e653_site.fourthAge rowPrice lin3e550_first.firstPrice lin3e584_row.profile rowFund lin3e540_touch.atDate lin3e502_date.first_date
 lin3h15_e504_hist.due rootLen lin3e661_place.installed wideMarker lin3e108_end.UKg KR AP afterLean behindLean lin3e675_turn.canTurn
 lin3e675_zero.fitsRow lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e720_land.slots.
Local Transparent lin3e668_wrap.extended.
Lemma retry_at_merges d x : LvD d -> RegSz (dP d) -> (x mod mZ (dh d)=dc d)%Z -> lin3e773_lower.retryPrice d x -> lin3v12_mid.mergesAt d x.
Proof.
 intros D R Res Pr a b C.
 destruct (lin3e773_retry.retry_merge d x a b (sixGap (dP d)-ue (dcl d))%N [] [] a b D R Pr Res
   (lin3e20_asc.crosses_nil _ _ _ _ (proj1 C)) C) as (j & m & H & rho & v & (_ & _ & Run) & M & Cost).
 exists rho,v. split;[|exact Cost]. split.
 - exact (proj1 (proj2 (mergeB_ok _ _ _ _ _ _ _ _ 4100%N 0inf 0inf M ltac:(clear;lia)))).
 - intros g l rr Hg. refine (evstep_progress_trans _ _ _ _ (Run l _) _).
   exact (proj2 (proj2 (mergeB_ok _ _ _ _ _ _ _ _ g l rr M Hg))).
Qed.
Lemma high_merges k C : 6<=k -> lin3e548_cut.firstOver k C -> lin3w43_root.highPrice k C -> mergePrice k C.
Proof.
 intros K F [Odd Pr]. destruct (root_digit k C K F Odd) as [Res _].
 destruct (bottom_ready k K) as [V _]. pose proof V as (Lv & Reg & _).
 split;[exact Odd|]. split;[exact (retry_at_merges _ _ Lv Reg Res Pr)|exact (proj1 (lin3e773_lower.retry_limits _ _ Reg Pr))].
Qed.
End lin3exk_carry.

Module lin3ya6_k3.
(* The occupied root at C = 3 mod 4: the merge price holds for every contact with 15 A <= 352 X (A = 4 contact + 12 P + 16). *)
Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3e257_measured lin3e671_law.
Local Notation contact := lin3x05_guard.contact.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e227_upper.tollL rootDate lin3e699_guard.lastTurn upperP.
Lemma contact_pos k : 6<=k -> rootDate k mod 2=1 -> (0<=contact k)%Z.
Proof. intros K O. exact (proj2 (lin3x05_three.root_digit k _ K (root_date k K) O)). Qed.
Theorem three_price k : 6<=k -> rootDate k mod 4=3 -> (15*(12*Z.of_nat (upperP k)+16+4*contact k)<=352*4^Z.of_nat (upperP k))%Z -> lin3x05_three.mergePrice k (rootDate k).
Proof.
 intros K M Hi. pose proof (lin3ya6_two.odd_of _ 3 (or_intror eq_refl) M) as O. pose proof (root_date k K) as F.
 pose proof (lin3i08_join.root_scale k) as Sc.
 destruct (Z_le_gt_dec (12*Z.of_nat (upperP k)+16+4*contact k) (16*4^Z.of_nat (upperP k))) as [A16|A16].
 - destruct (lin3xt7_root.occ_tri k O ltac:(unfold lin3e772_index.chargeAt;cbv zeta;rewrite Sc;exact A16)) as [L|[Mi|H]].
   + exact (lin3x05_three.inside_price k _ K F (lin3x05_case.low_price k L)).
   + exact (lin3x05_merge.middle_root k K O Mi).
   + apply (lin3exk_carry.high_merges k _ K F). split;[exact O|]. split;[exact (contact_pos k K O)|]. right.
     change (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (rootDate k) (lin3e259_index.markerAt 2 (rootDate k))) with (contact k).
     unfold lin3w43_level.highBand,lin3e772_index.chargeAt in H |- *. cbv zeta in H |- *. rewrite Sc in *. clear - H. split;lia.
 - apply (lin3exk_carry.high_merges k _ K F). split;[exact O|]. split;[exact (contact_pos k K O)|]. right.
   change (lin3e573_order.valueAt (lowD k 3) (lin3e504_hist.due k 0) (rootDate k) (lin3e259_index.markerAt 2 (rootDate k))) with (contact k).
   unfold lin3e772_index.chargeAt. cbv zeta. rewrite Sc.
   pose proof (lin3xe3_root.big_up k K) as B. pose proof (lin3w22_mid.upper_big k K) as U. split;lia.
Qed.
Section Three.

End Three.
End lin3ya6_k3.
