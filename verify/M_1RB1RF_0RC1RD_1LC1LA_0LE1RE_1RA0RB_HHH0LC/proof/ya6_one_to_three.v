(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third e20_to_ex5_tie
 e221_to_e613_wide e224_to_e483_uniform e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range
 e259_to_i38_budget e26_to_e485_digits e27_to_e38_up e27_to_xv8_fall e307_to_xi2_seed e30_to_e40_chk e313_to_e593_input e318_to_e675_turn
 e343_to_e695_law e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e437_to_e566_core e445_to_i49_final e491_to_e706_join
 e499_to_e512_hit e547_to_h17_limit e558_to_h89_step e565_to_exv_law e577_to_h36_gate e586_to_e762_edge e629_to_e636_short e630_to_e674_lift
 e644_to_e648_wide e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e732_to_v12_mid e735_to_xv5_poly
 e736_to_x05_slot e74_to_e196_spill e774_to_xy4_slot2 i24_to_x05_three v18_to_w43_level w22_to_xh1_guard xi2_to_xt2_prod.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3ya6_one.
(* The occupied root at C = 1 mod 4 over any rows: the bottom B under the root is a variable, so row two may also be unpaid at 0 mod 4 (one bare gap).
   one_left : the visit; occ_law : up to the stop site. Any price of lin3w43_root.highPrice (low contacts included). *)
Import lin3e221_loop lin3r_rules lin3e223_place lin3e41_tow lin3e570_row lin3e91_chain lin3e42_fast lin3e504_hist lin3e257_measured lin3e671_law
 lin3e594_prefix lin3e669_origin lin3e669_align lin3e558_quiet lin3e525_tick lin3e577_tick lin3e578_move lin3e34_tr lin3e525_plan lin3e259_index
 lin3e573_order lin3v09_root lin3e288_reserve lin3v12_slot lin3e716_fields lin3e735_fee lin3e505_pay lin3e786_fields.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lin3e644_drive.depthTests
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount
 lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e653_site.stamp lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss
 lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY lin3e653_site.fourthAge rowPrice lin3e550_first.firstPrice lin3e584_row.profile
 rowFund lin3e540_touch.atDate lin3e502_date.first_date lin3h15_e504_hist.due rootLen lin3e661_place.installed lin3e659_bound.wideMarker
 lin3e108_end.UKg lin3e9_unit.KR lin3e9_unit.AP lin3e672_lean.afterLean lin3e672_lean.behindLean lin3e675_turn.canTurn lin3e675_zero.fitsRow
 lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e720_land.slots.
Local Transparent lin3e668_wrap.extended.
Definition occBot k (B:list lin3b2_rle.run) : list lin3b2_rle.run := let '(_,G,a,b):=lin3e720_land.slots k (S (lin3e671_law.rootDate k)) in lin3e716_fields.originalRear k G a b B.
Theorem one_left n B c :
 let k:=level n in let C:=rootDate k in
 6<=k -> C mod 4=1 -> lin3w43_root.highPrice k C -> lin3xi2_seed.atRootB n B c ->
 exists dst,c -[tm]->+ dst /\ lin3xt2_site.leftAt n (occBot k B) dst.
Proof.
 intros k C K Ph Price (Arr & Rear & _). pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 set (d:=lowD k 3). set (r:=lin3e504_hist.due k 0). set (m:=markerAt 2 C). set (P:=dP d).
 destruct (landed_fields n C c _ K F Arr Rear) as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 destruct (lin3x05_slot.slots_step k C K F L12 Ph) as (G0 & a0 & Rich & Pos & S1 & S2).
 rewrite S1 in Vis. injection Vis as EG Ea Eb. subst G a b.
 change (upperP k) with P in Rich,S2,At. fold m in S2.
 destruct (lin3w43_root.high_root_scan k C K F Price) as (Scan & LP & RL & New). fold d r m P in Scan,LP,RL,New.
 pose proof (proj1 (bottom_ready k K)) as V. fold d r in V.
 pose proof (floor_value d r C m V ltac:(unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia)) as X0.
 pose proof (proj1 (proj2 V)) as Reg. pose proof (proj1 V) as (_ & _ & _ & LO & _ & _ & _ & _ & _ & _ & _ & HOG & HKU & _ & _).
 fold P in Reg,HOG,HKU.
 pose proof (proj1 (lin3e773_lower.retry_limits d _ Reg (proj2 Price))) as XA. fold d r m in XA.
 pose proof (large_any P (valueAt d r C m) G0 a0 (regA_PL k 1 ltac:(lia)) Rich Pos XA) as Room.
 unfold MRof in Room.
 assert (XE:exitPay k C m=valueAt d r C m).
 { unfold lin3h15_e505_pay.exitPay. rewrite <-(bottom_cash k C ltac:(lia)). reflexivity. }
 rewrite XE in S2.
 assert (Hg:(4100<=hold P G0 a0)%N).
 { pose proof (proj1 (proj2 Fields)) as Stock. apply lin3e558_quiet.read_stock in Stock. destruct Stock as (_ & Hg & _). exact Hg. }
 assert (Act:goesUp P (rowIn d r C) [lvOf P (saved d r C m,sixGap P,Some (hold P G0 a0),None)]
   [lvOf P (saved d r (S C) m,middleFee P (valueAt d r C m),None,Some (save P G0 a0 (valueAt d r C m)))]).
 { intro X. rewrite <-RL. unfold middleFee,save. cbv zeta. rewrite <-LP.
   refine (lin3w43_scan.high_merge d (rowIn d r C) (saved d r C m) (hold P G0 a0) [] X Scan Hg _ _);fold P;rewrite LP.
   - assert (0<=128*4^Z.of_nat P)%Z by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
     assert (0<=valueAt d r C m)%Z by lia. nia.
   - exact Room. }
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 destruct (free_up n (Fb1R (S n)) T C _ _ c (root_room n C K F) At Act) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold lin3xt2_site.leftAt. fold k C d r m.
 exists T. eexists. split;[exact End|].
 unfold occBot. fold C. rewrite S2,<-Out.
 exact (root_kept d r (S C) m _ _ _ T New).
Qed.
Theorem occ_law n B c : let k:=level n in 6<=k -> lin3e671_law.rootDate k mod 4=1 -> lin3w43_root.highPrice k (lin3e671_law.rootDate k) -> lin3xi2_seed.atRootB n B c ->
 exists dst,c -[tm]->+ dst /\ lin3xs4_stop.siteR n (lin3xt2_site.leanRearR k (occBot k B)) dst.
Proof.
 intros k K M P At. destruct (one_left n B c K M P At) as (mid & R1 & L). destruct (lin3xt2_site.left_site n _ mid K L) as (dst & R2 & S2).
 exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|exact S2].
Qed.
Lemma low_high k : 6<=k -> lin3x05_case.lowBand k -> lin3w43_root.highPrice k (lin3e671_law.rootDate k).
Proof.
 intros K (O & R). split;[exact O|]. pose proof (proj1 (bottom_ready k K)) as V. split;[|left;exact R].
 pose proof (floor_value _ _ (lin3e671_law.rootDate k) (markerAt 2 (lin3e671_law.rootDate k)) V ltac:(unfold markerAt;pose proof (Nat.Div0.mul_div_le (lin3e671_law.rootDate k+1) 2);pose proof (lin3x05_one.root_large k K);lia)) as Fv.
 pose proof (proj1 V) as (_ & _ & _ & LO & _). unfold lin3x05_guard.contact. lia.
Qed.
End lin3ya6_one.

Module lin3ya6_three.
(* The occupied root at C = 3 mod 4 over any rows that take one more visit.
   The root's turn walks through row two once more, at the date S finalCall C. Here that walk is a hypothesis about the rows alone: again k B B1 (row two
   over the rest, B, becomes B1). paid_again : a paid row two has it. three_edge_left, three_edge_law : the root's turn, and up to the stop site. *)
Import lin3e221_loop lin3e549_bounds lin3r_rules lin3e223_place lin3e41_tow lin3e570_row lin3e91_chain lin3e38_lvl lin3e437_six lin3e554_source
 lin3e650_second lin3e548_cut lin3e659_bound lin3e504_hist lin3e257_measured lin3e9_unit lin3e323_base lin3e671_law lin3e504_class lin3e323_land
 lin3e594_prefix lin3e664_solid lin3e664_prefix lin3e669_origin lin3e669_align lin3e673_free lin3e558_quiet lin3e544_head lin3e525_tick lin3e772_index
 lin3e8_arith lin3e34_tr lin3e672_lean lin3e668_law lin3e38_sz lin3e15_ucls lin3e20_zone lin3e9_inv lin3e11_inv lin3e530_ledger lin3e259_index
 lin3e573_order lin3e658_lower lin3e665_early lin3e653_start lin3v09_root lin3e35_hcr lin3e127_toti lin3e772_bounds lin3e716_rear lin3e716_turn
 lin3e716_iter lin3e716_fields lin3e720_law lin3e505_pay lin3e730_pass lin3e786_switch lin3e786_fields lin3v12_mid lin3e774_residue lin3e774_land
 lin3e720_second lin3x05_slot lin3x05_one lin3e695_edge lin3e695_low lin3e695_line lin3e549_second lin3x05_three.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lin3e644_drive.depthTests
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue initialUpper lin3e554_guard.upperValue lin3e584_plan.amount lin3e642_pay.visits_left
 lin3e565_tail.thirdLength lin3e653_site.stamp lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX
 horizonY lin3e653_site.fourthAge rowPrice lin3e550_first.firstPrice lin3e584_row.profile rowFund lin3e540_touch.atDate lin3e502_date.first_date
 lin3h15_e504_hist.due rootLen lin3e661_place.installed wideMarker lin3e108_end.UKg KR AP afterLean behindLean lin3e675_turn.canTurn
 lin3e675_zero.fitsRow lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e720_land.slots.
Local Transparent lin3e668_wrap.extended.
Definition again k (B B1:list lin3b2_rle.run) : Prop := let d:=secondD k in
 exists w T,walks (dP d) (rowIn d (initialUpper k) (S (finalCall (rootDate k)))) [] B w T /\ runsZ (dP d) w T=B1.
Theorem paid_again k U : 6<=k -> rootDate k mod 4=3 -> secondToll k=true -> again k (secondOut k (rootDate k) U) (secondOut k (S (rootDate k)) U).
Proof. intros K M Tl. exact (second_again k (rootDate k) U K (root_date k K) (root_large k K) M Tl). Qed.
(* contact up to the edge 15 A <= 352 X, A = 12P+16+4x *)
Theorem three_edge_left n B B1 c :
 let k:=level n in let C:=rootDate k in let x:=valueAt (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C) in
 6<=k -> C mod 4=3 -> mergePrice k C -> (15*(12*Z.of_nat (upperP k)+16+4*x)<=352*4^Z.of_nat (upperP k))%Z -> again k B B1 -> lin3xi2_seed.atRootB n B c ->
 exists dst,c -[tm]->+ dst /\ lin3xt2_site.leftAt n (lin3ya6_one.occBot k B1) dst.
Proof.
 intros k C x K Ph Price X4 Toll (Arr & Rear & _). pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (root_large k K) as L12. fold C in L12.
 set (d:=lowD k 3) in *. set (r:=lin3e504_hist.due k 0) in *. set (m:=markerAt 2 C) in *. set (P:=dP d).
 destruct (landed_fields n C c _ K F Arr Rear) as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 pose proof (lin3i24_root.third_slots k C ltac:(lia) L12 Ph) as S1. cbv zeta in S1.
 set (u:=S (finalCall C)) in *. rewrite S1 in Vis. injection Vis as EM EG Ea Eb. subst G a b.
 pose proof (lin3x05_carry.call_date C L12 Ph) as CD. fold u in CD.
 assert (EM2:S (S (lin3e557_fields.rootAge u))=m) by exact EM.
 destruct (root_mid k C K F Price) as (Scan & LP & RL & New). fold d r m P in Scan,LP,RL,New. fold x in LP.
 assert (XE:exitPay k (callDate u) (S (S (lin3e557_fields.rootAge u)))=x).
 { rewrite <-CD,EM2. unfold x,lin3h15_e505_pay.exitPay. rewrite <-(bottom_cash k C ltac:(lia)). reflexivity. }
 pose proof F as Fu. rewrite CD in Fu.
 pose proof (lin3x93_route.over_edge k u K Fu) as Rt. cbv zeta in Rt. rewrite XE in Rt. specialize (Rt X4).
 pose proof (lin3x05_carry.over_third k u K Fu) as TG.
 pose proof (lin3x05_carry.over_amount k u K Fu) as Amt. cbv zeta in Amt. rewrite XE in Amt.
 pose proof (lin3x05_carry.over_token k u K) as Tok. cbv zeta in Tok. rewrite XE in Tok.
 change (upperP k) with P in Rt,TG,Amt,Tok,At.
 pose proof (proj1 (proj2 Fields)) as Stock. fold d r m in Stock. change (upperP k) with P in Stock.
 apply lin3e558_quiet.read_stock in Stock.
 assert (Row:lin3xb1_mid.midRowC d (rowIn d r C) (saved d r C m) (sixGap P) (lin3e720_law.placed k u) (merged k u)).
 { split;[exact Scan|]. split;[exact Stock|].
   pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Scan)))))) as Ou. cbv zeta in Ou.
   fold P in Ou. rewrite LP in Ou. rewrite <-Ou. exact (conj Rt TG). }
 destruct Toll as (w & Tail & Act2 & Eq2). fold C u in Act2.
 change (walks (Pnx P) (rowIn (secondD k) (initialUpper k) u) [] B w Tail) in Act2.
 rewrite <-Amt in Act2.
 pose proof (lin3xb1_mid.mid_walkC d (rowIn d r C) (saved d r C m) (sixGap P) (lin3e720_law.placed k u) (merged k u) [] B w Tail Row
   ltac:(fold P;rewrite LP;exact Act2)) as Up.
 fold P in Up. unfold afterCarry in Up. rewrite RL,LP in Up. change (lin3e720_law.placed k u) with (lin3e507_seq.fee k (lin3e557_fields.rootAge u)) in Up at 2.
 rewrite Tok in Up. unfold d,r in Up. rewrite (root_cash k C ltac:(lia)) in Up. fold d r in Up.
 pose proof (root_room' n C K F) as Rm. rewrite Out in At.
 destruct (free_walk n (Fb1R (S n)) B C _ c Tail _ Rm At Up) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold lin3xt2_site.leftAt. fold k C d r m.
 exists Tail. eexists. split;[exact End|]. split;[exact New|].
 unfold lin3ya6_one.occBot. fold C. rewrite (lin3x05_carry.slots_next k C L12 Ph). fold u. unfold originalRear. cbn [lvOf runsZ runsA runsB].
 rewrite split_trail. f_equal. change (upperP k) with P. change (dP (secondD k)) with (Pnx P) in Eq2. fold P. rewrite Eq2.
 replace (Z.to_N (normalGap k (S u)+2)-2)%N with (Z.to_N (normalGap k (S u))) by lia. reflexivity.
Qed.
Theorem three_edge_law n B B1 c : let k:=level n in let C:=rootDate k in let x:=valueAt (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C) in
 6<=k -> C mod 4=3 -> mergePrice k C -> (15*(12*Z.of_nat (upperP k)+16+4*x)<=352*4^Z.of_nat (upperP k))%Z ->
 again k B B1 -> lin3xi2_seed.atRootB n B c ->
 exists dst,c -[tm]->+ dst /\ lin3xs4_stop.siteR n (lin3xt2_site.leanRearR k (lin3ya6_one.occBot k B1)) dst.
Proof.
 intros k C x K M P X Ag At. destruct (three_edge_left n B B1 c K M P X Ag At) as (mid & R1 & L). destruct (lin3xt2_site.left_site n _ mid K L) as (dst & R2 & S2).
 exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|exact S2].
Qed.
(* the two older contact bounds lie under the edge *)
Lemma under_edge k x : 6<=k -> (4*x+1<=23*4^Z.of_nat (upperP k))%Z -> (15*(12*Z.of_nat (upperP k)+16+4*x)<=352*4^Z.of_nat (upperP k))%Z.
Proof.
 intros K X. pose proof (proj1 (proj1 (lin3e42_fast.regA_PL k 1 ltac:(lia)))) as R. change (976<=upperP k) in R.
 pose proof (lin3x93_return.big_q (upperP k) ltac:(lia)). lia.
Qed.
Lemma edge_23 k x : 6<=k -> (1024*4^Z.of_nat (upperP k)*x+256*4^Z.of_nat (upperP k)+8<=5888*(4^Z.of_nat (upperP k)*4^Z.of_nat (upperP k)))%Z ->
 (15*(12*Z.of_nat (upperP k)+16+4*x)<=352*4^Z.of_nat (upperP k))%Z.
Proof.
 intros K X. apply (under_edge k x K). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia) ltac:(lia)) as A. revert A X. clear. generalize (4^Z.of_nat (upperP k))%Z. intros A A0 X.
 apply Z.lt_succ_r. apply (Z.mul_lt_mono_pos_l (256*A)); nia.
Qed.
End lin3ya6_three.
