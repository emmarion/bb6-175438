(* lin3yb7_w_yb1_bare (stage lin3yb1, by hand): THE NUMBERS OF A ROW THAT CARRIES at x = thirdDate h + 3, on a price rectangle (any level k, any row index i); twin of lin3xf4_two (spent row) with slot 3.
   pass_x : lin3yb1_carry.passOnce, from 2 price <= 11 4^P, the class of the price in the short window (Mid) and the word above ready (Rdy).
   bare_free : the line guard of the row from S x on, front FE.   No level, no step bound. *)
From L3 Require lin3yb7_ready lin3yb7_cut.
From L3 Require lin3yb1_carry lin3i37_row lin3yb1_again lin3e716_iter lin3e669_align lin3x93_route lin3e271_full lin3e229_hit lin3e582_route lin3e580_sound lin3e768_prior lin3e768_pass lin3e769_ready lin3e583_block lin3e577_block lin3e566_core lin3e566_weight lin3e570_slots lin3e230_cost lin3e525_tick lin3e549_fee lin3e288_class lin3x93_wide lin3f34_rows lin3w11_rows lin3e565_tail lin3i49_form.
From L3 Require lin3xf4_cut lin3xf4_slot lin3e774_inside lin3e774_residue lin3e774_land lin3e772_index lin3e772_rich lin3e38_sz lin3xe5_cut lin3xs6_z_xe5_cut lin3x12_guard lin3xs6_z_x12_guard lin3w10_size lin3xs6_z_w10_size lin3w08_guard lin3f10_guard lin3xs6_z_f10_guard lin3i41_prices lin3e767_fund lin3e729_caller lin3x04_spent lin3e669_align lin3xe5_cut lin3xs6_z_xe5_cut lin3e579_speed lin3e42_fast.
From L3 Require lin3e105_skel lin3e20_zone lin3e227_upper lin3e27_geo lin3e288_reserve lin3e302_pure lin3e304_many lin3e305_room lin3e318_three lin3e35_kap lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e40_x lin3e41_tow lin3e549_gate lin3e555_order lin3e565_seed lin3e566_stream lin3e570_block lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e659_bound lin3e664_prefix lin3e669_align lin3e672_lean lin3e695_drop lin3e695_turn lin3e707_token lin3e714_train lin3xs6_z_e714_train lin3e722_price lin3e725_tag lin3e735_plain lin3e93_sweep lin3e9_inv lin3e9_unit lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f54_fee lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h68_price lin3h70_third lin3i12_rows lin3i27_rect lin3i37_row lin3i38_kept lin3i38_root lin3i42_link lin3xs6_z_i42_link lin3i43_cut lin3xs6_z_i43_cut lin3i43_lean lin3i43_rows lin3xs6_z_i43_rows lin3v11_tie lin3xs6_z_v11_tie lin3v15_empty lin3xs6_z_v15_empty lin3w09_cut lin3w18_low lin3xs6_z_w18_low lin3w36_row lin3xs6_z_w36_row lin3x17_row lin3ex6u_c_h50_bridge lin3ex6u_c_i37_row lin3x92_cap lin3x92_scan lin3xs6_z_x92_scan lin3xb1_again lin3xb7_cut lin3xb7_link lin3xs6_z_xb7_link.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e39_inst lin3e20_zone lin3e9_inv lin3e302_pure lin3e27_geo lin3h17_e546_gate lin3h22_values lin3e227_upper.
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
From L3 Require Import lin3h36_four.
From L3 Require Import lin3i27_rect.
From L3 Require Import lin3xf4_two.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation massG := lin3h32_line.massG.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation row_scale := lin3e305_room.row_scale.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation rowGuardG := lin3xs6_z_i42_link.rowGuardG.
Local Notation rowFrontG := lin3i42_link.rowFrontG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Unset Lia Cache.
Unset Nia Cache.
Local Notation viable := lin3e664_prefix.viable.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Section Extend.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowPrice lin3e566_stream.rowGap lin3e570_slots.sentAt lin3e570_slots.feeAt.
(* lin3e768_prior.extend_ready from routes instead of permits *)
Lemma extend_route d r h (u:=lin3e566_core.localDate (S h)) :
 lin3e42_fast.RegA (dP d) -> lin3e583_block.routePaid d r h -> (forall v,u<=v<u+3 -> lin3e570_row.rowFund d r v) -> (0<=rowPrice d r (u+3))%Z ->
 lin3e566_stream.rowReady d r h /\ (0<=lin3e230_cost.thirdGap (dP d) (lin3e570_slots.savedAt d r u (lin3e566_stream.rowGap d r h)))%Z.
Proof.
 intros R A F X. pose proof (lin3e583_block.route_lv _ _ _ A) as D. pose proof (proj1 (proj2 D)) as L. pose proof (lin3e583_block.route_rich _ _ _ R A) as G.
 pose proof (proj1 (lin3e570_block.price_bounds _ _ _ (F u ltac:(lia)))) as P0. pose proof (lin3e570_block.price_bounds _ _ _ (F (S u) ltac:(lia))) as P1. pose proof (proj1 (lin3e570_block.price_bounds _ _ _ (F (S (S u)) ltac:(lia)))) as P2.
 split.
 - split;[exact D|]. split;[exact R|]. split;[exact (lin3e583_block.route_prices _ _ _ A)|].
   rewrite <-lin3e566_stream.step_core by exact L. split;[|exact G].
   destruct (lin3e570_block.row_diagonal d r (S h) L) as (B & C & E & H).
   unfold lin3e549_fee.payable4. cbv zeta. rewrite <-B,<-C,<-E,<-H. exact (conj P0 (conj P1 (conj P2 X))).
 - unfold lin3e570_slots.savedAt. apply lin3e288_reserve.rich_gap;[exact R|exact G|exact P0|]. pose proof (lin3e288_class.max_width _ D). lia.
Qed.
Lemma sent_def d r t G : lin3e525_tick.further (dP d) (rowPrice d r (t+3)) (lin3e570_slots.feeAt d r t) (lin3e570_slots.savedAt d r t G)=lin3e570_slots.sentAt d r t G.
Proof. reflexivity. Qed.
Lemma sent_gen d r h : (2<=dlam d)%Z -> (forall j,j<=h -> lin3e566_stream.rowReady d r j) ->
 lin3e525_tick.further (dP d) (rowPrice d r (thirdDate h+3)) (lin3e570_slots.feeAt d r (thirdDate h)) (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h))=childClock d r h.
Proof.
 intros L Rd. rewrite sent_def,lin3e768_prior.date_three,lin3e570_block.sent_gap by exact L. exact (lin3e566_weight.stream_law d r h Rd).
Qed.
End Extend.
Section Two.
Variables (k i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h m jT:nat).
Local Notation r := (xs 0%nat).
Local Notation x := (thirdDate h+3)%nat.
Local Notation P := (dP d).
Hypothesis K : (7<=k)%nat.
Hypothesis I : (i<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W xs (8+4*h+3) (5+2*h).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Mny : 4*dM d<=4^Z.of_nat (dP d).
Hypothesis Age : (S (dh d)<=lin3e579_speed.speed i*(x-x/2))%nat.
Hypothesis Ub : lin3yb7_ready.dateOK k i x.
Hypothesis J : (S x<m)%nat.
Hypothesis Cap : rowPrice d r x<=APz P.
Hypothesis C11 : 2*rowPrice d r x<=11*4^Z.of_nat P.
Hypothesis Low : rowPrice d r x<tollL P.
Hypothesis Tl : tollL P<=rowPrice d r (S x).
Hypothesis Tw : (jT+1<=S x/2)%nat /\ tollL P<=valueAt d r (S x) jT.
Hypothesis Zero : valueAt d r m 0<=APz P.
Lemma even_x : (x mod 2=0)%nat.
Proof. unfold thirdDate. replace (9+4*h+3)%nat with (0+(6+2*h)*2)%nat by lia. rewrite Nat.Div0.mod_add. reflexivity. Qed.
Lemma V : viable d r. Proof. exact (lin3ex6u_c_i37_row.rect_viable d W xs _ _ R). Qed.
Lemma Mk : lin3e695_turn.markedFrom d r x. Proof. exact (lin3i37_row.marked_age d r x i (proj1 V) Co El Age). Qed.
Lemma x9 : (9<=x)%nat. Proof. unfold thirdDate. lia. Qed.
Lemma Mk1 : lin3e695_turn.markedFrom d r (S x). Proof. exact (lin3xf4_cut.marked_even d r x even_x Mk). Qed.
Lemma P4 : (dP d mod 4=0)%nat. Proof. rewrite Ep. apply lin3i43_rows.pl_mod. Qed.
Lemma Rs y : (dlam d*y+dkap d) mod 4=3. Proof. rewrite El,Ek. exact (lin3e735_plain.tier_residue k i K y). Qed.
Lemma Pl : lin3e725_tag.plainRow d r. Proof. exact (conj V (conj P4 Rs)). Qed.
Lemma u2 : (2<=S x)%nat. Proof. unfold thirdDate. lia. Qed.
Lemma fits1 : pricesFit d r (S x) (S x/2)%nat.
Proof.
 pose proof (Nat.Div0.mul_div_le x 2) as Hx. rewrite (lin3xf4_cut.half_even x even_x). apply lin3e725_tag.tags_before;[exact Pl|pose proof x9;lia|]. intros j Hj.
 refine (Z.le_trans _ _ _ _ Cap). change (rowPrice d r x) with (valueAt d r x (x/2)).
 exact (lin3e573_order.mark_order d r x j x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)).
Qed.
Lemma posM : valueAt d r (S m-1) 0<=APz (dP d). Proof. replace (S m-1)%nat with m by lia. exact Zero. Qed.
Lemma fund a : (a<x)%nat -> lin3e570_row.rowFund d r a.
Proof.
 intro Ha. apply (lin3ex6u_c_h50_bridge.rect_fund d W xs _ _ R a);unfold thirdDate in Ha;[clear - Ha;lia|].
 apply (Nat.le_trans _ ((1+(5+2*h)*2)/2));[apply Nat.Div0.div_le_mono;clear - Ha;lia|]. rewrite Nat.div_add by discriminate. clear. change (1/2)%nat with 0%nat. lia.
Qed.
Lemma early a : (1<=a<x)%nat -> lin3e722_price.earlyPrice (dP d) (rowPrice d r a).
Proof.
 intro Ha. destruct (lin3e570_block.price_bounds _ _ _ (fund a ltac:(clear - Ha;lia))) as [L0 U0].
 split;[exact L0|]. split;[pose proof Mny as M;clear - M U0;lia|].
 exact (lin3e725_tag.plain_digit d r a (a/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le a 2);clear - Ha H;lia)).
Qed.
Lemma lam2 : 2<=dlam d. Proof. rewrite El. apply lin3e40_w4.lamT_ge. Qed.
Lemma sizeA : lin3e42_fast.RegA P. Proof. exact (proj1 (proj2 R)). Qed.
Lemma price0 : 0<=rowPrice d r x.
Proof. exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r x (x/2) V ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))). Qed.
Lemma good_paid (j:nat) : (j<=h)%nat -> lin3e583_block.routePaid d r j.
Proof. intro Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W xs _ _ R j);clear - Hj;lia. Qed.
Lemma t_local : thirdDate h=lin3e566_core.localDate (S h). Proof. exact (lin3e768_prior.date_three h). Qed.
Lemma ready_room : (forall j,(j<=h)%nat -> lin3e566_stream.rowReady d r j) /\ 0<=lin3e230_cost.thirdGap (dP d) (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h)).
Proof.
 destruct (extend_route d r h sizeA (good_paid h (le_n _)) ltac:(intros j Hj;apply fund;rewrite <-t_local in Hj;clear - Hj;lia) ltac:(rewrite <-t_local;exact price0)) as (A & B).
 rewrite <-t_local in B. split;[|exact B].
 intros j Hj. destruct (Nat.eq_dec j h) as [->|N];[exact A|]. exact (lin3e583_block.route_ready d r j sizeA (good_paid j Hj) (good_paid (S j) ltac:(clear - Hj N;lia))).
Qed.
Lemma sent_up : lin3e525_tick.further P (rowPrice d r x) (lin3e570_slots.feeAt d r (thirdDate h)) (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h))=childClock d r h.
Proof. exact (sent_gen d r h lam2 (proj1 ready_room)). Qed.
Hypothesis Mid : lin3e774_residue.middle P (rowPrice d r x) -> lin3e774_land.good P (dh d) (lin3e774_residue.startT P (rowPrice d r x)).
(* THE WORD ABOVE TAKES THE VISIT: childReady at the hit value, from the row's own test *)
Local Notation bT := (rowPrice d r (S (thirdDate h))).
Local Notation cT := (rowPrice d r (S (S (thirdDate h)))).
Local Notation NN := (2*S (dP d)+2)%nat.
Lemma base_r : lin3h32_line.massG d W 1 r.
Proof. pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 R)))))) as B. specialize (B 0%nat (Nat.le_0_l _)). change (Z.of_nat 0) with 0 in B. rewrite Z.pow_0_r in B. exact B. Qed.
Lemma mass_u u a : (a<=u)%nat -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) u a) (valueAt d r u a).
Proof.
 intro A. pose proof (lin3i43_cut.mass_at d r u a (proj1 R) A) as V. pose proof base_r as B. unfold lin3h32_line.massG in *. rewrite Z.mul_1_l in B. rewrite B in V. exact V.
Qed.
Lemma half_b : ((S (thirdDate h))/2=5+2*h)%nat. Proof. unfold thirdDate. symmetry. apply (Nat.div_unique _ 2 _ 0);lia. Qed.
Lemma half_c : ((S (S (thirdDate h)))/2=5+2*h)%nat. Proof. unfold thirdDate. symmetry. apply (Nat.div_unique _ 2 _ 1);lia. Qed.
Lemma mass_b : lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) bT.
Proof. change bT with (valueAt d r (S (thirdDate h)) (S (thirdDate h)/2)). rewrite half_b. replace (S (thirdDate h)) with (10+4*h)%nat by (unfold thirdDate;lia). apply mass_u. lia. Qed.
Lemma mass_c : lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) cT.
Proof. change cT with (valueAt d r (S (S (thirdDate h))) (S (S (thirdDate h))/2)). rewrite half_c. replace (S (S (thirdDate h))) with (S (10+4*h))%nat by (unfold thirdDate;lia). apply mass_u. lia. Qed.
Lemma early_cap a : (1<=a<x)%nat -> 0<=rowPrice d r a /\ 4*rowPrice d r a<=4^Z.of_nat P /\ rowPrice d r a<=rowPrice d r x.
Proof.
 intro Ha. destruct (lin3e570_block.price_bounds _ _ _ (fund a ltac:(clear - Ha;lia))) as [L0 U0]. split;[exact L0|]. split;[pose proof Mny as M;clear - M U0;lia|].
 change (valueAt d r a (a/2)<=valueAt d r x (x/2)). apply (lin3e573_order.mark_order d r a (a/2) x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))));[apply Nat.Div0.div_le_upper_bound;lia|apply Nat.Div0.div_le_upper_bound;lia|lia|apply Nat.Div0.div_le_mono;lia].
Qed.
Lemma hit_here : lin3e229_hit.hitValue P (rowPrice d r x) (Z.of_N (lin3e570_slots.feeAt d r (thirdDate h)))=lin3e229_hit.hitY P bT cT (rowPrice d r x) /\
 4*Z.of_nat NN+8<=lin3e229_hit.hitY P bT cT (rowPrice d r x) /\ 8*lin3e229_hit.hitY P bT cT (rowPrice d r x)+8<=23*4^Z.of_nat NN.
Proof.
 destruct (early_cap (S (thirdDate h)) ltac:(clear;lia)) as (B0 & B1 & B2). destruct (early_cap (S (S (thirdDate h))) ltac:(clear;lia)) as (C0 & C1 & _).
 split.
 - unfold lin3e570_slots.feeAt. rewrite (lin3e271_full.train_price d _ _ (proj1 R) B0 C0). exact (lin3e229_hit.hit_closed _ _ _ _ (proj1 sizeA)).
 - apply (lin3x93_route.hit_band23 P bT cT (rowPrice d r x) (proj1 sizeA) B0 B1 C0 C1 B2).
   pose proof C11 as C. pose proof (Z.pow_le_mono_r 4 2 (Z.of_nat P) ltac:(lia) ltac:(pose proof (proj1 (proj2 (proj2 R)));lia)) as Q8. change (4^2) with 16 in Q8.
   revert C Q8. generalize (rowPrice d r x) (4^Z.of_nat P). intros p A C Q8. pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) C). pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) Q8). lia.
Qed.
(* from a test up to 23/8 (rows two and three) *)
Theorem rdy_room : (0<=lin3e229_hit.hitY P bT cT (rowPrice d r x) -> 8*lin3e229_hit.hitY P bT cT (rowPrice d r x)+8<=23*4^Z.of_nat NN -> lin3e582_route.childReady NN (lin3e229_hit.hitY P bT cT (rowPrice d r x))) ->
 lin3e769_ready.slotReady P (rowPrice d r x) (lin3e570_slots.feeAt d r (thirdDate h)).
Proof. intro H. destruct hit_here as (E & A & B). unfold lin3e769_ready.slotReady. rewrite E. apply H;[lia|exact B]. Qed.
(* any row: the rectangle's own test, up to 5/2, i.e. price < 5 4^P *)
Theorem rdy_five : rowPrice d r x<5*4^Z.of_nat P -> lin3e769_ready.slotReady P (rowPrice d r x) (lin3e570_slots.feeAt d r (thirdDate h)).
Proof.
 intro H5. destruct hit_here as (E & A & _). unfold lin3e769_ready.slotReady. rewrite E. assert (Y0:0<=lin3e229_hit.hitY P bT cT (rowPrice d r x)) by lia.
 destruct (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 R)))))) (10+4*h)%nat (5+2*h)%nat bT cT (rowPrice d r x) ltac:(lia) mass_b mass_c Y0) as (a & j & t & W0).
 intros q rho g Eq Two Rho G Psi. refine (lin3e580_sound.all_sound q _ rho g _ a j t Eq Two Rho G Psi Y0 _ W0).
 destruct (early_cap (S (thirdDate h)) ltac:(clear;lia)) as (B0 & _ & B2). destruct (early_cap (S (S (thirdDate h))) ltac:(clear;lia)) as (C0 & _ & _).
 unfold lin3e229_hit.hitY. replace (Z.of_nat NN) with (Z.of_nat P+Z.of_nat P+4) by lia. rewrite !Z.pow_add_r by lia. change (4^4) with 256. pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as A0.
 pose proof price0 as P0. revert H5 B0 B2 A0 C0 P0. generalize (rowPrice d r x) bT cT (4^Z.of_nat P). intros p b c X0. intros H5 B0 B2 A0 C0 P0.
 pose proof (Z.mul_le_mono_nonneg_l (32+128*(p-b)) (640*X0-96) X0 A0 ltac:(lia)) as M. lia.
Qed.
Hypothesis Rdy : lin3e769_ready.slotReady P (rowPrice d r x) (lin3e570_slots.feeAt d r (thirdDate h)).
Lemma band : lin3e774_inside.trainPrice d (rowPrice d r x).
Proof.
 split;[exact price0|]. split;[|exact Mid]. unfold lin3e772_index.chargeAt,lin3e774_residue.scale. pose proof C11 as C. pose proof (lin3w11_rows.size_pow _ (proj1 (lin3e38_lvl.regPL k (S i) ltac:(lia)))) as Sz. rewrite <-Ep in Sz. clear - C Sz. lia.
Qed.
Theorem pass_x : lin3yb1_carry.passOnce d r x h.
Proof.
 pose proof ready_room as (_ & Rm). exists (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h)).
 split.
 - rewrite <-(lin3i49_form.ret_cut d r h 3 ltac:(lia)). pose proof (lin3e768_prior.phase_three d r x) as Pt.
   assert (Tx:lin3e565_tail.thirdLength x=h) by (unfold lin3e565_tail.thirdLength,thirdDate;symmetry;apply (Nat.div_unique _ _ _ 3);lia).
   cbv zeta in Pt. rewrite Tx in Pt. exact (Pt eq_refl).
 - split;[exact band|]. split;[exact Low|]. split;[exact Rdy|]. split;[exact Rm|exact sent_up].
Qed.
Lemma slot_x : botOKG P (FE,3%nat) (lin3yb1_carry.bareOf d r x h).
Proof.
 unfold lin3yb1_carry.bareOf,lin3f34_rows.extraFields. cbn [lin3i42_link.botOKG]. split;[|exact Logic.I].
 destruct (extend_route d r h sizeA (good_paid h (le_n _)) ltac:(intros j Hj;apply fund;rewrite <-t_local in Hj;clear - Hj;lia) ltac:(rewrite <-t_local;exact price0)) as (_ & _).
 unfold lin3e768_pass.backGap. change 2%N with (Z.to_N 2).
 assert (Y3:rowPrice d r x mod 4=3) by exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
 rewrite <-Z2N.inj_sub by lia. apply lin3x93_wide.rich_taggedW.
 exact (lin3x93_wide.wide_bandW (dP d) _ _ _ sizeA P4 (early (S (thirdDate h)) ltac:(clear;lia)) (early (S (S (thirdDate h))) ltac:(clear;lia)) (conj price0 (conj C11 Y3))).
Qed.
Theorem bare_free mg fr : 1<=mg<=mg -> lin3xs6_z_x12_guard.freeG mg d r (S x) (S m) (lin3yb1_carry.bareOf d r x h) (fr,3%nat) (FE,3%nat).
Proof.
 intros Mg lo hi Lo Hi.
 assert (A:lin3xs6_z_f10_guard.rOK mg /\ lin3xs6_z_f10_guard.rOK (mg+1)) by (unfold lin3xs6_z_f10_guard.rOK;clear - Mg;lia).
 assert (UM:(S x<S m)%nat) by (clear - J;lia).
 split.
 - apply (lin3xs6_z_w10_size.mg_free 1 mg);[exact (proj1 A)|exact (proj2 A)|first [assumption|lia]|]. destruct (lin3xs6_z_i43_rows.rOKn 1 ltac:(lia)) as (R0 & R1).
   eapply (lin3yb7_cut.cut_guard_lean d r i (S x) (S m) jT);first [exact V|exact P4|exact Rs|exact El|exact Ra|exact Lu|exact Mk1|exact Tl|exact fits1|exact u2|exact UM|exact posM|exact Tw|exact K|exact I|exact Ep|exact R0|exact R1|exact slot_x|(clear -Lo;lia)|idtac].
   + exact (lin3yb7_ready.date_lean d r k i (S x) K I Ep El Ek Pl Ra (lin3yb7_ready.date_up k i x (S x) (le_S _ _ (le_n _)) Ub)).
   + clear - Hi. lia.
 - unfold rowFrontG. destruct (S m-S x)%nat as [|t] eqn:Et;[clear - Et UM;lia|]. reflexivity.
Qed.
Theorem row_carries mm : (S x<mm)%nat -> lin3yb1_carry.carryEnd d r h (S x) mm (lin3yb1_carry.bareOf d r x h) /\ lin3yb1_again.keepRow d r (S x) mm.
Proof.
 intro Hm. destruct (lin3i37_row.turn_atoms d r (S x) i V Ra El Lu Mk1 Tl) as (Fi & Fo & Du1 & _).
 split.
 - apply (lin3yb1_carry.carry_end d r i mm h);[intros a Ha;apply fund;clear - Ha;lia|exact V|exact El|exact Ra|exact Lu|exact (lin3i37_row.durable_marked d r x (proj1 V) (proj1 Lu) Mk)|exact Du1|exact Hm|exact pass_x|exact Tl|exact Fi|exact Fo|exact Mk].
 - split;[exact Hm|]. split;[exact V|]. split;[exact Ra|]. split;[exact Lu|].
   exact (lin3e716_iter.keep_later d r (S x) _ i V El Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) Fi Fo Mk1).
Qed.
End Two.
