(* 40 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import d31_to_e16_pi e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third e221_to_e613_wide e224_to_e483_uniform
 e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range
 e267_to_e581_range e279_to_h90_tick e27_to_e28_merge e290_to_e549_weight e305_to_e311_small e305_to_e568_ratio e30_to_e40_chk e313_to_e593_input
 e343_to_e695_law e372_to_e595_return e38_to_e579_speed e39_to_w08_pow e409_to_h50_bridge e424_to_e581_prices e426_to_f44_endv e437_to_e566_core
 e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e522_to_e566_weight e527_to_e595_birth e536_to_e564_small e537_to_e575_mod e544_to_h24_row
 e547_to_h17_limit e549_to_i12_two e554_to_e698_cut e557_to_e557_band e558_to_h89_step e565_to_exv_law e569_to_e597_land e570_to_e617_path
 e573_to_e579_late e580_to_e581_gate e583_to_e619_place e585_to_e684_depth e589_to_e622_adj e598_to_e622_money e599_to_e688_lift e630_to_e674_lift
 e74_to_e196_spill e83_to_e89_tokj e92_to_e509_factor m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e586_seed.
Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e572_step lin3e565_seed lin3e565_tail lin3e267_class lin3e41_fin lin3e566_law lin3e572_real
 lin3e572_depth lin3e579_capital lin3e578_four lin3e573_guard lin3e568_cut lin3e550_first lin3e576_lower lin3e437_six lin3e554_source lin3e586_orbit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma third_total k x y :
 60<=k -> firstPrice k x -> firstThird k x y -> cash (thirdData k x)=thirdBase k.
Proof.
 intros K X Y. assert (H:0<thirdLength x) by (pose proof (proj1 (proj2 Y));lia).
 change (vL (lamT 2) (kapT k 2) (nextBase (secondD k) (initialUpper k))=thirdBase k).
 rewrite (lin3e597_fund.start_regular k x ltac:(lia) X),<-(lin3e597_mass.formula_regular k x 0 ltac:(lia) X H), (lin3e597_mass.mass_regular k x 0 ltac:(lia) X H).
 unfold thirdPrice. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
Lemma first_rep k x y :
 60<=k -> firstPrice k x -> firstThird k x y ->
 represents (firstAccount k) (fourthData k y).
Proof.
 intros K X Y. unfold represents. cbv beta iota zeta delta [sizeR scaleR offsetR totalR firstAccount fourthData desc d5K descriptor dP dlam dkap]. do 3 (split;[reflexivity|]).
 pose proof (lin3e597_link.regular_third_link k x y (nextHeight k+3) ltac:(lia) X (lin3e597_cut.below_length _ _ _ Y) (le_n _)) as T.
 assert (U:1<=limit (fourthData k y)).
 { change (1<=thirdLength y). pose proof (proj1 (third_interval k x y K X Y)).
   pose proof (proj2 (third_tail y ltac:(lia))) as B. unfold thirdDate in B. lia. }
 pose proof (linked_cash _ _ _ T U) as E. rewrite (third_total k x y K X Y) in E.
 cbv beta iota zeta delta [thirdData fourthData desc dP dlam d4K] in E. exact (eq_sym E).
Qed.
End lin3e586_seed.

Module lin3e588_local.
Import lin3e572_depth lin3e579_capital lin3e573_guard lin3e568_cut lin3e550_first lin3e584_plan lin3e585_age lin3e585_schedule lin3e586_orbit
 lin3e586_seed lin3e588_cost.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma join_ready k y D q z :
 entryDigits k y D q z -> represents (accountAt k z) (planned k y D q z) ->
 ready k z.
Proof.
 intros [C A] H. split;[exact C|]. split;[exact (at_entry k y D q z A)|].
 unfold represents in H. cbv beta iota zeta delta [desc base planned cash] in H. exact H.
Qed.
Lemma ready_root k x y :
 60<=k -> firstPrice k x -> firstThird k x y -> ready k 0.
Proof.
 intros K X Y.
 apply (join_ready k y 0 0 0 (first_entry k x y 0 0 (nextHeight k+3) K X Y (le_n _))).
 rewrite initial_plan. exact (first_rep k x y K X Y).
Qed.
End lin3e588_local.

Module lin3e588_step.
Import lin3e573_order lin3e565_seed lin3e565_tail lin3e572_depth lin3e583_link lin3e583_depth lin3e584_row lin3e584_plan lin3e584_space lin3e584_cash
 lin3e584_test lin3e584_pass lin3e585_origin lin3e585_guard lin3e586_orbit lin3e588_cost.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma covered_link k I z h :
 60<=k -> 9<=h -> ready k z -> billFor k I z h ->
 beforeAlignment k z (thirdLength h) ->
 routeLink I (rowAt k z h) (rowAt k (S z) (thirdLength h)).
Proof.
 intros K H [C [A L]] [Z0 [J Q]] F.
 destruct (profile_ok k z K Z0) as [D R].
 destruct (depth_spacing k z K Z0) as (S0 & W & _).
 pose proof (proj1 (cost_exact k z h K Z0 L) Q) as [B Y].
 pose proof (proj1 (third_tail h H)) as V.
 assert (G:priceRange (profile k z) (amount k z) (thirdLength h)).
 { split;[exact B|]. eapply Z.le_trans;[|exact Y].
   apply row_order;[exact D|exact (proj1 C)|unfold thirdDate,maxAge in *;lia]. }
 apply numeric_link. split;[exact (profile_next _ _)|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact D|]. split;[exact R|]. split;[exact (proj1 C)|].
 split;[exact (conj S0 (conj W (conj V J)))|].
 exact (proj2 (tests_exact k z _ K Z0 C)
    (proj2 (remaining_iff k z _ K Z0 C A) (conj G F))).
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
Theorem advance_ready k I z h m :
 ready k z -> routeLink I (rowAt k z h) (rowAt k (S z) m) -> 0<m ->
 ready k (S z).
Proof.
 intros [C [A B]] R H.
 assert (U:1<=limit (rowAt k (S z) m)) by exact H.
 split.
 - apply (take_credit k 0 0 0 (S z)).
   + exact (route_positive _ _ _ R U (proj1 C)).
   + exact (route_aligned _ _ _ (rowIndex (S z)) R U eq_refl).
 - split;[|exact (advance_rep (accountAt k z) (rowAt k z h) (rowAt k (S z) m) I B R U)].
   exact (next_cash (rowIndex z) _ _ _ R U eq_refl A).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
End lin3e588_step.

Module lin3e595_depth.
Import Individual62 lin3e41_tow lin3e288_class lin3e255_tick lin3e259_index lin3e505_pay lin3e546_gate lin3e38_fin lin3e223_place lin3e550_scale
 lin3e550_first lin3e514_deficit lin3e437_six lin3e554_source lin3e532_entry lin3e476_step lin3e221_loop lin3e559_bill lin3e559_entry lin3e560_gap
 lin3e366_train lin3e230_fire lin3e521_scale lin3e565_seed lin3e42_fast lin3e570_row lin3e572_start lin3e572_depth lin3e513_gap lin3e572_real
 lin3e572_frame lin3e578_start lin3e583_chain lin3e583_depth lin3e507_seq lin3e557_band lin3e595_range lin3e512_range lin3e233_train lin3e373_return
 lin3e536_flow lin3e595_route lin3e595_handoff lin3e583_frame.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e551_call.onCall lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e554_guard.upperValue
 lin3e555_age.ageValue Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N
 Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma regular_narrow k d v :
 6<=k -> rootLimit k (2*d+3) -> strongPrice (jump_at k) v ->
 narrowSeed (upstairs k) (lin3e513_gap.rest k d v).
Proof.
 intros K U P.
 assert (H:S (upstairs k)+2<=jump_at k) by
    (unfold jump_at,jumpSize,sizeD,z3,upstairs,third;lia).
 assert (L:6<=k) by lia.
 destruct (actual_range k (2*d) d (2*d+3) L ltac:(lia) U
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as [A B].
 pose proof (at_four k d L U) as R.
 destruct (proj1 (regular_lands k d K R)) as [M [N _]].
 destruct R as (_ & [F _] & T & _).
 pose proof (max_width _ (root_ok k 0 0 0 ltac:(lia))) as W.
 change (4*M2K k<=4^Z.of_nat (upperP k))%Z in W.
 unfold lin3h17_e513_gap.rest,lin3h16_e513_gap.saved. rewrite lock_value.
 exact (proj2 (narrow_return (upperP k) (jump_at k) v
    (exitPay k (2*d) d) (exitPay k (2*d+1) (S d)) (payout k d) (fee k d)
    (regA_PL k 1 ltac:(lia)) (start_spacing k) H P A ltac:(lia) F ltac:(lia) M N)).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_exit.exitR
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
Lemma regular_origin n i src j x :
 let k:=level n in 6<=k -> firstPrice k x -> strongPrice (jump_at k) (firstToken k j) -> atHandoff n i src j ->
 routeFrom (secondData k x) i (firstSeed k j).
Proof.
 intros k K X B C. split;[exact (regular_narrow k 2 _ K (safe_small k 7 ltac:(lia) ltac:(lia)) B)|].
 change (routeCovered (dP (secondD k)) (rowIn (secondD k) (initialUpper k)) i x 0 false (jump_at k)
   (singleton (dP (secondD k)) (firstSeed k j))).
 rewrite input_second,size_second,seed_second. exact (regular_cover n i src j x K X C).
Qed.
Lemma regular_real n i src j x depth y u :
 let k:=level n in 6<=k -> firstPrice k x -> atHandoff n i src j ->
 routeProjects depth (secondData k x) (firstSeed k j) y u ->
 forall q b e t,q<=limit y -> routeDepth y u q b e t -> e+3<=i ->
 wideStage n i src (Nat.iter depth thirdDate q) b e depth t.
Proof.
 intros k K X C P q b e t L A Cap.
 destruct (P q b e t L A) as (H & w & W & V).
 destruct (regular_route n i src j x _ b e w K X C H Cap (route_second_path k x _ j b e w W))
    as (z & c & D & E & Y).
 change (List.tl z=w) in E. exists z,c. split;[exact D|]. rewrite E. exact (conj V Y).
Qed.
Theorem regular_depth n i src :
 let k:=level n in 6<=k -> entryAt n i src ->
 exists j x,atHandoff n i src j /\ firstPrice k x /\
   routeFrom (secondData k x) i (firstSeed k j) /\
   (forall rows depth,rows 0=secondData k x ->
     (forall l,l<depth -> routeLink i (rows l) (rows (S l))) ->
     exists u,routeFrom (rows depth) i u /\
       forall q b e t,q<=limit (rows depth) -> routeDepth (rows depth) u q b e t -> e+3<=i ->
         wideStage n i src (Nat.iter depth thirdDate q) b e depth t).
Proof.
 intros k K A. destruct (regular_handoff n i src K A) as (j & B & C & _).
 destruct (first_price k ltac:(lia)) as (x & X & _).
 exists j,x. split;[exact C|]. split;[exact X|].
 pose proof (regular_origin n i src j x K X B C) as H.
 split;[exact H|]. intros rows depth E L.
 fold k in H. rewrite <-E in H.
 destruct (route_projection i rows depth _ L H) as (u & U & P).
 rewrite E in P. exists u. split;[exact U|].
 exact (regular_real n i src j x depth (rows depth) u K X C P).
Qed.
End Far.
End lin3e595_depth.

Module lin3e641_cost.
Import lin3e27_geo lin3e302_pure lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e20_zone lin3e305_poly lin3e305_room lin3e305_transfer lin3e566_weight.
Local Open Scope Z_scope.
Local Opaque factor lamT kapT row_scale lam3 childWeight.
Lemma child_coefficient l : 2<=l -> l^7*muL l<=lamNext l^2.
Proof.
 intro L. assert (H:l<=muL l) by (unfold muL;lia).
 unfold lamNext.
 replace (l^7*muL l) with (l^4*muL l*l^3) by ring.
 replace (((l*muL l)^2)^2) with (l^4*muL l*muL l^3) by ring.
 apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg|]|apply Z.pow_le_mono_l];lia.
Qed.
Local Transparent childWeight row_scale.
Lemma price_coefficient k i V :
 0<=V ->
 childWeight (PL k (S i)) (lamT i) V * row_scale k i <=
 2^14*lamNext (lamT i)^3*V * row_scale k (S i).
Proof.
 intro B. set (P:=PL k (S i)). set (l:=lamT i).
 change (factor P l*(muL l*(l^3*V))*(l*4^Z.of_nat P)<=
   2^14*lamNext l^3*V*(lamNext l*4^Z.of_nat (Pnx P))).
 pose proof (lamT_ge i) as H. fold l in H. pose proof (lamNext_ge l H).
 assert (M:0<=muL l) by (unfold muL;lia).
 rewrite quartic_size. set (x:=4^Z.of_nat P).
 assert (X:0<=x) by (unfold x;apply Z.pow_nonneg;lia).
 eapply Z.le_trans.
 - apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_r.
   + repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia.
   + exact (factor_bound P l H).
 - fold x. transitivity ((2^30*x^4*lamNext l^2*V)*(l^7*muL l)).
   + apply Z.eq_le_incl. ring.
   + transitivity ((2^30*x^4*lamNext l^2*V)*lamNext l^2).
     * apply Z.mul_le_mono_nonneg_l;[repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;(clear - B H M l;lia)|].
       exact (child_coefficient l H).
     * apply Z.eq_le_incl. ring.
Qed.
Local Opaque childWeight row_scale.
Lemma price_transfer k i V F j :
 let l:=lamT i in let p:=PL k (S i) in
 0<=V -> 0<=F -> 0<=j ->
 2^(F+14+4*(j+3))*l^(4*j+12)*V<=row_scale k i ->
 2^F*lamT (S i)^j*childWeight p l V<=row_scale k (S i).
Proof.
 intros l p B G J W. pose proof (lamT_ge i) as L. fold l in L.
 pose proof (lamNext_ge l L) as N.
 change (2^F*lamNext l^j*childWeight p l V<=row_scale k (S i)).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ (scale_pos k i))).
 rewrite <-Z.mul_assoc. eapply Z.le_trans.
 - apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia|exact (price_coefficient k i V B)].
 - rewrite !Z.mul_assoc,(Z.mul_comm (row_scale k (S i))).
   apply Z.mul_le_mono_nonneg_r;[pose proof (scale_pos k (S i));lia|].
   eapply Z.le_trans;[|exact W]. apply Z.mul_le_mono_nonneg_r;[exact B|].
   rewrite (Z.pow_add_r 2 (F+14)),(Z.pow_add_r 2 F) by lia.
   fold l. replace (2^F*lamNext l^j*2^14*lamNext l^3) with
     (2^F*2^14*(lamNext l^j*lamNext l^3)) by ring.
   rewrite <-(Z.pow_add_r (lamNext l) j 3) by lia. rewrite <-(Z.mul_assoc (2^F*2^14) (2^(4*(j+3)))).
   apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia|].
   replace (4*j+12) with (4*(j+3)) by ring. rewrite <-Z.pow_mul_l,Z.pow_mul_r by (clear - J;lia).
   apply Z.pow_le_mono_l. split;[lia|].
   unfold lamNext. replace ((2*l)^4) with ((l*(4*l))^2) by ring.
   apply Z.pow_le_mono_l;unfold muL;nia.
Qed.
End lin3e641_cost.

Module lin3e641_rate.
Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e304_many lin3e305_room lin3e566_weight lin3e555_order lin3e598_upper lin3e641_seed
 lin3e641_cost.
Local Open Scope Z_scope.
Local Opaque lin3e302_pure.factor lamNext lamT kapT row_scale lin3e549_second.basePrice lin3e547_product.startMass lam3 childWeight
 lin3e566_law.thirdBase.
Lemma covers_child k i V a W :
 covers k i V (bound_age (S a)) ->
 0<W<=childWeight (PL k (S i)) (lamT i) V ->
 covers k (S i) W (bound_age a).
Proof.
 intros [B H] [P U]. split;[exact P|].
 set (j:=Z.of_nat (bound_age a)).
 assert (J:9<=j) by (unfold j;destruct a;cbn [bound_age];lia).
 pose proof (lamT_ge (S i)) as L.
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;
   [apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia|exact U]|].
 refine (price_transfer k i V (2*j+16) j ltac:(lia) ltac:(lia) ltac:(lia) _).
 replace (Z.of_nat (bound_age (S a))) with (4*j+12) in H by (unfold j;cbn [bound_age];lia).
 eapply Z.le_trans;[|exact H]. apply Z.mul_le_mono_nonneg_r;[lia|].
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;pose proof (lamT_ge i);lia|].
 apply Z.pow_le_mono_r;lia.
Qed.
Lemma covers_regular k i V a :
 covers k i V (bound_age (S a)) ->
 covers k (S i) (childWeight (PL k (S i)) (lamT i) V) (bound_age a).
Proof.
 intro H. apply (covers_child _ _ _ _ _ H). split;[apply child_positive;[apply lamT_ge|exact (proj1 H)]|lia].
Qed.
Lemma gain_cost l h : 2<=l ->
 16*gainAt l h (h/2)<=2^(2*Z.of_nat h+16)*l^Z.of_nat h.
Proof.
 intro L.
 unfold gainAt. set (u:=(h/2)%nat).
 assert (U:(u<=h)%nat) by (unfold u;apply Nat.div_le_upper_bound;lia).
 eapply Z.le_trans with (16*((4*l)^Z.of_nat u*l^Z.of_nat (h-u))).
 - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
   apply Z.pow_le_mono_l;unfold muL;lia.
 - rewrite Z.pow_mul_l, <-(Z.mul_assoc _ (l^Z.of_nat u)), <-Z.pow_add_r by lia.
   rewrite Z.mul_assoc.
   replace (Z.of_nat u+Z.of_nat (h-u)) with (Z.of_nat h) by lia.
   apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
   change (2^4*(2^2)^Z.of_nat u<=2^(2*Z.of_nat h+16)).
   rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Theorem covered_price k i V h j :
 (3<=k)%nat -> covers k i V h -> (j<=h)%nat ->
 gainAt (lamT i) j (j/2)*V<threshold k i.
Proof.
 intros K [B H] J. pose proof (lamT_ge i) as L.
 assert (Q:0<16) by lia. apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ Q)).
 eapply Z.le_lt_trans;[|exact (threshold_room k i K)].
 rewrite Z.mul_assoc. eapply Z.le_trans;[|exact H].
 apply Z.mul_le_mono_nonneg_r;[lia|].
 eapply Z.le_trans;[exact (gain_cost _ _ L)|].
 apply Z.mul_le_mono_nonneg;try apply Z.pow_nonneg;try apply Z.pow_le_mono_r;lia.
Qed.
End lin3e641_rate.

Module lin3e641_early.
Import Individual62 lin3e550_early lin3e566_law lin3e555_order lin3e639_limit lin3e641_seed lin3e641_rate lin3e549_gate lin3e597_cut lin3e565_tail
 lin3e565_seed lin3e550_first.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e302_pure.factor lin3e27_geo.lamNext lin3e39_inst.lamT lin3e39_inst.kapT lin3e305_room.row_scale lin3e549_second.basePrice
 lin3e547_product.startMass lin3e39_inst.lam3 thirdBase lin3e573_order.capital lin3e570_row.rowPrice lin3e566_weight.childWeight.
Lemma third_credit6 k a : k=a+6 ->
 covers k 2 (thirdBase k) (bound_age (S a)).
Proof. intro E. exact (covers_regular k 1 _ (S a) (covers_level6 k a E)). Qed.
Local Open Scope Z_scope.
Lemma to_price l V t h j :
 2<=l -> (j<=h)%nat -> gainAt l h j*V<t -> priceTest l t (l^Z.of_nat h*V) j.
Proof.
 intros L J H. unfold priceTest. unfold gainAt in H.
 apply (proj1 (Z.mul_lt_mono_pos_l _ _ _ (Z.pow_pos_nonneg l (Z.of_nat j) ltac:(lia) ltac:(lia)))) in H.
 replace (l^Z.of_nat h) with (l^Z.of_nat j*l^Z.of_nat (h-j)).
 - eapply Z.le_lt_trans;[|exact H]. apply Z.eq_le_incl. ring.
 - rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Local Open Scope nat_scope.
Lemma early_limit6 k a x : k=a+6 -> firstPrice k x ->
 S (bound_age (S (S a)))<=x.
Proof.
 intros E X. apply (proj1 (X (bound_age (S (S a))))). apply safe_second;[lia|].
 pose proof (scale_level k ltac:(lia)) as H.
 rewrite E,Nat2Z.inj_add,Z.pow_add_r in H by lia.
 pose proof (bound_exact (S (S a))) as B.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in B by lia.
 rewrite E. pose proof (start_rate6 a). lia.
Qed.
Lemma early_limit k a x : k=a+7 -> firstPrice k x ->
 S (bound_age (S (S (S a))))<=x.
Proof. intros E X. exact (early_limit6 k (S a) x ltac:(lia) X). Qed.
Lemma room_next x a : S (bound_age (S a))<=x -> S (bound_age a)<=thirdLength x.
Proof.
 cbn [bound_age]. intro H. pose proof (third_tail x ltac:(lia)). unfold thirdDate in *. lia.
Qed.
Theorem third_room6 k a x y :
 k=a+6 -> firstPrice k x -> thirdLimit k x y ->
 S (bound_age (S a))<=thirdLength x /\ S (bound_age a)<=thirdLength y.
Proof.
 intros E X (_ & _ & T).
 pose proof (room_next x _ (early_limit6 k a x E X)) as U.
 split;[exact U|]. apply room_next.
 apply (proj1 (T _ U)).
 exact (to_price _ _ _ (bound_age (S a)) (bound_age (S a)/2) third_growth ltac:(apply Nat.div_le_upper_bound;lia)
   (covered_price k 2 _ _ _ ltac:(lia) (third_credit6 k a E) (le_n _))).
Qed.
Theorem third_room k a x y :
 k=a+7 -> firstPrice k x -> thirdLimit k x y ->
 S (bound_age (S (S a)))<=thirdLength x /\ S (bound_age (S a))<=thirdLength y.
Proof. intros E X Y. exact (third_room6 k (S a) x y ltac:(lia) X Y). Qed.
End lin3e641_early.

Module lin3e598_cash.
Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e572_step lin3e565_seed lin3e565_tail lin3e267_class lin3e566_law lin3e572_real lin3e572_depth
 lin3e579_capital lin3e578_four lin3e573_guard lin3e550_first lin3e586_orbit lin3e597_cut lin3e597_bound lin3e597_link lin3e597_fund lin3e597_mass
 lin3e550_early lin3e92_crossz lin3e83_law lin3e41_fin lin3e437_six lin3e554_source.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma regular_span k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y -> 9<=thirdLength y.
Proof.
 intros K X Y. pose proof (proj2 (lin3e641_early.third_room6 k (k-6) x y ltac:(lia) X Y)) as A.
 assert (B:9<=lin3e641_seed.bound_age (k-6)) by (destruct (k-6);cbn [lin3e641_seed.bound_age];lia). lia.
Qed.
Lemma total_four k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y -> cash (thirdData k x)=thirdBase k.
Proof.
 intros K X Y. assert (H:0<thirdLength x) by (pose proof (proj1 (proj2 Y));pose proof (proj1 Y);lia).
 change (vL (lamT 2) (kapT k 2) (nextBase (secondD k) (initialUpper k))=thirdBase k).
 rewrite (start_regular k x ltac:(lia) X),<-(formula_regular k x 0 ltac:(lia) X H), (mass_regular k x 0 ltac:(lia) X H).
 unfold thirdPrice. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
Lemma fourth_account k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 represents (firstAccount k) (fourthData k y).
Proof.
 intros K X Y. unfold represents. cbv beta iota zeta delta [sizeR scaleR offsetR totalR firstAccount fourthData desc d5K descriptor dP dlam dkap]. do 3 (split;[reflexivity|]).
 pose proof (regular_third_link k x y (nextHeight k+3) K X Y (le_n _)) as T.
 assert (U:1<=limit (fourthData k y)).
 { change (1<=thirdLength y). pose proof (regular_span k x y K X Y). lia. }
 pose proof (linked_cash _ _ _ T U) as E. rewrite (total_four k x y K X Y) in E.
 cbv beta iota zeta delta [thirdData fourthData desc dP dlam d4K] in E. exact (eq_sym E).
Qed.
End lin3e598_cash.

Module lin3e598_fund.
Import lin3e39_inst lin3e41_tow lin3e573_order lin3e579_class lin3e570_row lin3e579_age lin3e573_scan lin3e42_fast lin3e565_tail lin3e579_late
 lin3e579_tower lin3e267_class lin3e38_lvl lin3e267_landing lin3e572_depth lin3e579_capital lin3e578_four lin3e573_guard lin3e568_cut lin3e550_first
 lin3e584_row lin3e584_plan lin3e586_gain lin3e586_orbit lin3e597_cut lin3e597_link lin3e598_band lin3e598_upper lin3e40_w4 lin3e568_lead
 lin3e598_cash lin3e588_cost lin3e588_part lin3e588_local lin3e591_child lin3e593_free.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma row_band a d r h p :
 LvD d -> dlo d=(9*Z.of_nat (dP d)+111)%Z -> dM d=ceiling (dP d) ->
 represents a (rowDataOf d r h p) -> fitsAccount a 0 -> (0<=totalR a)%Z ->
 priceRange d r 0 /\ (0<=capital d r)%Z.
Proof.
 intros D J M (P & L & C & E) F B. unfold fitsAccount in F.
 rewrite P,L,C,E in F. rewrite E in B.
 exact (conj (proj2 (scalar_prices d r 0 D J M) F) B).
Qed.
Lemma fourth_band k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 priceRange (profile k 0) (amount k 0) 0 /\ (0<=capital (profile k 0) (amount k 0))%Z.
Proof.
 intros K X Y. pose proof (fourth_account k x y K X Y) as A.
 rewrite <-(initial_plan k y 0 0) in A.
 assert (D:LvD (profile k 0)) by (rewrite profile_zero;apply fifth_ok;lia).
 exact (row_band _ (profile k 0) (amount k 0) (thirdLength y) (nextHeight k) D
   (profile_low k 0) eq_refl A (nine_block k K)
   (Z.lt_le_incl _ _ (child_positive (PL k 3) (lamT 2) _ (lamT_ge 2) (third_positive k K)))).
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Lemma first_aligned k x y :
 6<=k -> k+12<=96 -> firstPrice k x -> thirdLimit k x y ->
 forall u,u<=8 -> rowFund (profile k 0) (amount k 0) u.
Proof.
 intros K W X Y u U. destruct (fourth_band k x y K X Y) as [F B].
 pose proof (regular_third_link k x y (nextHeight k+3) K X Y (le_n _)) as T.
 assert (H:1<=limit (fourthData k y)) by
    (change (1<=thirdLength y);pose proof (regular_span k x y K X Y);lia).
 pose proof (cash_aligned _ _ _ 2 T H eq_refl ltac:(change (S (k+11)<=96);lia)) as A.
 rewrite <-(initial_plan k y 0 0) in A. cbv beta iota zeta delta [desc base planned] in A.
 assert (D:LvD (profile k 0)) by (rewrite profile_zero;apply fifth_ok;lia).
 assert (R:RegA (dP (profile k 0))) by exact (regA_PL k 4 ltac:(lia)).
 apply (fund_range _ _ 0 u D R B F U).
 apply (aligned_tests _ _ 0 u D eq_refl R B F U).
 assert (Q:compatible (profile k 0)).
 { rewrite profile_zero. exact (generated_class k 2 (rowClass 0) (k+11) 0 0 0 ltac:(lia) (bound5 k ltac:(lia))). }
 apply (proj2 (youngest _ (amount k 0) u D Q)).
 exact (age_grows _ _ 0 _ (Nat.le_0_l _) A).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Theorem first_funded k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 forall u,u<=8 -> rowFund (profile k 0) (amount k 0) u.
Proof.
 intros K X Y u U.
 destruct (le_dec (k+12) 96) as [S0|S0];[exact (first_aligned k x y K S0 X Y u U)|].
 assert (T:60<=k) by lia.
 assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x T X);lia).
 pose proof (ready_root k x y T X Z0) as D.
 set (J:=altitude k 1+3).
 assert (A:billFor k J 0 9) by
    exact (conj (Nat.le_0_l _) (conj (le_n _) (nine_prices k K))).
 pose proof (cert_part k x y J 0 9 T X Z0 D A (independent_tests k 9 0 (Nat.lt_0_succ 8))) as L.
 exact (part_funds k J 0 9 T ltac:(lia) D A L u ltac:(lia)).
Qed.
End lin3e598_fund.

Module lin3e599_bill.
Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e573_order lin3e570_row lin3e573_land lin3e42_fast lin3e577_embed lin3e565_tail lin3e267_class
 lin3e38_lvl lin3e270_range lin3e35_kap lin3e40_w3 lin3e41_fin lin3e572_real lin3e581_range lin3e579_capital lin3e583_link lin3e578_four
 lin3e573_guard lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e597_link lin3e598_band lin3e568_lead lin3e598_cash
 lin3e588_cost lin3e588_part lin3e588_local lin3e591_child lin3e593_free lin3e583_four lin3e582_route lin3e585_origin lin3e585_hit lin3e437_six
 lin3e516_order lin3e566_law lin3e554_source lin3e596_digit lin3e596_link lin3e596_reserve lin3e598_fund.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma digits_start k x :
 6<=k -> exactCash 0 (secondData k x).
Proof.
 intro K. unfold exactCash,cash,capital.
 change (odd_at 41 (15*vL (dlam (secondD k)) (dkap (secondD k)) (initialUpper k))).
 rewrite scale3_here,offset3_here. exact (initial_digit k 0 ltac:(lia)).
Qed.
Lemma digits_four k x y I :
 6<=k -> firstPrice k x -> thirdLimit k x y -> nextHeight k+3<=I ->
 exactCash 2 (fourthData k y).
Proof.
 intros K X Y C.
 pose proof (proj2 (reserve_prices k)).
 pose proof (regular_link k x I ltac:(lia) X ltac:(lia)) as L.
 pose proof (regular_third_link k x y I K X Y C) as T.
 assert (B:1<=thirdLength x) by (pose proof (proj1 (proj2 Y));pose proof (proj1 Y);lia).
 assert (U:1<=thirdLength y).
 { pose proof (regular_span k x y K X Y). lia. }
 refine (next_cash 1 _ _ _ (prior_link _ _ _ T) U eq_refl _).
 refine (next_cash 0 _ _ _ (prior_link _ _ _ (include_link _ _ _ L)) B _ (digits_start k x K)).
 change (dlam (secondD k)=lamT 1). rewrite scale3_here. exact lam3_T.
Qed.
Local Opaque Nat.add Nat.mul Nat.sub Z.add Z.mul Z.sub N.add N.mul N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR
 lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e83_law.pK lin3e223_place.upperP.
Lemma initial_route k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 initialBill (profile k 0) (amount k 0).
Proof.
 intros K X Y. set (d:=profile k 0). set (r:=amount k 0).
 assert (W:forall u,1<=u<=4 -> rowFund d r u) by
   (intros u H;exact (first_funded k x y K X Y u ltac:(lia))).
 destruct (le_dec 60 k) as [T|T].
 - assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x T X);lia).
   pose proof (ready_root k x y T X Z0) as D.
   assert (A:billFor k (altitude k 1+3) 0 9) by
    exact (conj (Nat.le_0_l _) (conj (le_n _) (nine_prices k K))).
   pose proof (cert_part k x y _ 0 9 T X Z0 D A (independent_tests k 9 0 (Nat.lt_0_succ 8))) as L.
   exact (part_charge k 0 T (Nat.le_0_l _) D (part_le k 0 5 9 ltac:(lia) L) W).
 - assert (D:LvD d) by (unfold d;rewrite profile_zero;apply fifth_ok;lia).
   assert (R:RegA (dP d)) by exact (regA_PL k 4 ltac:(lia)).
   pose proof (row_hit d r 1 R (proj2 (fourth_band k x y K X Y)) (fun h L=>W h ltac:(lia))) as Q.
   split;[exact W|]. split;[|exact (proj2 Q)].
   apply (accepted_route _ _ _ Q).
   set (i:=rowIndex 0). exists (childH k i),(childH k i),0.
   pose proof (digits_four k x y _ K X Y (le_n _)) as B. rewrite <-(initial_plan k y 0 0) in B.
   assert (J:2*S (childH k i)<=PbK k /\ childH k i<=PL k 2).
   { pose proof (P3_ka k ltac:(lia)). unfold i,childH,span,rowIndex,PbK,P0K,lK.
     pose proof (LpN_lin (k-1)). lia. }
   Local Opaque lin3e270_range.span lin3e584_row.profile.
Local Opaque lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e35_kap.P0K
 lin3e570_row.rowFund lin3e93_sweep.p4 lin3b1_jump.LpN Z.pow N.pow.
apply (precise_hit k i (rowClass 0) (span k i) 0 0 0 r 1 ltac:(lia)
    ltac:(unfold i,rowIndex;lia) (proj1 J) (proj2 J) D (W 2 ltac:(lia)) (W 3 ltac:(lia)) (proj1 Q) B).
   change (S (childH k i)<=64*1+185).
Local Transparent lin3e270_range.span lin3e584_row.profile.
unfold i,rowIndex,childH,span. lia.
Local Opaque lin3e270_range.span lin3e584_row.profile.
Qed.
Local Transparent Nat.add Nat.mul Nat.sub Z.add Z.mul Z.sub N.add N.mul N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR
 lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e83_law.pK lin3e223_place.upperP
 lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e35_kap.P0K
 lin3e570_row.rowFund lin3e93_sweep.p4 lin3b1_jump.LpN Z.pow N.pow.
End lin3e599_bill.

Module lin3e599_top.
Import lin3e41_tow lin3e570_row lin3e42_fast lin3e565_tail lin3e521_scale lin3e572_depth lin3e583_depth lin3e578_four lin3e573_guard lin3e550_first
 lin3e584_row lin3e584_plan lin3e597_cut lin3e598_cash lin3e583_four lin3e598_fund lin3e597_height lin3e598_path lin3e570_tune lin3e583_pass
 lin3e599_lift lin3e599_bill lin3e583_five lin3e572_start.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma pending_row d r n p I v :
 5<=dP d -> RegA (dP d) -> spacing (dP d) p ->
 rowFund d r 0 -> initialBill d r -> 4<n -> routeStart d r I n p v ->
 pendingReturn (rowDataOf d r n p) v 4 (dbHeight (dP d) p) (dvHeight (dP d) p).
Proof.
 intros U R S0 B F H [N _].
 destruct (row_contact d r p v R S0 B N) as (u & Y & A & Q).
 destruct (route_first d r p u U R S0 F Y Q) as (z & w & W & D & V & _).
 split;[exact H|]. exists z,w. split;[|exact V].
 exact (route_include _ _ _ _ _ _ _ _ _ _
    (row_join (dP d) (rowIn d r) 0 1 3 _ _ _ _ _ _ _ _ _ A W)).
Qed.
Theorem top_pending k x y I v :
 6<=k -> firstPrice k x -> thirdLimit k x y -> routeFrom (fourthData k y) I v ->
 pendingReturn (fourthData k y) v 4 (contactHeight k) (altitude k 1).
Proof.
 intros K X Y. rewrite <-(initial_plan k y 0 0).
 assert (R:RegA (dP (profile k 0))) by exact (regA_PL k 4 ltac:(lia)).
 exact (pending_row (profile k 0) (amount k 0) (thirdLength y) (nextHeight k) I v
    ltac:(pose proof (proj1 (proj1 R));lia) R (entry_spacing k K)
    (first_funded k x y K X Y 0 ltac:(lia)) (initial_route k x y K X Y)
    ltac:(pose proof (regular_span k x y K X Y);lia)).
Qed.
End lin3e599_top.

Module lin3e599_pending.
Import Individual62 lin3r_rules lin3e91_chain lin3e221_loop lin3e540_touch lin3e549_bounds lin3e550_first lin3e572_depth lin3e572_real lin3e577_embed
 lin3e583_link lin3e595_depth lin3e596_link lin3e596_reserve lin3e597_link lin3e597_cut lin3e584_plan lin3e597_frame lin3e597_height lin3e599_lift
 lin3e599_top lin3e559_entry lin3e595_route lin3e595_calls lin3e583_frame lin3e572_frame lin3e582_flow lin3e223_place.
Local Open Scope nat_scope.
Section Far. Context {ic:lin3e476_step.Far}.
Definition askDate := parentDate (parentDate 4).
Theorem pending_entry n I src :
 let k:=level n in fullEntry n I src ->
 exists j x,atHandoff n I src j /\ firstPrice k x /\
   pendingReturn (secondData k x) (firstSeed k j) askDate
     (contactHeight k) (altitude k 1).
Proof.
 intros k (N & _ & A & H). assert (K:6<=k) by (unfold k,level;lia).
 destruct (regular_depth n I src K A) as (j & x & J & X & R & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (proj2 (reserve_prices k)) as V. fold k in H.
 pose proof (prior_link _ _ _ (include_link _ _ _ (regular_link k x I ltac:(lia) X ltac:(lia)))) as L.
 pose proof (prior_link _ _ _ (regular_third_link k x y I K X Y H)) as M.
 destruct (pending_lift _ _ _ _ L R) as (u & U & F).
 destruct (pending_lift _ _ _ _ M U) as (v & D & G).
 exists j,x. split;[exact J|]. split;[exact X|].
 exact (F _ _ _ (G _ _ _ (top_pending k x y I v K X Y D))).
Qed.
Definition waiting n I src q p e :=
 let k:=level n in
 exists z w c,src -[tm]->+ c /\ stage n (Fb1R (S n)) I q true p z c /\
   routeAt (upperP k) (atDate k q) true p z false e w.
Theorem root_pending n I src j x h p e :
 let k:=level n in 6<=k -> firstPrice k x -> atHandoff n I src j ->
 pendingReturn (secondData k x) (firstSeed k j) h p e ->
 p+3<=I -> waiting n I src (callDate h) p e.
Proof.
 intros k K X T (L & z & w & A & V) C. change (h<x) in L.
 destruct (regular_route n I src j x h true p z K X T ltac:(lia) C
    (route_second_path _ _ _ _ _ _ _ A)) as (a & c & B & E & P & S0).
 change (List.tl a=z) in E. cbv beta iota zeta delta [desc base secondData] in V.
 rewrite input_second,size_second,<-E in V.
 destruct (regular_accept _ _ _ _ _ _ _ _ K B
   (lin3e595_calls.regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)) V) as (u & Y & _).
 exists a,u,c. exact (conj P (conj S0 Y)).
Qed.
End Far.
End lin3e599_pending.

Module lin3e602_seed.
Import Individual62 lin3e221_loop lin3e227_start lin3e476_step lin3e506_start lin3e540_entry lin3e540_touch lin3e550_first lin3e558_chain
 lin3e559_bill lin3e560_gap lin3e572_real lin3e583_depth lin3e595_depth lin3e595_handoff lin3e595_return lin3e602_drive lin3e91_chain.
Local Open Scope nat_scope.
Section Far. Context {ic:lin3e476_step.Far}.
Definition measuredSeed n bare u f j c :=
 let k:=level n in lin3e506_start.reserve k j /\
 measured n (Fb1R (S n)) bare u f 0 true (firstHeight k) (zStart k j) c.
Theorem seed_origin n bare u f j c :
 let k:=level n in let i:=reserve_at bare u in
 6<=k -> jump_at k+3<=i -> measuredSeed n bare u f j c ->
 openingFour k j /\ strongPrice (jump_at k) (firstToken k j) /\
 exists x,firstPrice k x /\ routeFrom (secondData k x) i (firstSeed k j).
Proof.
 intros k i K B (Seed & M & R & Eq & Free).
 assert (F:stage n (Fb1R (S n)) i 0 true (firstHeight k) (zStart k j) c).
 { exists R. split;[|exact Free]. exists f,bare,u. exact (conj eq_refl (conj M Eq)). }
 pose proof (regular_priced n _ i j c K B Seed F) as Y.
 pose proof (regular_opening n j K Seed) as O.
 split;[exact O|]. split;[exact Y|].
 destruct (regular_prefix k j K O (proj1 Y)) as (z & T & E).
 destruct (priced_call n _ i j 0 false (jump_at k) z c ltac:(lia) B O T F) as (dst & P & S0).
 destruct (first_price k ltac:(lia)) as (x & X & _).
 exists x. split;[exact X|].
 apply (regular_origin n i c j x K X Y).
 split;[exact (conj (proj1 Seed) (fun _=>Seed))|]. split;[exact (proj1 Y)|]. split;[exact O|].
 exists z. split;[exact T|]. split;[exact E|]. exists dst. exact (conj P S0).
Qed.
End Far.
End lin3e602_seed.

Module lin3e616_band.
Import lin3e41_tow lin3e565_seed lin3e565_tail lin3e521_scale lin3e267_class lin3e35_kap lin3e20_zone lin3e476_step lin3e514_deficit lin3e572_depth
 lin3e573_guard lin3e550_first lin3e564_request lin3e584_row lin3e584_plan lin3e586_gain lin3e586_orbit lin3e597_cut lin3e597_link lin3e598_cash
 lin3e616_price lin3e573_order.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma linked_space k :
 6<=k -> altitude k 0+6<=PEof (dP (profile k 0)).
Proof.
 intro K.
 destruct (spacing_step _ _ (start_spacing k)) as (_ & A & _).
 destruct (spacing_step _ _ (proj1 (space_third k K))) as (_ & B & C).
 change (nextHeight k+6<=PEof (Pnx (thirdSize k))).
 change (PEof (thirdSize k)+jump_at k+1=riseHeight k+PEof (upstairs k)) in A.
 rewrite exponent_distance in A. unfold nextHeight. unfold P0K in A. lia.
Qed.
End lin3e616_band.

Module lin3e616_small.
Import lin3e41_tow lin3e579_class lin3e570_row lin3e579_age lin3e42_fast lin3e579_speed lin3e579_tower lin3e267_class lin3e38_lvl lin3e270_range
 lin3e35_kap lin3e40_w3 lin3e40_x lin3e270_complete lin3e581_range lin3e572_depth lin3e579_capital lin3e550_first lin3e584_row lin3e584_plan
 lin3e586_orbit lin3e597_cut lin3e598_cash lin3e588_cost lin3e598_fund lin3e573_order lin3e583_depth lin3e616_child lin3e616_exact lin3e584_cash
 lin3e587_inside.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma young_width k :
 6<=k -> let j:=childH k (rowIndex 1) in 2*S j<=PbK k /\ j<=PL k 2.
Proof.
 intros K j. pose proof (P3_ka k ltac:(lia)).
 unfold j,childH,span,rowIndex,PbK,P0K,lK. pose proof (LpN_lin (k-1)). lia.
Qed.
Lemma young_ok k : 6<=k -> LvD (profile k 1).
Proof.
 intros K. destruct (young_width k K) as [U V]. unfold childH in U,V.
 unfold profile. apply valid_descriptor;try lia.
 - exact (clsX_D _ (or_introl eq_refl)).
 - exact (higher_windows k (rowIndex 1) ltac:(lia) ltac:(unfold rowIndex;lia)).
Qed.
Import lin3e584_test.
Local Opaque amount altitude accountAt profile.
Lemma credit_one k z h m I : (0<=capital (profile k z) (amount k z))%Z ->
 routeLink I (rowAt k z h) (rowAt k (S z) m) -> 1<=m -> initialCredit k (S z).
Proof.
 intros B R U. split.
 - exact (route_positive _ _ _ R U B).
 - exact (route_aligned _ _ _ (rowIndex (S z)) R U eq_refl).
Qed.
Local Transparent accountAt.
Lemma link_next k z h m I : linked k z ->
 routeLink I (rowAt k z h) (rowAt k (S z) m) -> 1<=m -> linked k (S z).
Proof.
 intros B R U. exact (advance_rep (accountAt k z) (rowAt k z h) (rowAt k (S z) m) I B R U).
Qed.
Lemma start_link k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y -> linked k 0.
Proof.
 intros K X Y.
 pose proof (fourth_account k x y K X Y) as A. rewrite <-(initial_plan k y 0 0) in A.
 unfold represents in A. cbv beta iota zeta delta [desc base planned cash] in A.
 exact A.
Qed.
Local Transparent profile.
End lin3e616_small.

Module lin3e622_band.
Import lin3e41_tow lin3e565_tail lin3e267_class lin3e572_depth lin3e573_guard lin3e550_first lin3e584_row lin3e584_plan lin3e586_gain lin3e586_orbit
 lin3e597_cut lin3e598_cash lin3e573_order lin3e622_money.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma equipped_three a d r h p :
 LvD d -> dlo d=(9*Z.of_nat (dP d)+111)%Z -> dM d=ceiling (dP d) ->
 represents a (rowDataOf d r h p) -> fitsAccount a 3 -> priceRange d r 3.
Proof.
 intros D J M (P & L & C & E) H. unfold fitsAccount in H. rewrite P,L,C,E in H.
 exact (proj2 (scalar_prices d r 3 D J M) H).
Qed.
Lemma band_three k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y ->
 priceRange (profile k 0) (amount k 0) 3.
Proof.
 intros K X Y. pose proof (fourth_account k x y (PeanoNat.Nat.lt_le_incl _ _ K) X Y) as A.
 rewrite <-(initial_plan k y 0 0) in A.
 assert (D:LvD (profile k 0)) by (rewrite profile_zero;apply fifth_ok;lia).
 assert (H:fitsAccount (firstAccount k) 3).
 { split;[exact (proj1 (three_parent k K))|].
   rewrite <-(gain_terminal _ 3). exact (proj2 (three_parent k K)). }
 exact (equipped_three _ (profile k 0) (amount k 0) (thirdLength y) (nextHeight k)
   D (profile_low k 0) eq_refl A H).
Qed.
End lin3e622_band.

Module lin3e622_early.
Import lin3e41_tow lin3e579_class lin3e570_row lin3e579_age lin3e573_scan lin3e573_land lin3e42_fast lin3e565_tail lin3e579_late lin3e579_tower
 lin3e267_class lin3e38_lvl lin3e270_range lin3e267_landing lin3e35_kap lin3e40_w3 lin3e581_range lin3e572_depth lin3e579_capital lin3e581_tests
 lin3e578_four lin3e573_guard lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e597_link lin3e598_cash lin3e588_cost lin3e585_hit
 lin3e598_fund lin3e598_path lin3e599_bill lin3e583_link lin3e573_order lin3e616_band lin3e583_depth lin3e622_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition extendedLink k := routeLink (altitude k 1+3) (rowAt k 0 21) (rowAt k 1 3).
Lemma early_three k x y :
 7<=k -> k<60 -> firstPrice k x -> thirdLimit k x y ->
 fundedTests (profile k 0) (amount k 0) 3.
Proof.
 intros K W X Y. set (d:=profile k 0). set (r:=amount k 0).
 pose proof (band_three k x y K X Y) as F.
 pose proof (proj2 (fourth_band k x y (PeanoNat.Nat.lt_le_incl _ _ K) X Y)) as B.
 pose proof (regular_third_link k x y (nextHeight k+3) (PeanoNat.Nat.lt_le_incl _ _ K) X Y (le_n _)) as T.
 assert (H:1<=limit (fourthData k y)) by
    (change (1<=thirdLength y);pose proof (regular_span k x y (PeanoNat.Nat.lt_le_incl _ _ K) X Y);lia).
 pose proof (cash_aligned _ _ _ 2 T H eq_refl ltac:(change (S (k+11)<=96);lia)) as A.
 rewrite <-(initial_plan k y 0 0) in A. cbv beta iota zeta delta [desc base planned] in A.
 assert (D:LvD d) by (unfold d;rewrite profile_zero;apply fifth_ok;lia).
 assert (R:RegA (dP d)) by exact (regA_PL k 4 ltac:(lia)).
 assert (Q:compatible d).
 { unfold d. rewrite profile_zero. exact (generated_class k 2 (rowClass 0) (k+11) 0 0 0 ltac:(lia) (bound5 k ltac:(lia))). }
 assert (V:forall u,u<=maxAge 3 -> individualTests d r u).
 { intros u U. apply (aligned_tests d r 3 u D eq_refl R B F U).
   apply (proj2 (youngest _ r u D Q)). exact (age_grows _ _ 0 _ (Nat.le_0_l _) A). }
 split;[exact F|]. split;[exact V|]. intros l L.
 set (u:=1+4*l).
 assert (Z0:forall h,S u<=h<=u+3 -> rowFund d r h).
 { intros h J. assert (I0:h<=maxAge 3) by (unfold u,maxAge in *;lia).
   exact (fund_range d r 3 h D R B F I0 (V h I0)). }
 pose proof (row_hit d r u R B Z0) as Hit.
 set (i:=rowIndex 0). exists (childH k i),(childH k i),0.
 pose proof (digits_four k x y _ (PeanoNat.Nat.lt_le_incl _ _ K) X Y (le_n _)) as Digit. rewrite <-(initial_plan k y 0 0) in Digit.
 assert (J:2*S (childH k i)<=PbK k /\ childH k i<=PL k 2).
 { pose proof (P3_ka k ltac:(lia)). unfold i,childH,span,rowIndex,PbK,P0K,lK.
   pose proof (LpN_lin (k-1)). lia. }
 Local Opaque lin3e270_range.span lin3e584_row.profile.
Local Opaque lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e35_kap.P0K
 lin3e570_row.rowFund lin3e93_sweep.p4 lin3b1_jump.LpN Z.pow N.pow.
apply (precise_hit k i (rowClass 0) (span k i) 0 0 0 r u ltac:(lia)
   ltac:(unfold i,rowIndex;lia) (proj1 J) (proj2 J) D
   (Z0 (S u) ltac:(lia)) (Z0 (S (S u)) ltac:(lia)) (proj1 Hit) Digit).
 change (S (childH k i)<=64*(S u-S u/2)+185).
Local Transparent lin3e270_range.span lin3e584_row.profile.
unfold i,rowIndex,childH,span. lia.
Local Opaque lin3e270_range.span lin3e584_row.profile.
Qed.
Local Opaque Nat.add Nat.mul Nat.sub Z.add Z.mul Z.sub N.add N.mul N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR
 lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e83_law.pK lin3e223_place.upperP.
Local Transparent lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e35_kap.P0K
 lin3e570_row.rowFund lin3e93_sweep.p4 lin3b1_jump.LpN Z.pow N.pow.
Lemma early_more k x y :
 7<=k -> k<60 -> firstPrice k x -> thirdLimit k x y -> extendedLink k.
Proof.
 intros K W X Y. apply numeric_link.
 split;[exact (profile_next _ _)|]. split;[reflexivity|]. split;[reflexivity|].
 split;[change (LvD (profile k 0));rewrite profile_zero;apply fifth_ok;lia|].
 split;[exact (regA_PL k 4 ltac:(lia))|].
 split;[exact (proj2 (fourth_band k x y (PeanoNat.Nat.lt_le_incl _ _ K) X Y))|].
 split;[exact (conj (entry_spacing k (PeanoNat.Nat.lt_le_incl _ _ K)) (conj (linked_space k (PeanoNat.Nat.lt_le_incl _ _ K)) (conj (le_n _) (le_n _))))|].
 exact (early_three k x y K W X Y).
Qed.
Local Transparent Nat.add Nat.mul Nat.sub Z.add Z.mul Z.sub N.add N.mul N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR
 lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e83_law.pK lin3e223_place.upperP.
End lin3e622_early.

Module lin3e622_late.
Import lin3e570_row lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e568_lead lin3e588_cost lin3e588_part lin3e588_local
 lin3e591_child lin3e593_free lin3e588_step lin3e622_money lin3e622_early.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem late_more k x y :
 60<=k -> firstPrice k x -> thirdLimit k x y -> extendedLink k.
Proof.
 intros K X Y.
 assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x K X);lia).
 pose proof (ready_root k x y K X Z0) as D.
 set (J:=altitude k 1+3).
 assert (A:billFor k J 0 21) by
    exact (conj (Nat.le_0_l _) (conj (le_n _) (three_parent k ltac:(lia)))).
 pose proof (cert_part k x y J 0 21 K X Z0 D A (independent_tests k 21 0 (Nat.lt_0_succ 20))) as L.
 exact (covered_link k J 0 21 K ltac:(lia) D A (part_blocks k 0 21 ltac:(lia) L)).
Qed.
Theorem large_three k x y :
 60<=k -> firstPrice k x -> thirdLimit k x y -> extendedLink k ->
 forall u,u<3 ->
 rowFund (profile k 1) (amount k 1) u.
Proof.
 intros K X Y Link.
 assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x K X);lia).
 pose proof (ready_root k x y K X Z0) as D.
 pose proof (advance_ready k (altitude k 1+3) 0 21 3 D Link (Nat.lt_0_succ 2)) as R.
 set (J:=altitude k 2+3).
 assert (A:billFor k J 1 3) by (split;[lia|];split;[apply le_n|apply three_child;lia]).
 pose proof (cert_part k x y J 1 3 K X Z0 R A (independent_tests k 21 1 (Nat.lt_0_succ 2))) as L.
 exact (part_funds k J 1 3 K (Nat.lt_0_succ _) R A L).
Qed.
End lin3e622_late.

Module lin3e622_small.
Import lin3e41_tow lin3e579_class lin3e570_row lin3e579_age lin3e42_fast lin3e579_speed lin3e579_tower lin3e270_range lin3e581_range lin3e550_first
 lin3e584_row lin3e584_plan lin3e586_orbit lin3e597_cut lin3e588_cost lin3e598_fund lin3e616_exact lin3e587_inside lin3e584_test lin3e616_small
 lin3e622_early lin3e622_money.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque amount altitude accountAt profile.
Lemma use_three k z :
 LvD (profile k z) -> RegA (dP (profile k z)) -> dent (profile k z)=false ->
 compatible (profile k z) -> initialCredit k z -> S (dh (profile k z))<=speed (rowIndex z)*3 ->
 linked k z -> sectionCost (accountAt k z) 3 -> forall u,u<3 -> rowFund (profile k z) (amount k z) u.
Proof.
 intros D R E Q [B Age] T C Cost u H.
 pose proof (proj1 (exact_when_valid k z 3 D C) Cost) as F.
 apply (fund_inside _ _ (3-1) u D R B F ltac:(lia)).
 apply (aligned_inside _ _ (3-1) u D E R B F ltac:(lia)).
 exact (proj2 (youngest _ _ u D Q) (age_grows _ _ 0 _ (Nat.le_0_l _) (Age T))).
Qed.
Local Transparent profile.
Theorem small_three k x y :
 7<=k -> k<60 -> firstPrice k x -> thirdLimit k x y -> extendedLink k ->
 forall u,u<3 ->
 rowFund (profile k 1) (amount k 1) u.
Proof.
 intros K W X Y Link.
 apply (use_three k 1 (young_ok k (PeanoNat.Nat.lt_le_incl _ _ K)) (regA_PL k 5 ltac:(lia)) eq_refl).
 - unfold profile. apply generated_class;[lia|].
   pose proof (proj1 (young_width k (PeanoNat.Nat.lt_le_incl _ _ K))) as J. unfold childH in J. lia.
 - exact (credit_one k 0 21 3 _ (proj2 (fourth_band k x y (PeanoNat.Nat.lt_le_incl _ _ K) X Y)) Link ltac:(lia)).
 - change (S (span k (rowIndex 1))<=192). unfold span,rowIndex. lia.
 - exact (link_next k 0 21 3 _ (start_link k x y (PeanoNat.Nat.lt_le_incl _ _ K) X Y) Link ltac:(lia)).
 - exact (three_child k K).
Qed.
End lin3e622_small.

Module lin3e622_link.
Import lin3e41_tow lin3e572_depth lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e588_cost lin3e598_fund lin3e599_bill lin3e616_small
 lin3e622_early lin3e622_late lin3e622_small lin3e585_origin lin3e585_age lin3e521_scale lin3e570_row lin3e573_order.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque rowPrice lin3e570_ready.childClock profile amount lin3e229_hit.hitY lin3e229_hit.hitValue.
Definition threeReady k :=
 extendedLink k /\ startDigits k 1 /\
 (0<=capital (profile k 1) (amount k 1))%Z /\
 (forall u,u<3 -> rowFund (profile k 1) (amount k 1) u).
Lemma ready_link k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y -> extendedLink k ->
 (forall u,u<3 -> rowFund (profile k 1) (amount k 1) u) -> threeReady k.
Proof.
 intros K X Y L F.
 pose proof (digits_four k x y _ K X Y (le_n _)) as Digit. rewrite <-(initial_plan k y 0 0) in Digit.
 split;[exact L|]. split.
 - exact (next_cash 2 _ _ _ L (le_S _ _ (le_S _ _ (le_n 1))) eq_refl Digit).
 - exact (conj (proj1 (credit_one k 0 21 3 _ (proj2 (fourth_band k x y K X Y)) L ltac:(lia))) F).
Qed.
Theorem first_three k : 7<=k -> threeReady k.
Proof.
 intro K. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 destruct (le_dec 60 k) as [W|W].
 - pose proof (late_more k x y W X Y) as L.
   exact (ready_link _ _ _ (PeanoNat.Nat.lt_le_incl _ _ K) X Y L (large_three k x y W X Y L)).
 - assert (H:k<60) by lia. pose proof (early_more k x y K H X Y) as L.
   exact (ready_link _ _ _ (PeanoNat.Nat.lt_le_incl _ _ K) X Y L (small_three k x y K H X Y L)).
Qed.
End lin3e622_link.

Module lin3e622_scan.
Import lin3e41_tow lin3e42_fast lin3e537_cross lin3e93_sweep lin3e619_guard lin3e526_scan lin3e525_tick lin3e530_ledger lin3e570_row lin3e570_block
 lin3e391_narrow lin3e229_hit lin3e573_order.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque rowPrice hitY hitValue.
Definition initialHit d r :=
 hitY (dP d) (rowIn d r 0) (rowIn d r 1) (rowPrice d r 2).
Lemma scan_second d r :
 (forall h,h<3 -> rowFund d r h) ->
 loneAdmission d (rowIn d r 0) /\ budgeted d (rowIn d r 1) [] /\
 scanned d (rowIn d r 2) [rowIn d r 1] /\
 lastPaid (dP d) (rowIn d r 2) [rowIn d r 1]=rowPrice d r 2.
Proof.
 intros F. pose proof (F 2 ltac:(lia)) as A.
 pose proof (proj1 (proj2 (proj1 (proj1 A)))) as L.
 assert (Y:rowList d r 2=[rowIn d r 1]).
 { change ([tagged (dlam d) (dkap d) r 2 0]=[rowIn d r 1]).
   rewrite (first_tagged _ _ _ L 1). reflexivity. }
 split;[exact (F 0 ltac:(lia))|]. split;[exact (proj1 (F 1 ltac:(lia)))|].
 rewrite <-Y. destruct (price_position d r 2 L) as [P Q].
 split;[|exact P]. exact (conj (proj1 A) (conj (proj2 A) (eq_trans P (eq_sym Q)))).
Qed.
Local Transparent rowPrice.
Lemma first_hit d r :
 RegA (dP d) -> (0<=capital d r)%Z ->
 (forall h,h<3 -> rowFund d r h) ->
 (0<=initialHit d r /\ 4*initialHit d r<=p4 (2*S (dP d)+2))%Z.
Proof.
 intros R B F. destruct (scan_second _ _ F) as (A & T & _).
 pose proof (proj1 T) as D. pose proof (proj1 (proj2 D)) as L.
 assert (Z0:forall i,i<=1 -> rowPrice d r i=rowIn d r i).
 { intros i I0. unfold rowIn. unfold rowPrice. rewrite Nat.div_small by lia.
   pose proof (first_tagged _ (dkap d) r L i) as Q. unfold tagged in Q.
   replace (S i-1) with i in Q by lia. exact Q. }
 pose proof (proj1 (price_bounds _ _ _ (F 0 ltac:(lia)))) as Y.
 pose proof (row_order d r 0 2 D B ltac:(lia)) as J.
 pose proof (price_bounds _ _ _ (F 1 ltac:(lia))) as C.
 pose proof (proj2 (price_bounds _ _ _ (F 2 ltac:(lia)))) as W.
 rewrite (Z0 0 ltac:(lia)) in Y,J. rewrite (Z0 1 ltac:(lia)) in C.
 pose proof (narrow_value d _ _ _ D R (conj Y J) (proj1 C) (proj2 C) W) as E.
 rewrite (pair_hit d _ _ _ R A T) in E. exact E.
Qed.
End lin3e622_scan.

Module lin3e622_first.
Import lin3e9_inv lin3e41_tow lin3e42_fast lin3e270_range lin3e267_law lin3e581_range lin3e584_row lin3e584_plan lin3e93_sweep lin3e616_small
 lin3e585_age lin3e530_ledger lin3e570_row lin3e229_hit lin3e581_paid lin3e622_scan lin3e622_link lin3e272_residue lin3e581_gate.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e570_ready.childClock profile amount hitY hitValue.
Lemma first_prices d r :
 LvD d -> initialHit d r=hitY (dP d) (rowPrice d r 0) (rowPrice d r 1) (rowPrice d r 2).
Proof.
 intro D. pose proof (proj1 (proj2 D)) as L.
 unfold initialHit,rowIn. rewrite <- (first_tagged _ _ r L 0),<- (first_tagged _ _ r L 1).
 reflexivity.
Qed.
Local Transparent profile.
End lin3e622_first.

Module lin3e640_stop.
Import lin3r_rules lin3e626_kind lin3e20_zone lin3e41_tow lin3e42_fast lin3e570_row lin3e570_lift lin3e570_slots lin3e630_seed lin3e572_start
 lin3e536_flow lin3e306_gap lin3e525_tick lin3e583_pass lin3e551_read lin3e257_forget lin3e636_ports lin3e640_quiet.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save fourFund lin3e631_shape.widthBudget payBand
 lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount sentAt keptAt rowIn visits.
Definition atTen d r h v z :=
 let C:=Pnx (dP d) in let u:=sentAt d r h (N.of_nat v) in
 present d r 10 z /\ phaseR (visible z)=6-h /\ List.tl z=singleton C u /\
 narrowSeed C u /\ short_gap C u /\ (forall x t, ~Rise C x (singleton C u) t).
Definition lastPrices d r h :=
 fourFund d r h /\ forall i,h+4<=i<10 -> rowFund d r i.
End lin3e640_stop.

Module lin3e641_shift.
Import Individual62 lin3e27_geo lin3e302_pure lin3e302_positive lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e566_weight lin3e555_order lin3e641_seed
 lin3e630_seed lin3e549_error lin3e572_step lin3e41_tow lin3e42_fast lin3e641_rate lin3e573_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque factor lamNext lamT kapT lin3e305_room.row_scale lin3e549_second.basePrice lin3e547_product.startMass lam3 lin3e566_law.thirdBase
 lin3e570_row.rowPrice.
Lemma first_two l P V h : 2<=l -> 0<V -> (h=3 \/ h=5)%nat ->
 0<factor P l*(gainAt l (h-1) (h/2-1)*V)<=childWeight P l V.
Proof.
 intros L B E. pose proof (factor_pos P l L) as U.
 assert (M:2<=muL l) by (unfold muL;lia).
 change (0<factor P l*(gainAt l (h-1) (h/2-1)*V)<=factor P l*(muL l*(l^3*V))).
 split.
 - unfold gainAt. repeat apply Z.mul_pos_pos;try apply Z.pow_pos_nonneg;lia.
 - apply Z.mul_le_mono_nonneg_l;[lia|]. rewrite (Z.mul_assoc (muL l)).
   apply Z.mul_le_mono_nonneg_r;[lia|].
   rewrite <-(Z.pow_1_r (muL l)) at 1.
   change (gainAt l (h-1) (h/2-1)<=gainAt l 4 1).
   destruct E as [->| ->];apply gain_order;try assumption;cbn;lia.
Qed.
Local Open Scope nat_scope.
Definition rowCredit k i d r a :=
 dP d=PL k (S i) /\ dlam d=lamT i /\ dkap d=kapT k i /\
 covers k i (capital d r) (bound_age a).
End lin3e641_shift.

Module lin3e641_band.
Import Arith Lia ZArith NArith List lin3e27_geo lin3e586_gain lin3e641_seed Individual62 ES_v3 lin3e570_row lin3e41_tow lin3e641_rate lin3e573_order
 lin3e641_shift ListNotations.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e302_pure.factor lamNext lin3e39_inst.lamT lin3e39_inst.kapT lin3e305_room.row_scale lin3e549_second.basePrice
 lin3e547_product.startMass lin3e39_inst.lam3 lin3e566_law.thirdBase capital rowPrice lin3e566_weight.childWeight.
Lemma credit_high k i d r a u :
 3<=k -> rowCredit k i d r a -> LvD d -> dM d=ceiling (dP d) ->
 u<=bound_age a -> (rowPrice d r u<=dM d)%Z.
Proof.
 intros K (P & L & C & H) D M U.
 apply (proj2 (price_strict _ (dkap d) _ _ (proj1 (proj2 D)))).
 change (capital d (valueAt d r u (u/2))<vL (dlam d) (dkap d) (dM d+1))%Z.
 rewrite mass_mark by (assumption || (apply Nat.div_le_upper_bound;lia)).
 rewrite M,P,L,C. exact (covered_price k i _ _ _ K H U).
Qed.
End lin3e641_band.

Module lin3e641_begin.
Import Individual62 lin3e39_inst lin3e38_lvl lin3e566_weight lin3e586_orbit lin3e641_rate lin3e573_order lin3e584_row lin3e641_shift lin3e597_cut
 lin3e550_first lin3e641_early lin3e622_link lin3e616_small lin3e584_plan lin3e584_cash.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e302_pure.factor lin3e27_geo.lamNext lamT kapT lin3e305_room.row_scale lin3e549_second.basePrice lin3e547_product.startMass lam3
 lin3e566_law.thirdBase lin3e570_row.rowPrice childWeight amount profile capital.
Lemma fourth_credit6 k a : k=a+6 ->
 rowCredit k 3 (profile k 0) (amount k 0) a.
Proof.
 intro E. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (proj2 (proj2 (proj2 (start_link k x y ltac:(lia) X Y)))) as G.
 change (totalR (firstAccount k)=capital (profile k 0) (amount k 0)) in G.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 rewrite <-G. exact (covers_regular k 2 _ _ (third_credit6 k a E)).
Qed.
Lemma fourth_credit k a : k=a+7 ->
 rowCredit k 3 (profile k 0) (amount k 0) (S a).
Proof. intro E. exact (fourth_credit6 k (S a) ltac:(lia)). Qed.
Lemma fifth_credit k a : k=a+7 ->
 rowCredit k 4 (profile k 1) (amount k 1) a.
Proof.
 intro E. pose proof (fourth_credit k a E) as (_ & _ & _ & H).
 pose proof (proj1 (first_three k ltac:(lia))) as L.
 pose proof (route_cash _ _ _ L ltac:(change (1<=3);lia)) as T.
 change (capital (profile k 1) (amount k 1)=
  childWeight (PL k 4) (lamT 3) (capital (profile k 0) (amount k 0))) in T.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 rewrite T. exact (covers_regular k 3 _ _ H).
Qed.
End lin3e641_begin.

Module lin3e642_pay.
Import lin3e41_tow lin3e565_seed lin3e565_tail lin3e267_class lin3e550_first lin3e584_row lin3e584_plan lin3e586_orbit lin3e597_cut lin3e588_cost
 lin3e598_fund lin3e573_order lin3e641_band lin3e641_begin lin3e641_seed lin3e622_link lin3e616_exact lin3e616_small lin3e537_cross.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque profile amount altitude accountAt.
Definition visits_left a := S (bound_age a).
Lemma last_age a : visits_left (S a)=thirdDate (visits_left a).
Proof. unfold visits_left,thirdDate. cbn [bound_age]. lia. Qed.
Lemma left_enough a : 10<=visits_left a.
Proof. unfold visits_left. induction a;cbn [bound_age];lia. Qed.
Lemma shrink_left a : thirdLength (visits_left (S a))=visits_left a.
Proof.
 rewrite last_age. unfold thirdLength,thirdDate. replace (9+4*visits_left a-9) with (visits_left a*4) by lia.
 apply Nat.div_mul;lia.
Qed.
Lemma upper_range k a x y :
 k=a+7 -> firstPrice k x -> thirdLimit k x y ->
 priceRange (profile k 0) (amount k 0) (visits_left a).
Proof.
 intros E X Y. assert (D:LvD (profile k 0)) by (rewrite profile_zero;apply fifth_ok;lia).
 split;[exact (proj1 (proj1 (fourth_band k x y ltac:(lia) X Y)))|].
 apply (credit_high k 3 _ _ (S a) _ ltac:(lia) (fourth_credit k a E) D eq_refl).
 unfold maxAge,visits_left. cbn [bound_age]. lia.
Qed.
Lemma fourth_cost k a x y :
 k=a+7 -> firstPrice k x -> thirdLimit k x y ->
 sectionCost (accountAt k 0) (visits_left (S a)).
Proof.
 intros E X Y. pose proof (start_link k x y ltac:(lia) X Y) as T.
 assert (D:LvD (profile k 0)) by (rewrite profile_zero;apply fifth_ok;lia).
 apply (proj2 (exact_when_valid _ _ _ D T)).
 replace (visits_left (S a)-1) with (maxAge (visits_left a)) by (rewrite last_age;unfold thirdDate,maxAge;lia).
 exact (upper_range k a x y E X Y).
Qed.
Lemma fifth_cost k a x y :
 k=a+7 -> firstPrice k x -> thirdLimit k x y ->
 sectionCost (accountAt k 1) (visits_left a).
Proof.
 intros E X Y. destruct (first_three k ltac:(lia)) as (L & _ & _ & F).
 pose proof (F 0 ltac:(lia)) as B. pose proof (proj1 (proj1 B)) as D.
 pose proof (link_next k 0 21 3 _ (start_link k x y ltac:(lia) X Y) L ltac:(lia)) as T.
 apply (proj2 (exact_when_valid _ _ _ D T)).
 split;[exact (proj1 (proj1 (lone_range _ _ B)))|].
 exact (credit_high k 4 _ _ a (visits_left a-1) ltac:(lia) (fifth_credit k a E) D eq_refl ltac:(unfold visits_left;lia)).
Qed.
End lin3e642_pay.

Module lin3e642_short.
Import lin3e41_tow lin3e579_class lin3e570_row lin3e579_age lin3e573_scan lin3e573_land lin3e42_fast lin3e565_tail lin3e579_late lin3e579_tower
 lin3e267_class lin3e38_lvl lin3e270_range lin3e267_landing lin3e35_kap lin3e40_w3 lin3e581_range lin3e572_depth lin3e579_capital lin3e581_tests
 lin3e578_four lin3e573_guard lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e597_link lin3e598_cash lin3e588_cost lin3e585_hit
 lin3e598_fund lin3e598_path lin3e599_bill lin3e583_link lin3e573_order lin3e616_band lin3e583_depth lin3e642_pay.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e641_seed.bound_age lin3e586_orbit.accountAt visits_left.
Definition paidLink k a :=
 routeLink (altitude k 1+3) (rowAt k 0 (visits_left (S a))) (rowAt k 1 (visits_left a)).
Lemma short_tests6 k a m x y :
 k=a+6 -> k<60 -> maxAge m<=lin3e641_seed.bound_age a -> firstPrice k x -> thirdLimit k x y ->
 fundedTests (profile k 0) (amount k 0) m.
Proof.
 intros E W Hm X Y. assert (K:6<=k) by lia. set (d:=profile k 0). set (r:=amount k 0).
 pose proof (proj2 (fourth_band k x y K X Y)) as B.
 pose proof (regular_third_link k x y (nextHeight k+3) K X Y (le_n _)) as T.
 assert (H:1<=limit (fourthData k y)) by
    (change (1<=thirdLength y);pose proof (regular_span k x y K X Y);lia).
 pose proof (cash_aligned _ _ _ 2 T H eq_refl ltac:(change (S (k+11)<=96);lia)) as A.
 rewrite <-(initial_plan k y 0 0) in A. cbv beta iota zeta delta [desc base planned] in A.
 assert (D:LvD d) by (unfold d;rewrite profile_zero;apply fifth_ok;lia).
 assert (F:priceRange d r m).
 { split;[exact (proj1 (proj1 (fourth_band k x y K X Y)))|].
   exact (lin3e641_band.credit_high k 3 _ _ a _ ltac:(lia) (lin3e641_begin.fourth_credit6 k a E) D eq_refl Hm). }
 assert (R:RegA (dP d)) by exact (regA_PL k 4 ltac:(lia)).
 assert (Q:compatible d).
 { unfold d. rewrite profile_zero. exact (generated_class k 2 (rowClass 0) (k+11) 0 0 0 ltac:(lia) (bound5 k ltac:(lia))). }
 assert (V:forall u,u<=maxAge m -> individualTests d r u).
 { intros u U. apply (aligned_tests d r m u D eq_refl R B F U).
   apply (proj2 (youngest _ r u D Q)). exact (age_grows _ _ 0 _ (Nat.le_0_l _) A). }
 split;[exact F|]. split;[exact V|]. intros l L.
 set (u:=1+4*l).
 assert (Z0:forall h,S u<=h<=u+3 -> rowFund d r h).
 { intros h J. assert (I0:h<=maxAge m) by (unfold u,maxAge in *;lia).
   exact (fund_range d r m h D R B F I0 (V h I0)). }
 pose proof (row_hit d r u R B Z0) as Hit.
 set (i:=rowIndex 0). exists (childH k i),(childH k i),0.
 pose proof (digits_four k x y _ K X Y (le_n _)) as Digit. rewrite <-(initial_plan k y 0 0) in Digit.
 assert (J:2*S (childH k i)<=PbK k /\ childH k i<=PL k 2).
 { pose proof (P3_ka k ltac:(lia)). unfold i,childH,span,rowIndex,PbK,P0K,lK.
   pose proof (LpN_lin (k-1)). lia. }
 Local Opaque lin3e270_range.span lin3e584_row.profile.
Local Opaque lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e35_kap.P0K
 lin3e570_row.rowFund lin3e93_sweep.p4 lin3b1_jump.LpN Z.pow N.pow.
apply (precise_hit k i (rowClass 0) (span k i) 0 0 0 r u ltac:(lia)
   ltac:(unfold i,rowIndex;lia) (proj1 J) (proj2 J) D
   (Z0 (S u) ltac:(lia)) (Z0 (S (S u)) ltac:(lia)) (proj1 Hit) Digit).
 change (S (childH k i)<=64*(S u-S u/2)+185).
Local Transparent lin3e270_range.span lin3e584_row.profile.
unfold i,rowIndex,childH,span. lia.
Local Opaque lin3e270_range.span lin3e584_row.profile.
Qed.
Lemma short_tests k a x y :
 k=a+7 -> k<60 -> firstPrice k x -> thirdLimit k x y ->
 fundedTests (profile k 0) (amount k 0) (visits_left a).
Proof.
 intros E W X Y. apply (short_tests6 k (S a) (visits_left a) x y ltac:(lia) W);[|exact X|exact Y].
 change (8+4*S (lin3e641_seed.bound_age a)<=4*lin3e641_seed.bound_age a+12). lia.
Qed.
(* The contact row at every level k >= 6: the visits at the dates 0 to 8 are paid. *)
Theorem pay_first6 k u : 6<=k -> k<60 -> u<=8 -> rowFund (profile k 0) (amount k 0) u.
Proof.
 intros K W U. destruct (first_price k ltac:(lia)) as (x & X & _). destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 assert (A:maxAge 0<=lin3e641_seed.bound_age (k-6)) by (change (8<=lin3e641_seed.bound_age (k-6));destruct (k-6) as [|b];[change (8<=9);lia|change (8<=4*lin3e641_seed.bound_age b+12);lia]).
 pose proof (short_tests6 k (k-6) 0 x y ltac:(lia) W A X Y) as (F & T & _).
 assert (D:LvD (profile k 0)) by (rewrite profile_zero;apply fifth_ok;lia).
 exact (fund_range _ _ 0 u D (regA_PL k 4 ltac:(lia)) (proj2 (fourth_band k x y K X Y)) F U (T u U)).
Qed.
Theorem pay_lone6 k : 6<=k -> k<60 -> lin3e537_cross.loneAdmission (profile k 0) (amount k 0).
Proof. intros K W. exact (proj1 (lin3e573_scan.lone_funded (profile k 0) (amount k 0)) (pay_first6 k 0 K W ltac:(lia))). Qed.
Local Opaque Nat.add Nat.mul Nat.sub Z.add Z.mul Z.sub N.add N.mul N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR
 lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e83_law.pK lin3e223_place.upperP.
Local Transparent lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e35_kap.P0K
 lin3e570_row.rowFund lin3e93_sweep.p4 lin3b1_jump.LpN Z.pow N.pow.
Lemma short_link k a x y :
 k=a+7 -> k<60 -> firstPrice k x -> thirdLimit k x y -> paidLink k a.
Proof.
 intros E W X Y. assert (K:7<=k) by lia. apply numeric_link.
 split;[exact (profile_next _ _)|]. split;[reflexivity|]. split;[reflexivity|].
 split;[change (LvD (profile k 0));rewrite profile_zero;apply fifth_ok;lia|].
 split;[exact (regA_PL k 4 ltac:(lia))|].
 split;[exact (proj2 (fourth_band k x y (PeanoNat.Nat.lt_le_incl _ _ K) X Y))|].
 split;[exact (conj (entry_spacing k (PeanoNat.Nat.lt_le_incl _ _ K)) (conj (linked_space k (PeanoNat.Nat.lt_le_incl _ _ K)) (conj (Nat.eq_le_incl _ _ (eq_sym (last_age a))) (le_n _))))|].
 exact (short_tests k a x y E W X Y).
Qed.
Local Transparent Nat.add Nat.mul Nat.sub Z.add Z.mul Z.sub N.add N.mul N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR
 lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e83_law.pK lin3e223_place.upperP.
End lin3e642_short.

Module lin3e642_wide.
Import lin3e570_row lin3e565_tail lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e568_lead lin3e588_cost lin3e588_part
 lin3e588_local lin3e591_child lin3e593_free lin3e588_step lin3e622_link lin3e642_pay lin3e642_short lin3e591_tests.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque profile amount altitude lin3e641_seed.bound_age lin3e586_orbit.accountAt visits_left.
Lemma late_paid k a x y :
 k=a+7 -> 60<=k -> firstPrice k x -> thirdLimit k x y -> paidLink k a.
Proof.
 intros E K X Y.
 assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x K X);lia).
 pose proof (ready_root k x y K X Z0) as D.
 set (J:=altitude k 1+3). set (v:=visits_left (S a)).
 assert (A:billFor k J 0 v) by
    exact (conj (Nat.le_0_l _) (conj (le_n _) (fourth_cost k a x y E X Y))).
 assert (B:9<=v) by (unfold v;pose proof (left_enough (S a));lia).
 pose proof (cert_part k x y J 0 v K X Z0 D A (independent_tests k v 0 ltac:(change (0<v);lia))) as L.
 pose proof (covered_link k J 0 v K B D A (part_blocks k 0 v B L)) as G.
 unfold v in G. rewrite shrink_left in G. exact G.
Qed.
Theorem fourth_paid k a : k=a+7 -> paidLink k a.
Proof.
 intro E. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 destruct (le_dec 60 k) as [W|W].
 - exact (late_paid _ _ _ _ E W X Y).
 - exact (short_link _ _ _ _ E ltac:(lia) X Y).
Qed.
Lemma fifth_cert k a :
 localCert k 1 (visits_left a).
Proof.
 pose proof (independent_tests k (visits_left (S a)) 1) as T.
 change (0<thirdLength (visits_left (S a)) -> localCert k 1 (thirdLength (visits_left (S a)))) in T.
 rewrite shrink_left in T. apply T. pose proof (left_enough a). lia.
Qed.
Lemma late_funds k a x y :
 k=a+7 -> 60<=k -> firstPrice k x -> thirdLimit k x y ->
 forall u,u<visits_left a -> rowFund (profile k 1) (amount k 1) u.
Proof.
 intros E K X Y.
 assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x K X);lia).
 pose proof (ready_root k x y K X Z0) as D.
 pose proof (advance_ready k (altitude k 1+3) 0 21 3 D (proj1 (first_three k ltac:(lia))) (Nat.lt_0_succ 2)) as R.
 set (J:=altitude k 2+3). pose proof (left_enough a).
 assert (A:billFor k J 1 (visits_left a)) by (split;[lia|];split;[apply le_n|exact (fifth_cost k a x y E X Y)]).
 pose proof (cert_part k x y J 1 _ K X Z0 R A (fifth_cert k a)) as L.
 exact (part_funds k J 1 (visits_left a) K ltac:(lia) R A L).
Qed.
End lin3e642_wide.

Module lin3e642_fund.
Import lin3e41_tow lin3e579_class lin3e570_row lin3e579_age lin3e42_fast lin3e579_speed lin3e579_tower lin3e270_range lin3e581_range lin3e550_first
 lin3e584_row lin3e584_plan lin3e586_orbit lin3e597_cut lin3e588_cost lin3e598_fund lin3e622_link lin3e616_exact lin3e616_small lin3e587_inside
 lin3e642_pay lin3e622_early lin3e642_wide lin3e584_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque profile amount altitude lin3e641_seed.bound_age accountAt visits_left.
Lemma use_full k z h :
 LvD (profile k z) -> RegA (dP (profile k z)) -> dent (profile k z)=false ->
 compatible (profile k z) -> initialCredit k z -> S (dh (profile k z))<=speed (rowIndex z)*3 ->
 linked k z -> sectionCost (accountAt k z) h -> forall u,u<h -> rowFund (profile k z) (amount k z) u.
Proof.
 intros D R E Q [B Age] T C Cost u H.
 pose proof (proj1 (exact_when_valid k z h D C) Cost) as F.
 apply (fund_inside _ _ (h-1) u D R B F ltac:(lia)).
 apply (aligned_inside _ _ (h-1) u D E R B F ltac:(lia)).
 exact (proj2 (youngest _ _ u D Q) (age_grows _ _ 0 _ (Nat.le_0_l _) (Age T))).
Qed.
Local Transparent profile.
Theorem short_funds k a x y :
 k=a+7 -> k<60 -> firstPrice k x -> thirdLimit k x y -> extendedLink k ->
 forall u,u<visits_left a ->
 rowFund (profile k 1) (amount k 1) u.
Proof.
 intros E W X Y Link. assert (K:7<=k) by lia.
 apply (use_full k 1 (visits_left a) (young_ok k (PeanoNat.Nat.lt_le_incl _ _ K)) (regA_PL k 5 ltac:(lia)) eq_refl).
 - unfold profile. apply generated_class;[lia|].
   pose proof (proj1 (young_width k (PeanoNat.Nat.lt_le_incl _ _ K))) as J. unfold childH in J. lia.
 - exact (credit_one k 0 21 3 _ (proj2 (fourth_band k x y (PeanoNat.Nat.lt_le_incl _ _ K) X Y)) Link ltac:(lia)).
 - change (S (span k (rowIndex 1))<=192). unfold span,rowIndex. lia.
 - exact (link_next k 0 21 3 _ (start_link k x y (PeanoNat.Nat.lt_le_incl _ _ K) X Y) Link ltac:(lia)).
 - exact (fifth_cost k a x y E X Y).
Qed.
Theorem fifth_paid k a :
 k=a+7 -> forall u,u<visits_left a -> rowFund (profile k 1) (amount k 1) u.
Proof.
 intro E. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 destruct (le_dec 60 k) as [W|W].
 - exact (late_funds k a x y E W X Y).
 - exact (short_funds k a x y E ltac:(lia) X Y (proj1 (first_three k ltac:(lia)))).
Qed.
End lin3e642_fund.

Module lin3e642_fee.
Import lin3e41_tow lin3e570_row lin3e573_land lin3e42_fast lin3e579_speed lin3e270_range lin3e581_range lin3e568_cut lin3e550_first lin3e584_row
 lin3e584_plan lin3e597_cut lin3e568_lead lin3e588_local lin3e591_child lin3e585_origin lin3e585_hit lin3e588_step lin3e622_link lin3e616_small
 lin3e642_pay lin3e642_fund lin3e592_base lin3e592_gate lin3e582_route lin3e581_paid lin3e630_seed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque profile amount altitude lin3e641_seed.bound_age lin3e586_orbit.accountAt visits_left.
Lemma full_gate k u :
 let d:=profile k 1 in let r:=amount k 1 in
 7<=k -> (forall h,S u<=h<=u+3 -> rowFund d r h) ->
 lin3e581_paid.accepts (dP d) (hitAt d r u).
Proof.
 intros d r K W. destruct (first_three k K) as (L & B & C & _).
 destruct (le_dec (lock 1 u) k) as [T|T].
 - assert (J:60<=k) by (change (128*(u/2+1)<=k) in T;lia).
   destruct (first_price k ltac:(lia)) as (x & X & _).
   destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
   assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x J X);lia).
   pose proof (ready_root k x y J X Z0) as D.
   pose proof (advance_ready k (altitude k 1+3) 0 21 3 D L (Nat.lt_0_succ 2)) as R.
   exact (one_child k x y 1 u J X Z0 ltac:(lia) R W (early_child k 1 u T)).
 - pose proof (row_hit d r u (regA_PL k 5 ltac:(lia)) C W) as Hit.
   set (i:=rowIndex 1). exists (childH k i),(childH k i),0.
   destruct (young_width k (PeanoNat.Nat.lt_le_incl _ _ K)) as [H J].
   assert (Z0:S (childH k i)<=speed (S i)*(S u-S u/2)+digits i).
   { change (S (childH k i)<=128*(S u-S u/2)+377).
     change (~128*(u/2+1)<=k) in T. unfold i,rowIndex,childH,span.
     pose proof (Nat.Div0.mul_div_le u 2). pose proof (Nat.Div0.mul_div_le (S u) 2). lia. }
   exact (precise_hit k i (rowClass 1) (span k i) 0 0 0 r u ltac:(lia) ltac:(unfold i,rowIndex;lia)
     H J (young_ok k (PeanoNat.Nat.lt_le_incl _ _ K)) (W (S u) ltac:(lia)) (W (S (S u)) ltac:(lia)) (proj1 Hit) B Z0).
Qed.
Theorem fifth_four k a u :
 k=a+7 -> u+4<=visits_left a ->
 fourFund (profile k 1) (amount k 1) u.
Proof.
 intros E U. pose proof (fifth_paid k a E) as F.
 set (d:=profile k 1) in *. set (r:=amount k 1) in *.
 split;[intros i I0;exact (F i ltac:(lia))|].
 assert (W:forall h,S u<=h<=u+3 -> rowFund d r h) by (intros h T;exact (F h ltac:(lia))).
 pose proof (row_hit d r u (regA_PL k 5 ltac:(lia))
    (proj1 (proj2 (proj2 (first_three k ltac:(lia))))) W) as Q.
 exact (accepted_route (dP d) _ _ Q (full_gate k u ltac:(lia) W)).
Qed.
End lin3e642_fee.

Module lin3e642_clock.
Import lin3e565_seed lin3e584_row lin3e584_plan lin3e642_pay lin3e642_wide lin3e642_fund lin3e583_block lin3e635_stream lin3e640_stop lin3e642_fee
 lin3e637_depth.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque profile amount altitude lin3e641_seed.bound_age lin3e586_orbit.accountAt visits_left lin3e570_row.rowFund routePaid.
Theorem fourth_routes k a :
 k=a+7 -> forall i,i<=visits_left a -> routePaid (profile k 0) (amount k 0) i.
Proof.
 intro E. destruct (fourth_paid k a E) as (_ & _ & _ & _ & _ & _ & _ & _ & T & _).
 exact T.
Qed.
End lin3e642_clock.

Module lin3e644_coeff.
Import Individual62 lin3e27_geo lin3e302_slope lin3e302_pure lin3e39_inst lin3e40_w4 lin3e555_order lin3e584_row lin3e579_speed lin3e508_dist
 lin3e9_inv lin3e591_transfer lin3e591_orbit lin3e592_gain lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lamNext kapT lin3e305_room.row_scale lin3e549_second.basePrice lin3e547_product.startMass lam3 lin3e566_law.thirdBase
 lin3e573_order.capital lin3e570_row.rowPrice lin3e566_weight.childWeight lamT factor.
Definition coeff z A := 1<=A<=adjustment z /\ (15|A) /\ (p4 (speed (S (rowIndex z)))|A).
Local Transparent factor lamNext.
End lin3e644_coeff.

Module lin3e644_width.
Import Individual62 lin3e27_geo lin3e39_inst lin3e555_order lin3e573_order lin3e584_row lin3e622_link lin3e584_plan lin3e585_unit lin3e579_speed
 lin3e508_dist lin3e9_inv lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e302_pure.factor lamNext lamT kapT lin3e305_room.row_scale lin3e549_second.basePrice lin3e547_product.startMass lam3
 lin3e566_law.thirdBase capital lin3e570_row.rowPrice lin3e566_weight.childWeight.
Definition deep_div i V := (p4 (2*speed i)|V).
Lemma div_width i V t h :
 deep_div i V -> (S h<=speed i*t+2*speed i)%nat ->
 (lamT i^Z.of_nat t*V) mod mZ h=0.
Proof.
 intros [a A] H. destruct (scale_fours i) as [q Q].
 apply Z.mod_divide;[unfold mZ;apply Z.pow_nonzero;lia|].
 exists (q^Z.of_nat t*a*4^(Z.of_nat (speed i*t+2*speed i)-Z.of_nat (S h))).
 unfold mZ. rewrite <-Z.mul_assoc,<-Z.pow_add_r by lia.
 rewrite Z.sub_add. rewrite A,p4_eq,Q,Z.pow_mul_l,Nat2Z.inj_add,Z.pow_add_r by lia.
 rewrite (Nat2Z.inj_mul (speed i) t),(Z.pow_mul_r 4 (Z.of_nat (speed i))) by lia. ring.
Qed.
Lemma fifth_width k : (7<=k)%nat ->
 deep_div 4 (capital (profile k 1) (amount k 1)).
Proof.
 intro K. pose proof (proj1 (proj2 (first_three k K))) as V.
 pose proof (proj2 (width15 255 _ _ V) ltac:(change (256<=377)%nat;lia)) as H.
 apply Z.mod_divide in H;[|unfold mZ;apply Z.pow_nonzero;(clear;lia)].
 unfold deep_div. rewrite p4_eq. exact H.
Qed.
End lin3e644_width.

Module lin3e644_transfer.
Import Individual62 lin3e40_w4 lin3e586_orbit lin3e586_gain lin3e641_seed lin3e630_seed lin3e41_tow lin3e42_fast lin3e573_order lin3e584_row
 lin3e641_shift lin3e644_floor lin3e644_width lin3e641_band lin3e587_edge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e302_pure.factor lin3e27_geo.lamNext lin3e39_inst.lamT lin3e39_inst.kapT lin3e305_room.row_scale lin3e549_second.basePrice
 lin3e547_product.startMass lin3e39_inst.lam3 lin3e566_law.thirdBase lin3e570_row.rowPrice lin3e566_weight.childWeight lin3e584_plan.amount.
Definition provision k z r a :=
 let d:=profile k z in let i:=S (rowIndex z) in
 rowCredit k i d r a /\ deep_div i (capital d r) /\ (dlo d<=r)%Z.
Lemma provision_bounds k z r a :
 6<=k -> provision k z r a -> LvD (profile k z) ->
 lin3e587_edge.inRange (profile k z) r (bound_age a).
Proof.
 intros K (C & _ & L) D. split;[exact L|].
 exact (credit_high k _ _ _ _ _ ltac:(lia) C D eq_refl (le_n _)).
Qed.
End lin3e644_transfer.

Module lin3e644_row.
Import Individual62 lin3e39_inst lin3e38_lvl lin3e630_seed lin3e41_tow lin3e42_fast lin3e573_order lin3e584_row lin3e641_shift lin3e641_begin
 lin3e622_link lin3e584_plan lin3e591_transfer lin3e591_orbit lin3e592_base lin3e592_gain lin3e591_adjust lin3e591_tests lin3e267_law lin3e644_width
 lin3e644_transfer lin3e644_coeff lin3e616_small lin3e597_cut lin3e568_lead lin3e550_first lin3e537_cross.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lamNext kapT lin3e305_room.row_scale lin3e549_second.basePrice lin3e547_product.startMass lam3 lin3e566_law.thirdBase capital
 lin3e570_row.rowPrice lin3e566_weight.childWeight lamT lin3e302_pure.factor profile amount adjustment.
Definition rowFacts k z r a A :=
 provision k z r a /\ coeff z A /\
 forall t,60<=k -> roomAt k t ->
 offsetAt t (lamT (S (rowIndex z))) (capital (profile k z) r) (A*impulse k).
Lemma facts_first k a :
 k=a+7 -> rowFacts k 1 (amount k 1) a (adjustment 1).
Proof.
 intro E. assert (K:7<=k) by lia.
 destruct (first_three k K) as (L & _ & _ & F).
 split.
 - exact (conj (fifth_credit k a E) (conj (fifth_width k K) (proj1 (proj1 (lone_range _ _ (F 0 ltac:(lia))))))).
 - split.
   + split;[split;[exact (proj1 (square_adjustment 1))|apply Z.le_refl]|].
     exact (conj (adjustment_fifteen 1) (start_div 1)).
   + intros t U [J V].
     destruct (first_price k ltac:(lia)) as (x & X & _).
     destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
     pose proof (strict_limit k x y ltac:(lia) X Y ltac:(pose proof (far_price k x U X);lia)) as A.
     pose proof (account_offset k x y t 1 U X A J V) as H.
     pose proof (link_next k 0 21 3 _ (start_link k x y (PeanoNat.Nat.lt_le_incl _ _ K) X Y) L ltac:(lia)) as M.
     rewrite (proj2 (proj2 (proj2 M))) in H. exact H.
Qed.
Local Transparent profile.
End lin3e644_row.

Module lin3e645_res.
Import List Arith Lia ZArith NArith Individual62 ES_v3 lin3e267_class lin3e35_kap lin3e41_tow lin3e267_law lin3e570_row lin3e573_order lin3e579_speed
 lin3e9_inv lin3e27_geo lin3e39_inst lin3e555_order lin3e579_sync lin3e644_width ListNotations.
Local Open Scope nat_scope.
Lemma div_residue k i cl h a b w r v j :
 let d:=descriptor k i cl h a b w in
 3<=k -> 2*S j<=PbK k -> LvD d ->
 deep_div (S i) (capital d r) ->
 S j<=speed (S i)*(v-v/2)+2*speed (S i) ->
 (rowPrice d r v mod mZ j=residue k j i)%Z.
Proof.
 intros d K J D V A. unfold residue. apply (cancel_value d _ _ _ (scale_even (S i))).
 - unfold capital,vL. rewrite Z.add_comm. exact (res_tower k j (S i) K J).
 - change ((capital d (valueAt d r v (v/2))) mod mZ j=0)%Z.
   rewrite mass_mark by (exact D || (pose proof (Nat.Div0.mul_div_le v 2);lia)).
   unfold gainAt. rewrite <-Z.mul_assoc.
   pose proof (div_width (S i) _ (v-v/2) j V A) as B.
   change ((dlam d^Z.of_nat (v-v/2)*capital d r) mod mZ j=0)%Z in B.
   rewrite Z.mul_mod,B,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos j);lia). reflexivity.
Qed.
End lin3e645_res.

Module lin3e645_bill.
Import Individual62 lin3e267_class lin3e35_kap lin3e38_lvl lin3e41_tow lin3e581_range lin3e267_law lin3e271_full lin3e272_residue lin3e570_block
 lin3e570_row lin3e570_slots lin3e573_land lin3e573_order lin3e579_speed lin3e580_sound lin3e581_gate lin3e9_inv lin3e644_width lin3e645_res.
Local Open Scope nat_scope.
Theorem wide_hit k i cl h a b w r u :
 let d:=descriptor k i cl h a b w in let j:=childH k i in
 6<=k -> 2<=i -> 2*S j<=PbK k -> j<=PL k 2 -> LvD d ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 (0<=hitAt d r u)%Z ->
 deep_div (S i) (capital d r) -> S j<=speed (S i)*(S u-S u/2)+2*speed (S i) ->
 allGate (2*S (dP d)+2) j j 0 (Z.to_N (hitAt d r u) mod 4^N.of_nat (S j))=true.
Proof.
 intros d j K I0 H J D F G X V0 A.
 assert (L:forall v,S u<=v -> (rowPrice d r v mod mZ j=residue k j i)%Z).
 { intros v V. apply (div_residue k i cl h a b w r v j ltac:(lia) H D V0).
     eapply Nat.le_trans;[exact A|]. apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l.
     pose proof (Nat.div_mod (S u) 2 ltac:(lia)).
     pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)).
     pose proof (Nat.Div0.mul_div_le v 2). lia. }
 assert (E:(hitAt d r u mod mZ j=bill k i mod mZ j)%Z).
 { unfold hitAt,feeAt.
   rewrite (train_price d _ _ D (proj1 (price_bounds _ _ _ F)) (proj1 (price_bounds _ _ _ G))).
   exact (collision_residue k i j _ _ _ ltac:(lia) H J (L _ (le_n _)) (L (S (S u)) ltac:(lia))). }
 assert (Y:(Z.to_N (bill k i mod mZ j)=(Z.to_N (hitAt d r u) mod 4^N.of_nat (S j)))%N).
 { rewrite <-E. apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact X;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 rewrite <-Y. exact (bill_gate k i K I0).
Qed.
End lin3e645_bill.

Module lin3e645_formula.
Import Individual62 lin3e267_law lin3e35_kap lin3e38_lvl lin3e39_inst lin3e41_tow lin3e555_order lin3e572_depth lin3e573_order lin3e579_capital
 lin3e579_speed lin3e584_row lin3e588_cost lin3e591_mark lin3e591_orbit lin3e9_inv lin3e9_unit lin3e591_hit lin3e229_hit lin3e271_full lin3e570_block
 lin3e570_row lin3e570_slots lin3e573_land lin3e581_range lin3e493_match lin3e644_row lin3e644_coeff.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Section VariablePrice.
Variable coefAt : nat -> Z.
Hypothesis coef_ok : forall z, coeff z (coefAt z).
Definition markFactor z u j :=
 gainAt (lamT (S (rowIndex z))) u j*coefAt z.
Lemma center_offset k r a z u j h :
 (60<=k)%nat -> rowFacts k z r a (coefAt z) ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 (j<=u)%nat ->
 exists q,15*(cT k (S (rowIndex z))-valueAt (profile k z) r u j)=
   markFactor z u j*impulse k+q*mZ h.
Proof.
 intros K T J H Z0 L.
 pose proof (proj2 (proj2 T) h K (conj J H)) as E. cbv beta iota zeta delta [cash desc base rowAt] in E.
 assert (B:(2*S h<=PbK k)%nat) by (unfold PbK;lia).
 set (i:=S (rowIndex z)) in *.
 unfold markFactor. fold i. rewrite <-Z.mul_assoc.
 apply (center_mark (lamT i) (kapT k i) _ _ _ _ h (scale_even i) (res_tower k h i ltac:(lia) B)).
 exact (gain_offset (profile k z) r _ _ _ (coefAt z*impulse k)
        (proj1 (profile_ok k z K Z0)) L E).
Qed.
Theorem marker_formula k r a z u j h :
 (60<=k)%nat -> rowFacts k z r a (coefAt z) ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 (j<=u)%nat ->
 let i:=rowIndex z in let d:=profile k z in
 exists q,15*(AP (dP d)-(valueAt d r u j-3))=
   15*target k i+markFactor z u j*impulse k+q*mZ h.
Proof.
 intros K T J H Z0 L i d.
 destruct (center_offset k r a z u j h K T J H Z0 L) as [q T0].
 destruct (small_target k h i ltac:(lia) ltac:(unfold PbK;lia) ltac:(lia)) as [b U].
 unfold yT in U. change (AP (dP d)-(cT k (S i)-3)=target k i+b*mZ h) in U.
 fold i d in T0. exists (15*b+q).
 rewrite Z.mul_add_distr_r,<- (Z.mul_assoc 15 b (mZ h)). lia.
Qed.
Definition pairFactor z u :=
 markFactor z (S u) (S u/2)+4*markFactor z (S (S u)) (S (S u)/2).
Theorem hit_formula k r a z u h :
 let d:=profile k z in
 (60<=k)%nat -> rowFacts k z r a (coefAt z) ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 exists q,15*hitAt d r u=15*bill k (rowIndex z)+pairFactor z u*impulse k+q*mZ h.
Proof.
 intros d K T J H Z0 F G.
 destruct (profile_ok k z K Z0) as [D R].
 destruct (marker_formula k r a z (S u) (S u/2) h K T J H Z0
    ltac:(pose proof (Nat.Div0.mul_div_le (S u) 2);lia)) as [q Q].
 destruct (marker_formula k r a z (S (S u)) (S (S u)/2) h K T J H Z0
    ltac:(pose proof (Nat.Div0.mul_div_le (S (S u)) 2);lia)) as [p B].
 destruct (window_multiple k h (rowIndex z) ltac:(lia) ltac:(lia)) as [w W].
 unfold hitAt,feeAt.
 rewrite (train_price d _ _ D (proj1 (price_bounds _ _ _ F)) (proj1 (price_bounds _ _ _ G))).
 rewrite hit_closed by exact (proj1 R).
 exact (combine_markers _ _ _ _ _ _ _ _ _ _ _ _ (proj1 R) W Q B).
Qed.
Definition deltaAt z u j := markFactor z u j/15.
Definition corrected k z u j := target k (rowIndex z)+deltaAt z u j*impulse k.
Definition lastShift k z u := corrected k z u (u/2).
Definition correctedHit k z u := lastShift k z (S u)+4*lastShift k z (S (S u))+19.
Lemma divisible_coef z : (15|coefAt z).
Proof. exact (proj1 (proj2 (coef_ok z))). Qed.
Lemma delta_exact z u j :
 markFactor z u j=15*deltaAt z u j.
Proof.
 unfold deltaAt. assert (H:(15|markFactor z u j)).
 { unfold markFactor. apply Z.divide_mul_r,divisible_coef. }
 destruct H as [a E]. rewrite E,Z.div_mul by lia. ring.
Qed.
Theorem plain_marker k r a z u j h :
 (60<=k)%nat -> rowFacts k z r a (coefAt z) ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 (j<=u)%nat ->
 let d:=profile k z in let v:=valueAt d r u j in
 v mod mZ h=(AP (dP d)+3-corrected k z u j) mod mZ h.
Proof.
 intros K T J H Z0 L d v.
 destruct (marker_formula k r a z u j h K T J H Z0 L) as [q E].
 fold d v in E. rewrite delta_exact,<-Z.mul_assoc in E.
 apply (cancel15 _ _ _ q). unfold corrected. lia.
Qed.
Theorem plain_hit k r a z u h :
 let d:=profile k z in
 (60<=k)%nat -> rowFacts k z r a (coefAt z) ->
 (2*S h<=P0K k)%nat -> (h<PL k 2)%nat -> (z<=k)%nat ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 hitAt d r u mod mZ h=correctedHit k z u mod mZ h.
Proof.
 intros d K T J H Z0 F G.
 destruct (hit_formula k r a z u h K T J H Z0 F G) as [q E].
 fold d in E. unfold pairFactor in E. rewrite !delta_exact in E.
 symmetry. apply (cancel15 _ _ _ q).
 unfold correctedHit,lastShift,corrected,bill in *.
 rewrite Z.mul_sub_distr_l,E. ring.
Qed.
End VariablePrice.
End lin3e645_formula.

Module lin3e762_edge.
Import lin3e617_path lin3e20_zone lin3e41_tow lin3e42_fast lin3e584_row lin3e584_plan lin3e550_first lin3e583_four lin3e637_depth lin3e640_stop
 lin3e684_depth.
Local Open Scope nat_scope.
Local Opaque amount altitude profile dP Pnx.
Definition originD k z := profile k (S z).
Definition originR k z := amount k (S z).
Definition priceGuard k D z :=
 (exists x,firstPrice k x /\ lin3e617_path.clockAt D 10<=x) /\ lin3e617_path.due D 10 /\
 lastPrices (originD k z) (originR k z) 3.
Lemma both_regular k i : 6<=k ->
 RegA (dP (profile k i)) /\ RegA (Pnx (dP (profile k i))).
Proof.
 intro K. rewrite price_at. split;[apply regA_PL;lia|exact (regA_PL k (S (4+i)) ltac:(lia))].
Qed.
End lin3e762_edge.
