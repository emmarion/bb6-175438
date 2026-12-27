(* 39 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d31_to_e16_pi e105_to_e608_balance e110_to_h08_path e138_to_e758_atom e17_to_f74_low
 e184_to_e227_upper e197_to_e213_contact e208_to_e371_end e213_to_e220_choice e221_to_e613_wide e224_to_e483_uniform e229_to_e233_mark
 e229_to_e302_slope e229_to_e549_four e22_to_e55_even e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes
 e252_to_e391_range e267_to_e581_range e27_to_e28_merge e27_to_e38_up e290_to_e549_weight e30_to_e40_chk e313_to_e593_input e343_to_e695_law
 e38_to_e579_speed e39_to_e523_paid e39_to_w08_pow e437_to_e566_core e491_to_e706_join e499_to_e512_hit e503_to_e538_tests e505_to_e537_single
 e516_to_e715_compare e522_to_e566_weight e527_to_e595_birth e52_to_e53_q3 e536_to_e564_small e544_to_h24_row e547_to_h17_limit e549_to_i12_two
 e54_to_e59_chain e565_to_exv_law e569_to_e597_land e570_to_e617_path e573_to_e579_late e577_block_to_depth e609_to_e621_frozen e74_to_e196_spill
 e83_to_e89_tokj e84_to_zq_form e93_to_e612_life h20_to_h30_restart m1_to_m2_reent.
From L3 Require lin3e577_embed lin3h40_route.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e409_rows.
Import lin3b2_rle lin3c3_marker lin3e279_rows lin3e25_body lin3e197_span lin3e366_train lin3e93_sweep.
Local Open Scope nat_scope.
Lemma finite_after h : Fin (mk6 *> lin3e197_span.behind h 0 0inf).
Proof.
 apply Fin_app. unfold lin3e197_span.behind. apply Fin_pow. apply Fin_trainR.
 apply Fin_app. apply Fin_pow. apply Fin_app. apply Fin_pow. exists (@nil run);reflexivity.
Qed.
Local Opaque lin3e230_cost.thirdGap lin3e276_trail.left_labels lin3e276_enter.measured_child lin3e258_forecast.forecast lin3e223_place.bigToken.
End lin3e409_rows.

Module lin3e572_nine.
Import lin3e20_zone lin3e297_threshold lin3e536_flow lin3e42_fast lin3e525_tick lin3e558_action lin3e572_start.
Local Open Scope nat_scope.
Lemma new_single P p v :
 RegA P -> narrowSeed (Pnx P) v -> actionAt (Pnx P) v false p [] false p (singleton (Pnx P) v).
Proof.
 intros R [B _]. pose proof (proj2 (costs_positive _ (proj2 (proj2 R)))).
 apply onward. apply RiseTop;[unfold Pnx;lia|lia|lia].
Qed.
End lin3e572_nine.

Module lin3e597_bound.
Import lin3e27_geo lin3e523_paid lin3e530_ledger lin3e39_inst lin3e550_gain lin3e550_first lin3e40_l3 lin3e554_source lin3e554_guard lin3e555_age
 lin3e565_seed lin3e565_tail lin3e40_w4 lin3e566_law lin3e252_formula lin3e252_range lin3e236_deposit lin3e252_tiny lin3e567_age lin3e597_order
 lin3e597_cut lin3e597_mass lin3e596_price lin3e576_gain.
Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3
 kap3K lin3e553_scan.upperAmount lin3e549_normal.regularPrice upperValue ageValue lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL
 lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save lin3e252_amount.budget4 lamT kapT.
Lemma cheap_regular k x h j :
 (6<=k)%nat -> firstPrice k x -> (j<=h)%nat -> (h+j<thirdLength x)%nat ->
 thirdMarker k h j<=thirdValue k (h+j).
Proof.
 intros K X J H. pose proof third_growth as L.
 assert (M:3<=lamT 2) by (vm_compute;discriminate).
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (proj2 (band_regular k x K X))
   (unused_gain _ h j M J)) as E.
 rewrite <-(gain_regular k x h j K X ltac:(lia) J),<-scaled_mass in E.
 fold (inputAt (lamT 2) (kapT k 2) (thirdValue k 0) (h+j)) in E.
 rewrite <-(iter_regular k x (h+j) K X H) in E.
 unfold vL in E. apply (proj2 (Z.mul_le_mono_pos_l _ _ (lamT 2-1) ltac:(lia))).
 exact (proj2 (Z.add_le_mono_r _ _ _) E).
Qed.
Lemma space_regular k x a b :
 (6<=k)%nat -> firstPrice k x -> (a+b+10<x /\ b<=a+10)%nat ->
 tiny4 k (ageValue k a b).
Proof.
 intros K X [H J]. pose proof (kap3_positive k ltac:(lia)) as C.
 assert (A:0<=ageValue k a b).
 { pose proof (regular_order k 0 0 (a+b) b K ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
   rewrite !age_at in E by lia. replace (a+b-b)%nat with a in E by lia.
   pose proof (proj1 (first_band k K)) as B. unfold lo3K in B.
   change (initialUpper k<=ageValue k a b) in E. lia. }
 split;[exact A|]. split;[exact C|]. apply (reserve4 _ _ _ (M3K k) A C).
 - change ((4^Z.of_nat (front3 k)-(12*Z.of_nat (front3 k)+16))/4<=4^Z.of_nat (front3 k)).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (front3 k)) ltac:(lia)). lia.
 - set (u:=(a+b+10)%nat) in *.
   assert (U:upperValue k u b<=M3K k).
   { destruct (proj2 (regular_second k u K) (proj2 (X u) H)) as [[_ F] _].
     assert (B:(b<=u/2)%nat) by (apply Nat.div_le_lower_bound;unfold u;lia).
     exact (proj2 (proj1 (F b B))). }
   eapply Z.le_trans;[|exact (vL_mono' lam3 (proj1 high_scale) _ _ _ U)].
   rewrite age_at by (unfold u;lia). rewrite !age_mass.
   replace (Z.of_nat (u-b)) with (10+Z.of_nat a) by (unfold u;lia).
   rewrite Z.pow_add_r by lia. apply Z.eq_le_incl;ring.
Qed.
Theorem value_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (14+4*h<x)%nat ->
 thirdValue k h<=M4K k.
Proof.
 intros K X H. pose proof (third_tail x ltac:(lia)) as T. unfold thirdDate in T.
 rewrite (budget_regular k x h K X ltac:(lia)).
 exact (proj2 (proj1 (fourth_range k _ ltac:(lia)
    (space_regular k x (3+2*h) (1+2*h) K X ltac:(lia))))).
Qed.
Local Open Scope nat_scope.
Theorem minimum_regular k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y -> x<=14+6*y.
Proof.
 intros K X (_ & H & F). apply Nat.le_ngt. intro L.
 pose proof (third_tail x ltac:(lia)) as T. unfold thirdDate in T.
 pose proof (Nat.Div0.mul_div_le y 2).
 apply (Nat.lt_irrefl y). assert (U:y<thirdLength x) by lia. apply (proj1 (F y U)). apply (proj2 (priced_regular k x y K X U)).
 exact (Z.le_trans _ _ _ (cheap_regular k x y (y/2) K X ltac:(lia) ltac:(lia))
    (value_regular k x (y+y/2) K X ltac:(lia))).
Qed.
End lin3e597_bound.

Module lin3e576_lower.
Import lin3e550_first lin3e565_seed lin3e565_tail lin3e568_lead lin3e568_cut lin3e568_bound lin3e576_gain.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e562_history.lastAt
 lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill lin3e252_amount.budget4 lin3e39_inst.lamT
 lin3e39_inst.kapT lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Theorem third_interval k x y :
 60<=k -> firstPrice k x -> firstThird k x y ->
 3332<=y /\ x<=14+6*y /\ (1201*Z.of_nat (y-1)<300*Z.of_nat x)%Z.
Proof.
 intros K X Y. pose proof (lin3e597_bound.minimum_regular k x y ltac:(lia) X (lin3e597_cut.below_length _ _ _ Y)) as L.
 split;[pose proof (far_price k x K X);lia|].
 exact (conj L (lead_at_cut k x y K X Y)).
Qed.
End lin3e576_lower.

Module lin3e577_third.
Import lin3e42_fast lin3e550_first lin3e437_six lin3e554_source lin3e564_request lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e572_step
 lin3e573_order lin3e573_guard lin3e574_hit lin3e575_land lin3e568_cut lin3e567_exact lin3e577_depth lin3e577_embed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e562_history.lastAt
 lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill lin3e252_amount.budget4 lin3e39_inst.lamT
 lin3e39_inst.kapT lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Definition thirdWide k x i m :=
 wideGuard (highD k) (nextBase (secondD k) (initialUpper k)) i (thirdLength x) m (riseHeight k).
End lin3e577_third.

Module lin3e578_four.
Import Individual62 lin3e39_inst lin3e550_first lin3e437_six lin3e554_source lin3e565_tail lin3e566_law lin3e568_cut lin3e572_step lin3e572_depth
 lin3e572_real lin3e577_depth lin3e267_class lin3e573_guard lin3e574_hit lin3e576_lower lin3e577_third.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lam3 kap3K lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Transparent lin3e257_exit.exitR.
Definition fourthData k y := rowDataOf (d5K k 0 0 0)
  (nextBase (highD k) (thirdValue k 0)) (thirdLength y) (nextHeight k).
Definition prependRows k x (rows:nat->rowData) l :=
 match l with 0=>secondData k x | 1=>thirdData k x | S (S j)=>rows j end.
End lin3e578_four.

Module lin3e597_link.
Import lin3e41_tow lin3e39_inst lin3e42_fast lin3e35_kap lin3e273_local lin3e550_first lin3e41_fin lin3e514_deficit lin3e437_six lin3e554_source
 lin3e521_scale lin3e564_request lin3e565_seed lin3e566_core lin3e565_tail lin3e40_w4 lin3e566_law lin3e572_step lin3e572_real lin3e573_order
 lin3e573_guard lin3e574_hit lin3e576_mixed lin3e577_depth lin3e577_embed lin3e577_third lin3e597_cut lin3e597_fund lin3e597_bound lin3e597_land
 lin3e573_scan lin3e267_class lin3e578_four.
Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3
 kap3K lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap lin3e257_div.bill
 lin3e227_upper.tollL lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save lin3e252_amount.budget4 lamT kapT.
Lemma space_third k : 6<=k ->
 spacing (thirdSize k) (riseHeight k) /\ S (thirdSize k)+2<=riseHeight k.
Proof.
 intro K. pose proof (start_spacing k) as R.
 destruct (spacing_step _ _ R) as (A & _ & F).
 unfold thirdSize,riseHeight. split;[apply F|lia].
 rewrite exponent_distance. unfold P0K. lia.
Qed.
Lemma regular_allow4 k w x g :
 6<=k -> lin3e273_local.landing (d4K k w w 0) x g -> allows (highD k) x g.
Proof.
 intros K A. exists (d4K k w w 0). split;[exact (lvg4_K k ltac:(lia))|].
 cbv beta iota zeta delta [highD d4K dP dlam dkap dcl dlo dM dD0].
 do 7 (split;[reflexivity|]). exact A.
Qed.
Theorem regular_gate4 k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 combinedGate (highD k) (thirdValue k 0).
Proof.
 intros K X Y. pose proof (minimum_regular k x y ltac:(lia) X Y) as U.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as Size0. pose proof (proj1 (proj2 Y)) as Bound0.
 split;[intros u H;exact (proj2 (fund_regular k x y u ltac:(lia) X Y ltac:(lia)) ltac:(lia))|].
 destruct (regular_landing4 k x y 1 K X Y ltac:(lia) eq_refl) as [w W].
 split;[exact (regular_allow4 k w _ _ K W)|].
 exact (proj2 (regular_bounds4 k x y 1 K X Y ltac:(lia))).
Qed.
Theorem regular_guard4 k x y i m :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 (thirdWide k x i m <-> nextHeight k+3<=i /\ thirdDate m<=y).
Proof.
 intros K X Y. pose proof (proj1 (proj2 Y)) as L0. unfold thirdWide. rewrite (start_regular k x ltac:(lia) X). split.
 - intros (_ & _ & _ & A & F & G & D & Cap). split;[exact Cap|].
   apply Nat.le_ngt. intro U.
   pose proof (wide_funded (highD k) (thirdValue k 0) m (conj A (conj F G)) y
     ltac:(unfold thirdDate,maxAge in *;lia)) as B.
   exact (Nat.lt_irrefl y (proj1 (fund_regular k x y y ltac:(lia) X Y ltac:(lia)) B)).
 - intros [Cap H].
   split;[exact (regA_PL k 3 ltac:(lia))|]. split;[exact (proj1 (space_third k K))|].
   split;[exact (third_spare k)|]. split;[exact (proj1 (lone_funded _ _) (proj2 (fund_regular k x y 0 ltac:(lia) X Y ltac:(pose proof (proj1 Y);lia)) (proj1 Y)))|].
   split;[exact (regular_gate4 k x y K X Y)|].
   split;[|exact (conj (Nat.le_trans _ _ _ H L0) Cap)].
   intros l L. assert (U:localDate l+3<y) by (unfold thirdDate,localDate in *;lia).
   split.
   + intros u B. exact (proj2 (fund_regular k x y u ltac:(lia) X Y ltac:(lia)) ltac:(lia)).
   + assert (M:localDate l mod 4=1).
     { symmetry. apply (Nat.mod_unique _ _ (1+l));unfold localDate;lia. }
     destruct (regular_landing4 k x y (localDate l) K X Y U M) as [w W].
     exact (regular_allow4 k w _ _ K W).
Qed.
Lemma regular_third_link k x y i :
 6<=k -> firstPrice k x -> thirdLimit k x y -> nextHeight k+3<=i ->
 wideLink i (thirdData k x) (fourthData k y).
Proof.
 intros K X Y Cap.
 destruct (ch45_K k 0 0 0 0 0 0 ltac:(lia)) as (P & B & C & _).
 split.
 - split;[exact P|]. split;[exact B|]. rewrite kapLv_unf. exact C.
 - split.
   + change (nextBase (highD k) (thirdValue k 0)=nextBase (highD k)
       (nextBase (secondD k) (initialUpper k))).
     rewrite (start_regular k x ltac:(lia) X). reflexivity.
   + split;[reflexivity|]. pose proof (minimum_regular k x y ltac:(lia) X Y).
     pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as Size0.
     exact (proj2 (regular_guard4 k x y i (thirdLength y) K X Y)
       (conj Cap (proj1 (third_tail y ltac:(lia))))).
Qed.
End lin3e597_link.

Module lin3e576_reset.
Import lin3e20_zone lin3e521_scale lin3e564_request lin3e565_seed lin3e573_guard.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e562_history.lastAt
 lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill lin3e252_amount.budget4 lin3e39_inst.lamT
 lin3e39_inst.kapT lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma next_spare k : 60<=k -> riseHeight k<=nextHeight k.
Proof.
 intro K. pose proof (proj1 (lin3e597_link.space_third k ltac:(lia))) as S0.
 pose proof (proj1 (spacing_step _ _ S0)) as T.
 pose proof (db_scale _ _ S0). unfold nextHeight,PEof,Pnx in *. lia.
Qed.
End lin3e576_reset.

Module lin3e579_capital.
Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_tow lin3e573_order lin3e579_age lin3e577_block lin3e577_depth lin3e579_speed lin3e572_depth
 lin3e566_weight lin3e302_positive.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition cash x := capital (desc x) (base x).
Lemma linked_cash I x y :
 wideLink I x y -> 1<=limit y ->
 cash y=childWeight (dP (desc x)) (dlam (desc x)) (cash x).
Proof.
 intros ((P & L & K) & E & _ & R & _ & _ & _ & _ & B & _) U.
 pose proof (wide_ready _ _ 0 R (B 0 ltac:(lia)) (B 1 U)) as A.
 pose proof (start_mass _ _ A) as H.
 rewrite (start_payment _ _ A) in H.
 unfold cash,capital. rewrite E,L,K. exact H.
Qed.
Lemma cash_positive I x y :
 wideLink I x y -> 1<=limit y -> (0<=cash x)%Z -> (0<=cash y)%Z.
Proof.
 intros T U C. rewrite (linked_cash _ _ _ T U).
 destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & B & _).
 pose proof (proj1 (proj2 (wide_lv _ _ _ (B 0 ltac:(lia))))) as L.
 unfold childWeight.
 apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ (factor_pos _ _ L))|].
 apply Z.mul_nonneg_nonneg;[unfold muL;lia|].
 apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|exact C].
Qed.
Lemma cash_aligned I x y i :
 wideLink I x y -> 1<=limit y -> dlam (desc x)=lamT i ->
 S (dh (desc y))<=speed i*3 -> enoughAge (desc y) (base y) 0.
Proof.
 intros T U L H. unfold enoughAge. rewrite Z.pow_0_r,Z.mul_1_l.
 change ((cash y mod mZ (dh (desc y)))%Z=0%Z).
 rewrite (linked_cash _ _ _ T U),L. unfold childWeight.
 pose proof (scale_age i 3 (dh (desc y)) (cash x) H) as F.
 rewrite Z.mul_mod,(Z.mul_mod (muL _) _ _) by (pose proof (mZ_pos (dh (desc y)));lia).
 change (Z.of_nat 3) with 3%Z in F. rewrite F,Z.mul_0_r,Zmod_0_l,Z.mul_0_r,Zmod_0_l. reflexivity.
Qed.
End lin3e579_capital.

Module lin3e579_compact.
Import lin3e41_tow lin3e565_seed lin3e521_scale lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition roomFor d p i n m :=
 spacing (dP d) p /\ p+6<=PEof (dP d) /\ thirdDate m<=n /\ dvHeight (dP d) p+3<=i.
End lin3e579_compact.

Module lin3e579_tower.
Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_tow lin3e573_order lin3e579_class lin3e579_age lin3e267_class lin3e267_law lin3e35_kap
 lin3e579_speed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque kapT lamT cT.
Lemma generated_class k i cl h a b w :
 3<=k -> 2*S h<=PbK k -> compatible (descriptor k i cl h a b w).
Proof.
 intros K H.
 unfold compatible,capital,vL. cbv beta iota zeta delta [descriptor dlam dkap dh dc residue].
 split;[exact (scale_even _)|].
 split;[apply Z.mod_pos_bound,mZ_pos|].
 rewrite Z.add_comm. exact (res_modc _ _ _ _ (mZ_pos _) (res_tower k h (S i) K H)).
Qed.
Theorem generated_alignment k i cl h a b w r u :
 let d:=descriptor k i cl h a b w in
 3<=k -> 2*S h<=PbK k -> LvD d ->
 S h<=speed (S i)*(u-u/2) -> alignedScan d r u.
Proof.
 intros d K H D A. apply (proj2 (youngest d r u D (generated_class k i cl h a b w K H))).
 exact (scale_age (S i) (u-u/2) h (capital d r) A).
Qed.
End lin3e579_tower.

Module lin3e581_tests.
Import lin3e41_tow lin3e573_order lin3e570_row lin3e579_age lin3e573_scan lin3e573_land lin3e42_fast lin3e579_late lin3e579_speed lin3e579_tower
 lin3e267_class lin3e35_kap lin3e38_lvl lin3e581_range lin3e581_paid.
Local Open Scope Z_scope. Local Open Scope N_scope. Local Open Scope nat_scope.
Definition fundedTests d r m :=
 priceRange d r m /\
 (forall u,u<=maxAge m -> individualTests d r u) /\
 (forall l,l<=S m -> accepts (dP d) (hitAt d r (1+4*l))).
Definition earlyOnly d r m s h j :=
 (forall u,u<=maxAge m -> s*(u-u/2)<S h -> individualTests d r u) /\
 (forall l,l<=S m -> s*(1+2*l)<S j -> accepts (dP d) (hitAt d r (1+4*l))).
Theorem funded_iff k i cl h a b w r m :
 let d:=descriptor k i cl h a b w in
 let j:=childH k i in
 6<=k -> 2<=i -> j<=PL k 2 -> 2*S h<=PbK k -> 2*S j<=PbK k -> LvD d -> RegA (dP d) ->
 (0<=capital d r)%Z ->
 (fundedTests d r m <-> priceRange d r m /\ earlyOnly d r m (speed (S i)) h j).
Proof.
 intros d j K I0 U0 H J D R B. split.
 - intros (P & A & F). exact (conj P (conj (fun u U _=>A u U) (fun l L _=>F l L))).
 - intros (P & A & F).
   assert (T:forall u,u<=maxAge m -> individualTests d r u).
   { intros u U. destruct (lt_dec (speed (S i)*(u-u/2)) (S h)) as [L|L];[exact (A u U L)|].
     exact (aligned_tests d r m u D eq_refl R B P U
        (generated_alignment k i cl h a b w r u ltac:(lia) H D ltac:(lia))). }
   split;[exact P|]. split;[exact T|].
   intros l L. destruct (lt_dec (speed (S i)*(1+2*l)) (S j)) as [Y|Y];[exact (F l L Y)|].
   assert (Fund:forall v,S (1+4*l)<=v<=1+4*l+3 -> rowFund d r v).
   { intros v U. assert (V:v<=maxAge m) by (unfold maxAge;lia).
     exact (fund_range d r m v D R B P V (T v V)). }
   exists j,j,0. apply (paid_hit k i cl h a b w r (1+4*l) K I0 J U0 D
     (Fund (S (1+4*l)) ltac:(lia)) (Fund (S (S (1+4*l))) ltac:(lia)) (proj1 (row_hit d r _ R B Fund))).
   replace (S (1+4*l)-S (1+4*l)/2) with (1+2*l) by
       (pose proof (Nat.div_mod (S (1+4*l)) 2 ltac:(lia));
        pose proof (Nat.mod_upper_bound (S (1+4*l)) 2 ltac:(lia));lia). lia.
Qed.
Theorem mature_tests k i cl h a b w r m :
 let d:=descriptor k i cl h a b w in let j:=childH k i in
 6<=k -> 2<=i -> j<=PL k 2 -> 2*S h<=PbK k -> 2*S j<=PbK k ->
 LvD d -> RegA (dP d) -> (0<=capital d r)%Z ->
 enoughAge d r 0 -> S j<=speed (S i) ->
 (fundedTests d r m <-> priceRange d r m).
Proof.
 intros d j K I0 U H J D R B F A.
 unfold d. rewrite (funded_iff k i cl h a b w r m K I0 U H J D R B).
 split;[intros [Y _];exact Y|]. intro Y. split;[exact Y|]. split.
 - intros u S0 _. apply (aligned_tests d r m u D eq_refl R B Y S0).
   apply (proj2 (youngest d r u D (generated_class k i cl h a b w ltac:(lia) H))).
   exact (age_grows _ _ _ _ (Nat.le_0_l _) F).
 - intros l _ V0. pose proof (Nat.mul_le_mono_l 1 (1+2*l) (speed (S i)) ltac:(lia)). lia.
Qed.
End lin3e581_tests.

Module lin3e583_four.
Import lin3e20_zone lin3e229_hit lin3e230_cost lin3e41_tow lin3e42_fast lin3e34_tr lin3e525_tick lin3e526_scan lin3e520_gaps lin3e521_scale
 lin3e558_quiet lin3e558_chain lin3e560_gap lin3e564_small lin3e570_row lin3e570_quiet lin3e570_slots lin3e572_short lin3e281_clear lin3e529_join
 lin3e582_route lin3e582_flow lin3e582_path lin3e552_scan lin3e93_sweep.
Local Open Scope nat_scope.
Definition initialBill d r :=
 (forall h,1<=h<=4 -> rowFund d r h) /\
 route (dP d) (rowPrice d r 4) (feeAt d r 1) /\
 (4*hitValue (dP d) (rowPrice d r 4) (Z.of_N (feeAt d r 1))<=p4 (2*S (dP d)+2))%Z.
Lemma route_choice d r rs x g gf p :
 let P:=dP d in
 5<=P -> scanned d r rs -> lastPaid P r rs=x -> (4100<=g)%N -> route P x g ->
 (4*hitValue P x (Z.of_N g)<=p4 (2*S P+2))%Z ->
 (0<=thirdGap P gf /\ 2*thirdGap P gf<p4 (S (Pnx P)))%Z -> spacing P p ->
 exists w, routeAt P r true (dbHeight P p) [lvOf P (rs,sixGap P,Some g,Some gf)]
    false (dvHeight P p) w /\ observed P r [lvOf P (rs,sixGap P,Some g,Some gf)] w /\ w<>[] /\ tl w=[].
Proof.
 intros P U B <- F J R [A D] Size.
 set (s:=(rs,sixGap P,Some g,Some gf)).
 unfold P in J,R. rewrite (proj2 (proj2 B)) in J,R.
 assert (T:shortPath d [] s [] r).
 { split;[|exact (conj U (conj R D))]. exact (conj B (conj (conj eq_refl F) (conj J A))). }
 exists (newRows [d] [s] r (dbHeight P p)).
 split;[exact (shortAt P r d [] s [] _ eq_refl T (short_fit P p Size))|].
 split;[|split;discriminate || reflexivity].
 unfold newRows. cbn [zoneT cleared]. eapply keeping;[reflexivity|exact (proj1 B)].
Qed.
Lemma route_first d r p y :
 let P:=dP d in
 5<=P -> RegA P -> spacing P p -> initialBill d r ->
 strongPrice (dbHeight P p) y -> present d r 1 (fresh y) ->
 exists z w,rowActions P (rowIn d r) 1 3 true (dbHeight P p) (fresh y) true (dbHeight P p) z /\
   present d r 4 z /\ routeAt P (rowIn d r 4) true (dbHeight P p) z false (dvHeight P p) w /\
   observed P (rowIn d r 4) z w /\ w<>[] /\ tl w=[].
Proof.
 intros P U R S0 (F & L & B) Y A.
 destruct (row_three d r 1 (N.of_nat (y-2)) (fresh y) true (dbHeight P p)
    (fun u V=>F u ltac:(lia)) A eq_refl) as (s & W & J & T & D).
 rewrite (row_slots d r 1 _ eq_refl) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite T in Z0.
 assert (C:(4100<=feeAt d r 1)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r 4 (F 4 ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 pose proof (price_cap d r 1 (F 1 ltac:(lia))) as K.
 pose proof (low_contact P p y (rowPrice d r 1) (rowPrice d r 2) R S0 Y
    ltac:(unfold P;lia) (price_cap d r 2 (F 2 ltac:(lia)))) as X.
 destruct (route_choice d (rowIn d r 4) (rowList d r 4) (rowPrice d r 4)
    (feeAt d r 1) (savedAt d r 1 (N.of_nat (y-2))) p U Q (proj1 (price_position d r 4 M))
    C L B X S0) as (w & V & H).
 exists s,w. split;[exact W|]. split;[exact J|]. rewrite Z0. exact (conj V H).
Qed.
End lin3e583_four.

Module lin3e583_five.
Import lin3e536_flow lin3e41_tow lin3e42_fast lin3e288_class lin3e537_cross lin3e521_scale lin3e558_quiet lin3e560_gap lin3e560_bank lin3e564_receipt
 lin3e570_row lin3e570_slots lin3e570_tune lin3e570_lift lin3e571_last lin3e572_start lin3e552_scan lin3e583_pass lin3e583_chain lin3e583_four.
Local Open Scope nat_scope.
Definition routeStart d r i n p v :=
 narrowSeed (dP d) v /\
 routeCovered (dP d) (rowIn d r) i n 0 false p (singleton (dP d) v).
Lemma observed_token d r p z w :
 RegA (dP d) -> spacing (dP d) p -> present d r 4 z -> LvD d ->
 observed (dP d) (rowIn d r 4) z w ->
 priceField (dvHeight (dP d) p) w -> tl w=[] ->
 exists y,strongPrice (dvHeight (dP d) p) y /\ emptySlots d r 5 (N.of_nat (y-2)) w [].
Proof.
 intros R S0 A D V (m & y & E & B) T.
 assert (F:2*dP d+7<=dvHeight (dP d) p).
 { pose proof (proj1 (proj1 (db_scale _ _ S0))).
   pose proof (proj1 (spacing_step _ _ S0)). lia. }
 assert (H:stocked (dP d) (dM d) w).
 { pose proof (fresh_stock (dP d) (dM d) y (dvHeight (dP d) p) R (max_width d D) F (proj1 B)) as M.
   unfold stocked. rewrite E. exact M. }
 pose proof (hold_row d r 4 z w (proj1 (proj2 D)) A V H) as P.
 exists y. split;[exact B|]. exact (conj P (conj (row_clock _ _ _ _ _ P (ex_intro _ m E)) T)).
Qed.
Theorem route_five d r i n p v :
 let P:=dP d in let e:=dvHeight P p in
 5<=P -> RegA P -> spacing P p -> loneAdmission d r -> initialBill d r ->
 5<=n -> e+3<=i -> routeStart d r i n p v ->
 exists w y,strongPrice e y /\ emptySlots d r 5 (N.of_nat (y-2)) w [] /\
   routeActions P (rowIn d r) 0 5 false p (singleton P v) false e w.
Proof.
 intros P e U R S0 B F L Cap [N C].
 destruct (row_contact d r p v R S0 B N) as (u & H & A & Q).
 destruct (route_first d r p u U R S0 F H Q) as (z & w & W & D & V & O1 & J & T).
 pose proof (row_join P (rowIn d r) 0 1 3 _ _ _ _ _ _ _ _ _ A W) as Z1.
 pose proof (route_include _ _ _ _ _ _ _ _ _ _ Z1) as Z0.
 pose proof (C 4 (dbHeight P p) z e w ltac:(lia) Cap Z0 V J) as Y.
 destruct (observed_token d r p z w R S0 D (proj1 (proj1 B)) O1 (price_single _ _ Y T) T) as (y & I0 & E).
 exists w,y. split;[exact I0|]. split;[exact E|].
 apply (route_join P (rowIn d r) 0 4 1 _ _ _ _ _ _ _ _ _ Z0).
 exists false,e,w. split;[exact V|]. repeat split;reflexivity.
Qed.
End lin3e583_five.

Module lin3e583_nine.
Import lin3e20_zone lin3e213_train lin3e229_hit lin3e230_cost lin3e536_flow lin3e41_tow lin3e42_fast lin3e537_cross lin3e521_scale lin3e560_gap
 lin3e570_row lin3e570_slots lin3e570_block lin3e570_chain lin3e572_start lin3e572_short lin3e566_core lin3e572_nine lin3e582_flow lin3e583_pass
 lin3e583_lift lin3e583_block lin3e583_four lin3e583_five lin3e93_sweep.
Local Open Scope nat_scope.
Lemma route_narrow d r p y :
 let P:=dP d in let e:=dvHeight P p in let G:=N.of_nat (y-2) in
 RegA P -> spacing P p -> p+6<=PEof P -> strongPrice e y ->
 routePaid d r 0 -> routeGate d r 5 G /\ narrowSeed (Pnx P) (sentAt d r 5 G).
Proof.
 intros P e G R S0 B Y [F L].
 destruct (spacing_step P p S0) as (I0 & _ & A).
 pose proof (proj1 (proj1 (db_scale _ _ S0))) as Z0.
 destruct (price_cap d r 5 (F 5 ltac:(unfold localDate;lia))) as [X U].
 destruct (price_cap d r 6 (F 6 ltac:(unfold localDate;lia))) as [W J].
 assert (Q:(0<=hitValue P (rowPrice d r 8) (Z.of_N (feeAt d r 5)) /\
   2*hitValue P (rowPrice d r 8) (Z.of_N (feeAt d r 5))<=5*4^Z.of_nat (2*S P+2))%Z).
 { exact (conj (proj1 L) (proj1 (proj2 L))). }
 destruct (narrow_return P e y (rowPrice d r 5) (rowPrice d r 6)
    (rowPrice d r 8) (feeAt d r 5) R (A B) ltac:(unfold e;lia) Y X U W J (proj1 Q) (proj2 Q))
    as [M N].
 split;[|exact N]. split;[exact F|]. split;[exact L|].
 change (p4 (S (Pnx P))<=2*thirdGap (dP d) (savedAt d r 5 G))%Z in M.
 pose proof (four_pos (S (Pnx P))). lia.
Qed.
Theorem route_nine d r i n p v :
 let P:=dP d in let e:=dvHeight P p in
 RegA P -> spacing P p -> p+6<=PEof P -> loneAdmission d r ->
 initialBill d r -> routePaid d r 0 -> 9<=n -> e+3<=i -> routeStart d r i n p v ->
 exists z u,narrowSeed (Pnx P) u /\ overRow d r 0 z (singleton (Pnx P) u) /\
   routeActions P (rowIn d r) 0 9 false p (singleton P v) false e z.
Proof.
 intros P e R S0 H A F L B Cap T.
 assert (U:5<=P) by (pose proof (proj1 (proj1 R));lia).
 destruct (route_five d r i n p v U R S0 A F ltac:(lia) Cap T) as (w & y & Y & E & W).
 destruct (route_narrow d r p y R S0 H Y L) as [G N].
 destruct (route_four d r 5 _ w false e [] false e _ R eq_refl G E (include_action _ _ _ _ _ _ _ _ (new_single P e _ R N)))
    as (z & V & D).
 exists z,(sentAt d r 5 (N.of_nat (y-2))). split;[exact N|]. split.
 - unfold overRow. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv d r 0 L))). exact D.
 - exact (route_join P (rowIn d r) 0 5 4 _ _ _ _ _ _ _ _ _ W V).
Qed.
End lin3e583_nine.

Module lin3e583_depth.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e521_scale lin3e565_seed lin3e566_weight lin3e570_row lin3e570_ready lin3e570_chain
 lin3e572_start lin3e572_step lin3e583_pass lin3e572_depth lin3e583_block lin3e583_chain lin3e583_four lin3e583_five lin3e583_nine.
Local Open Scope nat_scope.
Definition routeGuard d r i n m p :=
 RegA (dP d) /\ spacing (dP d) p /\ p+6<=PEof (dP d) /\
 loneAdmission d r /\ initialBill d r /\
 (forall l,l<=m -> routePaid d r l) /\ thirdDate m<=n /\ dvHeight (dP d) p+3<=i.
Definition routePrefix d r p v f s e u m :=
 forall q b g t,q<=m -> routeActions (dP f) (rowIn f s) 0 q false e (singleton (dP f) u) b g t ->
 exists w,routeActions (dP d) (rowIn d r) 0 (thirdDate q) false p (singleton (dP d) v) b g w /\
   overRow d r q w t.
Theorem route_successor d f r i n m p v :
 nextRow d f -> routeGuard d r i n m p -> routeStart d r i n p v ->
 exists u,routeStart f (nextBase d r) i m (dvHeight (dP d) p) u /\
    routePrefix d r p v f (nextBase d r) (dvHeight (dP d) p) u m.
Proof.
 intros (P & L & K) (R & S0 & H & A & F & B & J & Cap) T.
 destruct (route_nine d r i n p v R S0 H A F (B 0 ltac:(lia)) ltac:(unfold thirdDate in J;lia) Cap T)
   as (z & u & N & D & V).
 assert (E:rowIn f (nextBase d r)=childClock d r).
 { unfold rowIn,childClock,childTerm,nextBase. rewrite L,K. reflexivity. }
 exists u. split.
 - unfold routeStart. rewrite P,E. split;[exact N|].
   exact (route_child d r i n m 0 false (dvHeight (dP d) p) z _ R J B D
     (route_next _ _ _ _ _ _ _ _ _ _ _ _ (proj2 T) V)).
 - unfold routePrefix. rewrite P,E. intros q b g t U W.
   destruct (route_chain d r 0 q z _ _ _ _ _ _ R (fun l I0=>B l ltac:(lia)) D W) as (w & Y & Z0).
   exists w. split;[|exact Z0].
   exact (route_join _ _ 0 9 (4*q) _ _ _ _ _ _ _ _ _ V Y).
Qed.
Definition routeFrom x i := routeStart (desc x) (base x) i (limit x) (height x).
Definition routeDepth x v q b g t :=
 routeActions (dP (desc x)) (rowIn (desc x) (base x)) 0 q false (height x)
   (singleton (dP (desc x)) v) b g t.
Definition routeLink i x y :=
 let d:=desc x in
 nextRow d (desc y) /\ base y=nextBase d (base x) /\ height y=dvHeight (dP d) (height x) /\
 routeGuard d (base x) i (limit x) (limit y) (height x).
Definition routeProjects depth x v y u :=
 forall q b g t,q<=limit y -> routeDepth y u q b g t ->
 let h:=Nat.iter depth thirdDate q in
 h<=limit x /\ exists w,routeDepth x v h b g w /\ skipn depth w=t.
Lemma route_projection_one i x y v :
 routeLink i x y -> routeFrom x i v ->
 exists u,routeFrom y i u /\ routeProjects 1 x v y u.
Proof.
 intros (D & E & H & B) T.
 destruct (route_successor _ _ _ _ _ _ _ _ D B T) as (u & U & V).
 exists u. split.
 - unfold routeFrom. rewrite E,H. exact U.
 - intros q b g t L A h. unfold routeDepth in A. rewrite E,H in A.
   destruct (V q b g t L A) as (w & W & _ & _ & R).
   split;[|exists w;exact (conj W R)].
   pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 B))))))) as G.
   change (thirdDate q<=limit x). unfold thirdDate in *. lia.
Qed.
Theorem route_projection i (rows:nat->rowData) depth v :
 (forall j,j<depth -> routeLink i (rows j) (rows (S j))) ->
 routeFrom (rows 0) i v ->
 exists u,routeFrom (rows depth) i u /\ routeProjects depth (rows 0) v (rows depth) u.
Proof.
 intros L T. induction depth as [|depth IH].
 - exists v. split;[exact T|]. intros q b g t Q A h. exact (conj Q (ex_intro _ t (conj A eq_refl))).
 - destruct (IH (fun j J=>L j ltac:(lia))) as (u & U & P).
   destruct (route_projection_one _ _ _ _ (L depth ltac:(lia)) U) as (y & Y & B).
   exists y. split;[exact Y|]. intros q b g t Q A h.
   destruct (B q b g t Q A) as (J & w & W & E).
   destruct (P (thirdDate q) b g w J W) as (F & z & Z0 & K).
   assert (I0:h=Nat.iter depth thirdDate (thirdDate q)).
   { unfold h. clear. induction depth as [|depth IH];[reflexivity|]. exact (f_equal thirdDate IH). }
   rewrite I0. split;[exact F|]. exists z. split;[exact Z0|].
   rewrite <-E,<-K. clear. revert z. induction depth as [|depth IH];intros [|a z];try reflexivity. apply IH.
Qed.
End lin3e583_depth.

Module lin3e583_link.
Import lin3e41_tow lin3e42_fast lin3e521_scale lin3e570_row lin3e566_core lin3e572_step lin3e582_route lin3e576_mixed lin3e572_depth lin3e583_depth
 lin3e577_depth lin3e573_scan lin3e579_compact lin3e581_tests lin3e573_land lin3e573_order.
Local Open Scope nat_scope.
Lemma allows_route d x g : allows d x g -> route (dP d) x g.
Proof.
 intros (f & _ & E & _ & _ & _ & _ & _ & _ & H).
 rewrite <-E. exact (old_route _ _ _ H).
Qed.
Theorem prior_link i x y : wideLink i x y -> routeLink i x y.
Proof.
 intros (P & L & K & R & S0 & H & A & (B & D & Y) & F & J).
 split;[exact P|]. split;[exact L|]. split;[exact K|]. split;[exact R|].
 split;[exact S0|]. split;[exact H|]. split;[exact A|].
 split;[exact (conj B (conj (allows_route _ _ _ D) Y))|].
 split;[|exact J]. intros l U. destruct (F l U) as [W T].
 exact (conj W (allows_route _ _ _ T)).
Qed.
Definition numericLink I x y :=
 let d:=desc x in let p:=height x in let r:=base x in let m:=limit y in
 nextRow d (desc y) /\ base y=nextBase d r /\ height y=dvHeight (dP d) p /\
 LvD d /\ RegA (dP d) /\ (0<=capital d r)%Z /\
 roomFor d p I (limit x) m /\ fundedTests d r m.
Theorem numeric_link I x y : numericLink I x y -> routeLink I x y.
Proof.
 intros (P & E & V & D & R & B & (S0 & H & J & Cap) & Y & T & A).
 set (d:=desc x) in *. set (r:=base x) in *. set (m:=limit y) in *.
 assert (F:forall u,u<=maxAge m -> rowFund d r u).
 { intros u U. exact (fund_range d r m u D R B Y U (T u U)). }
 split;[exact P|]. split;[exact E|]. split;[exact V|]. split;[exact R|].
 split;[exact S0|]. split;[exact H|].
 split;[exact (proj1 (lone_funded d r) (F 0 (Nat.le_0_l _)))|]. split.
 - split;[intros u U;apply F;unfold maxAge;lia|].
   pose proof (row_hit d r 1 R B (fun h U=>F h ltac:(unfold maxAge;lia))) as Q.
   split;[|exact (proj2 Q)].
   exact (accepted_route (dP d) _ _ Q (A 0 ltac:(lia))).
 - split;[|exact (conj J Cap)].
   intros l L. split.
   + intros u U. apply F. unfold localDate,maxAge in *;lia.
   + pose proof (row_hit d r (localDate l) R B (fun h U=>F h ltac:(unfold maxAge,localDate in *;lia))) as Q.
     pose proof (A (S l) ltac:(lia)) as W.
     replace (1+4*S l) with (localDate l) in W by (unfold localDate;lia).
     exact (accepted_route (dP d) _ _ Q W).
Qed.
End lin3e583_link.

Module lin3e584_plan.
Import lin3e41_tow lin3e572_step lin3e565_seed lin3e565_tail lin3e521_scale lin3e566_law lin3e572_depth lin3e578_four lin3e573_guard lin3e574_hit
 lin3e584_row.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint amount k z :=
 match z with
 | 0=>nextBase (highD k) (thirdValue k 0)
 | S t=>nextBase (profile k t) (amount k t)
 end.
Fixpoint altitude k z :=
 match z with
 | 0=>nextHeight k
 | S t=>dvHeight (dP (profile k t)) (altitude k t)
 end.
Definition visits D q z := Nat.iter (D-z) thirdDate q.
Definition allowance y D q z :=
 match z with 0=>thirdLength y | S _=>visits D q z end.
Definition planned k y D q z :=
 rowDataOf (profile k z) (amount k z) (allowance y D q z) (altitude k z).
Lemma initial_plan k y D q : planned k y D q 0=fourthData k y.
Proof. unfold planned. rewrite profile_zero. reflexivity. Qed.
End lin3e584_plan.

Module lin3e584_cash.
Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_tow lin3e573_order lin3e579_age lin3e572_step lin3e565_seed lin3e565_tail lin3e579_speed
 lin3e572_depth lin3e579_capital lin3e583_block lin3e583_depth lin3e566_weight lin3e302_positive lin3e578_four lin3e573_guard lin3e574_hit
 lin3e568_cut lin3e550_first lin3e576_lower lin3e437_six lin3e554_source lin3e584_plan.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma route_cash I x y :
 routeLink I x y -> 1<=limit y ->
 cash y=childWeight (dP (desc x)) (dlam (desc x)) (cash x).
Proof.
 intros ((P & L & K) & E & _ & R & _ & _ & _ & _ & B & _) U.
 pose proof (route_ready _ _ 0 R (B 0 ltac:(lia)) (B 1 U)) as A.
 pose proof (start_mass _ _ A) as H.
 rewrite (start_payment _ _ A) in H.
 unfold cash,capital. rewrite E,L,K. exact H.
Qed.
Lemma route_positive I x y :
 routeLink I x y -> 1<=limit y -> (0<=cash x)%Z -> (0<=cash y)%Z.
Proof.
 intros T U C. rewrite (route_cash _ _ _ T U).
 destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & B & _).
 pose proof (proj1 (proj2 (route_lv _ _ _ (B 0 ltac:(lia))))) as L.
 unfold childWeight.
 apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ (factor_pos _ _ L))|].
 apply Z.mul_nonneg_nonneg;[unfold muL;lia|].
 apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|exact C].
Qed.
Lemma route_aligned I x y i :
 routeLink I x y -> 1<=limit y -> dlam (desc x)=lamT i ->
 S (dh (desc y))<=speed i*3 -> enoughAge (desc y) (base y) 0.
Proof.
 intros T U L H. unfold enoughAge. rewrite Z.pow_0_r,Z.mul_1_l.
 change ((cash y mod mZ (dh (desc y)))%Z=0%Z).
 rewrite (route_cash _ _ _ T U),L. unfold childWeight.
 pose proof (scale_age i 3 (dh (desc y)) (cash x) H) as F.
 rewrite Z.mul_mod,(Z.mul_mod (muL _) _ _) by (pose proof (mZ_pos (dh (desc y)));lia).
 change (Z.of_nat 3) with 3%Z in F. rewrite F,Z.mul_0_r,Zmod_0_l,Z.mul_0_r,Zmod_0_l. reflexivity.
Qed.
Theorem initial_cash k x y I D q :
 60<=k -> firstPrice k x -> firstThird k x y -> nextHeight k+3<=I ->
 let f:=planned k y D q 0 in
 (0<=cash f)%Z /\ (S (dh (desc f))<=speed 2*3 -> enoughAge (desc f) (base f) 0).
Proof.
 intros K X Y B. rewrite initial_plan.
 pose proof (lin3e597_link.regular_third_link k x y I ltac:(lia) X (lin3e597_cut.below_length _ _ _ Y) B) as L.
 assert (H:1<=limit (fourthData k y)).
 { change (1<=thirdLength y). pose proof (proj1 (third_interval k x y K X Y)).
   pose proof (proj2 (third_tail y ltac:(lia))) as B0. unfold thirdDate in B0. lia. }
 split.
 - apply (cash_positive I _ _ L H). unfold cash.
   change (0<=capital (highD k) (nextBase (secondD k) (initialUpper k)))%Z.
   rewrite (lin3e597_fund.start_regular k x ltac:(lia) X). pose proof (proj2 (lin3e597_order.band_regular k x ltac:(lia) X)) as A. exact A.
 - apply (cash_aligned I _ _ 2 L H). reflexivity.
Qed.
End lin3e584_cash.

Module lin3e584_test.
Import lin3e41_tow lin3e573_order lin3e579_age lin3e579_speed lin3e270_range lin3e35_kap lin3e581_range lin3e581_tests lin3e584_row lin3e584_plan.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition needTests k z m :=
 let d:=profile k z in let r:=amount k z in let i:=rowIndex z in
 priceRange d r m /\
 (speed (S i)<S (childH k i) ->
   earlyOnly d r m (speed (S i)) (span k i) (childH k i)).
Definition initialCredit k z :=
 let d:=profile k z in let r:=amount k z in
 (0<=capital d r)%Z /\ (S (dh d)<=speed (rowIndex z)*3 -> enoughAge d r 0).
Theorem tests_exact k z m :
 60<=k -> z<=k -> initialCredit k z ->
 (fundedTests (profile k z) (amount k z) m <-> needTests k z m).
Proof.
 intros K H [B F]. destruct (profile_ok k z K H) as [D R].
 destruct (profile_width k z K H) as (J & U & _).
 assert (L:2*S (span k (rowIndex z))<=PbK k) by (unfold childH in J;lia).
 assert (I0:2<=rowIndex z) by (unfold rowIndex;lia).
 pose proof (funded_iff k (rowIndex z) (rowClass z) (span k (rowIndex z)) 0 0 0 (amount k z) m
    ltac:(lia) I0 U L J D R B) as T.
 fold (profile k z) in T.
 split.
 - intro A. destruct (proj1 T A) as [P E]. exact (conj P (fun _=>E)).
 - intros [P E]. destruct (lt_dec (speed (S (rowIndex z))) (S (childH k (rowIndex z)))) as [G|G].
   + exact (proj2 T (conj P (E G))).
   + assert (A:S (dh (profile k z))<=speed (rowIndex z)*3).
     { change (S (span k (rowIndex z))<=speed (rowIndex z)*3).
       unfold speed,childH in G. rewrite Nat.pow_succ_r in G by lia. unfold speed. lia. }
     exact (proj2 (mature_tests k (rowIndex z) (rowClass z) (span k (rowIndex z)) 0 0 0
       (amount k z) m ltac:(lia) I0 U L J D R B (F A) ltac:(lia)) P).
Qed.
End lin3e584_test.

Module lin3e584_pass.
Import lin3e41_tow lin3e579_age lin3e579_speed lin3e572_depth lin3e579_capital lin3e584_row lin3e584_plan lin3e584_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma take_credit k y D q z :
 let f:=planned k y D q z in
 (0<=cash f)%Z ->
 (S (dh (desc f))<=speed (rowIndex z)*3 -> enoughAge (desc f) (base f) 0) ->
 initialCredit k z.
Proof.
 intros f H A. cbv beta iota zeta delta [f cash desc base planned] in H,A.
 exact (conj H A).
Qed.
End lin3e584_pass.

Module lin3e584_space.
Import lin3e41_tow lin3e565_seed lin3e521_scale lin3e35_kap lin3e20_zone lin3e476_step lin3e514_deficit lin3e573_guard lin3e564_request lin3e584_row
 lin3e584_plan lin3e371_end lin3e366_train lin3e233_train.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma altitude_mono k z t : z<=t -> altitude k z<=altitude k t.
Proof.
 intro H. induction H as [|t H IH];[lia|].
 change (altitude k z<=dvHeight (dP (profile k t)) (altitude k t)).
 unfold dvHeight,sizeD,z3,dbHeight,endHeight. lia.
Qed.
Lemma initial_spacing k :
 60<=k -> spacing (dP (profile k 0)) (altitude k 0) /\
 PEof (dP (profile k 0))+2=altitude k 0+3*P0K k+5.
Proof.
 intro K.
 destruct (spacing_step _ _ (start_spacing k)) as (_ & A & _).
 destruct (spacing_step _ _ (proj1 (lin3e597_link.space_third k ltac:(lia)))) as (_ & B & C).
 change (spacing (Pnx (thirdSize k)) (nextHeight k) /\
    PEof (Pnx (thirdSize k))+2=nextHeight k+3*P0K k+5).
 split;[exact (C (third_spare k))|].
 change (PEof (thirdSize k)+jump_at k+1=riseHeight k+PEof (upstairs k)) in A.
 rewrite exponent_distance in A. unfold nextHeight. lia.
Qed.
Theorem depth_spacing k z :
 60<=k -> z<=k ->
 let P:=dP (profile k z) in let p:=altitude k z in
 spacing P p /\ p+6<=PEof P /\ PEof P+(z+2)=p+3*P0K k+5.
Proof.
 intros K H. pose proof (proj2 (proj2 (profile_width k z K H))) as L.
 induction z as [|z IH].
 - destruct (initial_spacing k K) as [T E]. split;[exact T|lia].
 - destruct (IH ltac:(lia)) as (T & A & E).
   destruct (spacing_step _ _ T) as (_ & B & C).
   rewrite (proj1 (profile_next k z)). split;[exact (C A)|].
   change (altitude k (S z)) with (dvHeight (dP (profile k z)) (altitude k z)). lia.
Qed.
End lin3e584_space.

Module lin3e596_reserve.
Import Individual62 lin3e20_zone lin3e35_kap lin3e223_place lin3e233_train lin3e366_train lin3e371_end lin3e472_room lin3e473_tower lin3e476_step
 lin3e514_deficit lin3e521_scale lin3e564_request lin3e565_seed lin3e573_guard.
Local Open Scope nat_scope.
Lemma successive_height P p :
 dvHeight P p=p+6*P+17.
Proof. unfold dvHeight,dbHeight,endHeight,sizeD,z3,Pnx,PEof. lia. Qed.
Lemma reserve_prices k :
 riseHeight k=jump_at k+6*upstairs k+17 /\
 nextHeight k=riseHeight k+6*thirdSize k+17.
Proof. split;apply successive_height. Qed.
End lin3e596_reserve.

Module lin3e597_edge.
Import Individual62 lin3e573_guard lin3e584_plan lin3e596_reserve lin3e20_zone lin3e565_seed.
Local Open Scope nat_scope.
Lemma first_height k :
 altitude k 1=nextHeight k+6*Pnx (thirdSize k)+17.
Proof. exact (successive_height (Pnx (thirdSize k)) (nextHeight k)). Qed.
End lin3e597_edge.

Module lin3e597_height.
Import Individual62 lin3e573_guard lin3e584_plan lin3e473_tower lin3e596_reserve lin3e20_zone lin3e35_kap lin3e472_room lin3e223_place
 lin3e514_deficit lin3e565_seed lin3e521_scale lin3e371_end lin3e476_step lin3e597_edge.
Local Open Scope nat_scope.
Definition contactHeight k := dbHeight (Pnx (thirdSize k)) (nextHeight k).
Lemma first_cost k :
 contactHeight k=nextHeight k+2*Pnx (thirdSize k)+5 /\
 altitude k 1=contactHeight k+4*Pnx (thirdSize k)+12.
Proof. rewrite first_height. unfold contactHeight,dbHeight,endHeight,PEof. lia. Qed.
End lin3e597_height.

Module lin3h102_rows.
Import Individual62 lin3e197_span lin3c3_marker lin3e52_even.
Local Open Scope nat_scope.
Definition iceRear j e rho : nat*side :=
 let y:=j+S e in
 if Nat.eqb rho 1 then (S (S (S j)),lin3e52_even.fzV (3+y) 0inf)
 else (S (S (S y)),lin3c3_marker.mk6 *> lin3e197_span.behind (S (S y)) 0 0inf).
End lin3h102_rows.

Module lin3e612_all.
Import Individual62 lin3e605_split lin3e197_span lin3c3_marker lin3e51_wakef lin3e52_even lin3e611_train.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.bigToken lin3e224_rear.carryData lin3e41_tow.zoneT.
Section Far. Context {ic:lin3e476_step.Far}.
Definition exitRear (bare:bool) j e rho :=
 if (if ic then bare else false) then lin3h102_rows.iceRear (j-1) e rho else
 let h:=S (farSize bare j+S e) in
 if Nat.eqb rho (if bare then 0 else 1) then
   (S h, mk6 *> lin3e197_span.behind h 0 0inf)
 else if bare then
   let u:=if Nat.eqb rho 1 then j-2 else j-1 in
   (u,lin3e52_even.fzV (endSize e u) 0inf)
 else (h,fzB h 0inf).
End Far.
End lin3e612_all.

Module lin3e620_death.
Import Individual62 lin3r_rules lin3e197_span lin3e213_train lin3e233_mark lin3e233_train lin3e242_fall lin3e366_train lin3e401_scale lin3e402_end
 lin3e403_walk lin3k_phi lin3w_wipe lin3e605_rear lin3e609_death lin3e605_split lin3e476_step lin3e96_ind lin3e93_sweep lin3e609_leaf lin3e620_drop
 lin3e620_ceil lin3e620_zero.
Local Open Scope nat_scope.
Theorem death_token bare u q e b c l a G :
 let p:=farSize bare u in let z:=sizeD q (e-2) in let y:=p+S z in
 scales3 q (e-2) -> 2<=u -> far_scale z p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> deathCase bare b ->
 fundedDrop q e b (right_at bare u) c l a G ->
 exists X, c -[tm]->+ exit4 (S y) l X 0 0inf /\ 3<=X /\
 (p4 (S (S y))<=Z.of_nat X-2 /\ Z.of_nat X<=128*p4 y)%Z.
Proof.
 intros p z y Scale U Far Top Case (j & Cap & Mid & Before).
 unfold deathCase in Case. destruct bare.
 - destruct Before as (W & n & g & R & Eq & _ & _ & L).
   pose proof (enough_train _ _ _ _ _ Scale Mid Far Top) as V.
   destruct (zero_death _ _ _ W _ l n Far V (eq_trans (crossed_residue _ _ _) Case) R)
    as (X & Run & Pay & Price).
   rewrite Nat2N.id in Run. fold y in Price,Run.
   exists X. split.
   + rewrite Eq. unfold died in Run. unfold exit4,lin3w_wipe.CHr,lin3e197_span.behind.
     replace (S y-1) with y by lia. replace (6*Lp y+2) with (S (S (6*Lp y))) in Run by lia. exact Run.
   + split;[pose proof (four_pos (S (S y)));lia|]. split;[exact Price|].
     rewrite Pay. exact (price_zero q e p b _ j W n g Scale Far Cap Top V L).
 - change (right_at false u) with (farS (FarO u)) in Before.
   replace (FarO u) with (FarO (S (S p))) in Before by (unfold p,farSize;f_equal;lia).
   destruct (costed q e p _ b _ l c Scale Far Top Mid Before) as (dst & Path & Out).
   destruct (paid_return _ _ _ _ _ _ _ _ Scale Mid Far Top Cap Case Out)
     as (X & -> & B & Low & High).
   exists X. refine (conj Path (conj B (conj Low _))). fold z y in High. pose proof (four_pos y). rewrite fourS in High. lia.
Qed.
End lin3e620_death.

Module lin3e621_exit.
Import Individual62 lin3r_rules lin3e605_split lin3e476_step lin3e233_mark lin3e366_train lin3e401_scale lin3e233_train lin3e584_plan lin3e409_rows
 lin3b2_rle lin3c3_marker lin3e93_sweep lin3e59_chain lin3r_round lin3e53_q3 lin3e216_room lin3e612_all lin3e613_leaf lin3e620_drop lin3e620_marker
 lin3e620_death lin3e621_frozen lin3e25_body lin3w_wipe lin3e213_train lin3e214_end.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.bigToken lin3e224_rear.carryData lin3e281_clear.cleared lin3e41_tow.zoneT lin3e525_bridge.freeAt.
Definition exitForm l v r dst :=
 (exists tail, r=mk6 *> tail /\ dst=lin3w_wipe.CHr l [2;v+2] [Tp] tail) \/
 dst=lin3w_wipe.CHr l [] (repeat Tp (S v)) r.
Definition exitBand u e v :=
 (p4 (u+e)<=Z.of_nat v<=512*p4 (u+e))%Z.
Lemma band_limit u e v i j :
 i<=u+e -> u+e<=j ->
 (p4 j<=Z.of_nat v<=512*p4 i)%Z -> exitBand u e v.
Proof.
 intros A B H. pose proof (compare_p4 _ _ A). pose proof (compare_p4 _ _ B).
 unfold exitBand. lia.
Qed.
Theorem all_payments bare u q e b c l a G :
 let z:=sizeD q (e-2) in let p:=farSize bare u in let r:=snd (exitRear bare u z (b mod 4)) in
 64<=u-2 -> scales3 q (e-2) -> far_scale z p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 fundedDrop q e b (right_at bare u) c l a G ->
 Fin r /\ exists v dst, 1<=v /\ exitBand u z v /\ c -[tm]->+ dst /\ exitForm l v r dst.
Proof.
 intros z p r U Scale Size Top D. unfold r,exitRear.
 destruct (Nat.eqb_spec (b mod 4) (if bare then 0 else 1)) as [Case|Case].
 - destruct (death_token bare u q e b c l a G Scale ltac:(lia) Size Top Case D)
    as (X & Path & Low & L & H).
   split;[apply finite_after|]. exists (X-2). eexists. split;[lia|]. split.
   + fold z p in L,H. pose proof (four_pos (p+S z)).
     apply (band_limit _ _ _ (p+S z) (S (S (p+S z))));try (unfold p,farSize;destruct bare;lia).
     rewrite Nat2Z.inj_sub by lia. lia.
   + split;[exact Path|]. left. eexists. split;[reflexivity|].
     replace (X-2+2) with X by lia. reflexivity.
 - destruct bare.
   + destruct (sized_train u q e b c l a G U Scale Size Top Case D) as (v & [L H] & Path).
     split;[apply lin3e53_q3.Fin_fzV|].
     exists v. eexists. split;[pose proof (four_pos (S (S (paySize u (b mod 4)+z))));fold z in L;lia|].
     split.
     * eapply band_limit;[| |exact (conj L H)];unfold paySize;destruct (Nat.eqb (b mod 4) 1);unfold z;lia.
     * split;[exact Path|]. right. reflexivity.
   + destruct (capped_marker u q e b c l a G Scale ltac:(lia) Size Top Case D)
       as (v & Path & Low & L & H).
     split;[apply lin3e59_chain.Fin_fzB;exists (@nil run);reflexivity|].
     exists v. eexists. split;[exact Low|]. split.
     * fold z p in L,H. pose proof (four_pos (p+S z)).
       apply (band_limit _ _ _ (p+S z) (S (p+S z)));try (unfold p,farSize;lia). lia.
     * split;[exact Path|]. right. reflexivity.
Qed.
End lin3e621_exit.

Module lin3e598_path.
Import lin3e41_tow lin3e521_scale lin3e573_guard lin3e584_row lin3e597_link.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma entry_spacing k : 6<=k -> spacing (dP (profile k 0)) (nextHeight k).
Proof.
 intro K. exact (proj2 (proj2 (spacing_step _ _ (proj1 (space_third k K)))) (third_spare k)).
Qed.
End lin3e598_path.

Module lin3e618_low.
Import Individual62 lin3e197_guard lin3e221_loop lin3e476_step lin3e597_height lin3e93_sweep lin3e91_chain lin3e35_kap lin3e20_zone lin3e136_gap
 lin3e213_train lin3e216_room lin3e223_place lin3e514_deficit lin3e565_seed.
Local Open Scope nat_scope.
Local Opaque p4 minGap thrD contactHeight lin3e584_plan.altitude lin3e573_guard.nextHeight P0K.
Lemma contact_floor m bare q :
 contactHeight (level m)+3<=reserve_at bare q -> S (P0K (level m))<=q.
Proof.
 intro H. pose proof (proj1 (first_cost (level m))) as E.
 unfold thirdSize,upstairs,upperP,Pnx,PK in E. unfold reserve_at in H. lia.
Qed.
Lemma small_offset m q :
 S (P0K (level m))<=q -> (minGap m-thrD m<=p4 (S q))%Z.
Proof.
 intro H. pose proof (proj2 (range0 m)) as B. pose proof (threshold_positive m).
 pose proof (p4_Lp (P0K (level m))) as A.
 pose proof (compare_p4 (S (S (P0K (level m)))) (S q) ltac:(lia)) as U.
 rewrite fourS in U. fold (level m) in B. lia.
Qed.
End lin3e618_low.

Module lin3e771_clock.
Import lin3e550_first lin3e597_cut lin3e572_real lin3e573_guard lin3e572_depth lin3e597_link lin3e584_row lin3e572_step.
Local Open Scope nat_scope.
Local Opaque profile lin3e570_row.rowPrice lin3e566_stream.rowGap lin3e570_slots.feeAt.
Lemma fourth_relation k x y : 6<=k -> firstPrice k x -> thirdLimit k x y ->
 nextRow (desc (thirdData k 0)) (profile k 0).
Proof.
 intros K X Y. rewrite profile_zero.
 exact (proj1 (regular_third_link k x y (nextHeight k+3) K X Y (le_n _))).
Qed.
End lin3e771_clock.

Module lin3h22_rises.
Import lin3e8_arith Znumtheory Zpow_facts lin3h15_base lin3e34_tr lin3e27_geo lin3h22_values.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3h15_e504_hist.due lin3e257_exit.exitR.
Lemma newL_none P r : newL P r []=[r].
Proof. reflexivity. Qed.
Lemma newL_one P r a : newL P r [a]=[r;4*r-3*a].
Proof. unfold newL. cbn [map trR]. unfold gOut. f_equal. f_equal. lia. Qed.
Section Line.
Lemma wt_quad u : 4*wt u<=wt (S u).
Proof.
 unfold wt. replace (Z.of_nat (2*S u+1)) with (Z.of_nat (2*u+1)+2) by lia.
 replace (Z.of_nat (2*S u+2)) with (Z.of_nat (2*u+2)+2) by lia.
 rewrite !Z.pow_add_r by lia.
 assert (A:0<=muL lam2^Z.of_nat (2*u+1)) by (apply Z.pow_nonneg;unfold muL,lam2;lia).
 assert (B:0<=lam2^Z.of_nat (2*u+2)) by (apply Z.pow_nonneg;unfold lam2;lia).
 revert A B. generalize (muL lam2^Z.of_nat (2*u+1)). generalize (lam2^Z.of_nat (2*u+2)). intros b a A B.
 replace (a*muL lam2^2*(b*lam2^2)) with ((muL lam2^2*lam2^2)*(a*b)) by ring.
 apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;assumption|apply Z.lt_le_incl;reflexivity].
Qed.
Lemma mixed_range u : (S u<=3)%nat -> wt 0<=4*wt (S u)-3*wt u<=wt 4.
Proof.
 intro H. pose proof (wt_mono 0 (S u) ltac:(lia)). pose proof (wt_mono u (S u) ltac:(lia)).
 pose proof (wt_quad (S u)). pose proof (wt_mono (S (S u)) 4 ltac:(lia)). pose proof (wt_pos u). lia.
Qed.
End Line.
End lin3h22_rises.

Module lin3h24_two.
Import Znumtheory Zpow_facts lin3e27_merge lin3e38_k2 lin3t_round lin3r13_psi lin3e9_unit lin3b1_jump lin3e93_sweep lin3h15_base lin3e41_tow
 lin3e503_direct lin3e238_range lin3e554_guard lin3e524_pass lin3e40_l3 lin3e41_fin lin3e39_inst lin3e257_exit lin3e20_zone lin3e514_deficit
 lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h16_e511_scale lin3h17_e546_cut lin3h17_e546_gate lin3e525_tick
 lin3e525_raw lin3h20_admt lin3h22_values lin3h22_rises lin3m2_ahalf lin3e288_reserve lin3e271_full.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma wt_step u : wt (S u)=lam3*wt u.
Proof.
 unfold wt. replace (Z.of_nat (2*S u+1)) with (Z.of_nat (2*u+1)+2) by lia.
 replace (Z.of_nat (2*S u+2)) with (Z.of_nat (2*u+2)+2) by lia.
 rewrite !Z.pow_add_r by lia. rewrite lam3_eq. unfold lamNext. ring.
Qed.
Definition ownOf P x := Z.to_N ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true).
Definition keep P (g:N) x := Z.to_N (Z.of_N g-4-(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-
   psi (FE (2*S P+2) tE) 0)-Z.of_nat (cOv (2*S P+2))).
Lemma save_keep P G a b : save P G a b=keep P (hold P G a) b. Proof. reflexivity. Qed.
Lemma cost_hold P b c : train_cost P b c=hold P (ownOf P b) c. Proof. reflexivity. Qed.
Lemma place_state d r rs G b t : budgeted d r rs -> readyGap d (rs,G,None,b) ->
 Rise (dP d) r (lvOf (dP d) (rs,G,None,b)::t)
   (lvOf (dP d) (newL (dP d) r rs,sixGap (dP d),Some (hold (dP d) G (lastPaid (dP d) r rs)),b)::t) /\
 readyGap d (newL (dP d) r rs,sixGap (dP d),Some (hold (dP d) G (lastPaid (dP d) r rs)),b).
Proof.
 intros B H. pose proof B as [D [U L]].
 split;[exact (RisePlace d r rs G b t B H)|].
 exact (proj2 (var_place (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z r rs G b t H L)).
Qed.
Lemma merge_state d r rs g t : budgeted d r rs -> readyGap d (rs,sixGap (dP d),Some g,None) ->
 merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs) ->
 Rise (dP d) r (lvOf (dP d) (rs,sixGap (dP d),Some g,None)::t)
   (lvOf (dP d) (removelast (newL (dP d) r rs),ownOf (dP d) (lastPaid (dP d) r rs),None,
      Some (keep (dP d) g (lastPaid (dP d) r rs)))::t) /\
 readyGap d (removelast (newL (dP d) r rs),ownOf (dP d) (lastPaid (dP d) r rs),None,
      Some (keep (dP d) g (lastPaid (dP d) r rs))).
Proof.
 intros B H F. pose proof B as [D [U L]].
 split;[exact (RiseMerge d r rs g t B H F)|].
 exact (proj2 (var_merge (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z r rs g t H L F)).
Qed.
Lemma exit_two_alg l k x2 x3 x4 W : 2<=l -> vL l k x2=W -> vL l k x3=l*W -> vL l k x4=l*l*W ->
 exitR l k x4 2=4*(4*x4-3*x3)-3*(4*x3-3*x2).
Proof.
 intros G A2 A3 A4. unfold exitR. rewrite A4. unfold vL in A2,A3,A4.
 change (Z.of_nat 2) with 2. rewrite !Z.pow_2_r.
 replace (muL l*muL l*(l*l*W)) with (muL l*muL l*W*(l*l)) by ring.
 rewrite Z.div_mul by nia. symmetry. apply Z.div_unique_exact;[lia|]. unfold muL.
 replace ((l-1)*(4*(4*x4-3*x3)-3*(4*x3-3*x2))) with (16*((l-1)*x4)-24*((l-1)*x3)+9*((l-1)*x2)) by ring.
 assert (E4:(l-1)*x4=l*l*W-k) by (rewrite <-A4;ring).
 assert (E3:(l-1)*x3=l*W-k) by (rewrite <-A3;ring).
 assert (E2:(l-1)*x2=W-k) by (rewrite <-A2;ring).
 rewrite E4,E3,E2. ring.
Qed.
Lemma place_first d r G t : budgeted d r [] -> readyGap d ([],G,None,None) ->
 Rise (dP d) r (lvOf (dP d) ([],G,None,None)::t) (lvOf (dP d) ([r],sixGap (dP d),Some (hold (dP d) G r),None)::t) /\
 readyGap d ([r],sixGap (dP d),Some (hold (dP d) G r),None).
Proof.
 intros B H. destruct (place_state d r [] G None t B H) as (R1 & G1).
 unfold lastPaid in R1,G1. rewrite newL_none in R1,G1. exact (conj R1 G1).
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e270_range.span.
Lemma merge_second d r a g t : budgeted d r [a] -> readyGap d ([a],sixGap (dP d),Some g,None) ->
 merge_test (dP d) (dD0 d) (4*r-3*a) ->
 Rise (dP d) r (lvOf (dP d) ([a],sixGap (dP d),Some g,None)::t)
   (lvOf (dP d) ([r],ownOf (dP d) (4*r-3*a),None,Some (keep (dP d) g (4*r-3*a)))::t) /\
 readyGap d ([r],ownOf (dP d) (4*r-3*a),None,Some (keep (dP d) g (4*r-3*a))).
Proof.
 intros B H F.
 assert (F2:merge_test (dP d) (dD0 d) (lastPaid (dP d) r [a])) by (unfold lastPaid;rewrite newL_one;exact F).
 destruct (merge_state d r [a] g t B H F2) as (R2 & G2).
 unfold lastPaid in R2,G2. rewrite newL_one in R2,G2. exact (conj R2 G2).
Qed.
Lemma place_third d r a own gf t : budgeted d r [a] -> readyGap d ([a],own,None,Some gf) ->
 Rise (dP d) r (lvOf (dP d) ([a],own,None,Some gf)::t)
   (lvOf (dP d) ([r;4*r-3*a],sixGap (dP d),Some (hold (dP d) own (4*r-3*a)),Some gf)::t) /\
 readyGap d ([r;4*r-3*a],sixGap (dP d),Some (hold (dP d) own (4*r-3*a)),Some gf).
Proof.
 intros B H. destruct (place_state d r [a] own (Some gf) t B H) as (R1 & G1).
 unfold lastPaid in R1,G1. rewrite newL_one in R1,G1. exact (conj R1 G1).
Qed.
Local Opaque kap2K due exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged hold ownOf keep save train_cost.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e270_range.span.
End lin3h24_two.

Module lin3h30_ladder.
Import lin3e8_arith Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3h15_base lin3e41_tow lin3e288_reserve lin3e503_direct lin3e554_guard lin3e40_l3
 lin3e41_fin lin3e39_inst lin3e271_full lin3e20_zone lin3e514_deficit lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist
 lin3h16_e511_scale lin3h17_e546_cut lin3h17_e546_gate lin3e522_exact lin3e525_tick lin3h22_values lin3h22_rises lin3h22_general lin3h24_two.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition coefAt (u k:nat) : Z := muL lam3^Z.of_nat k*wt (u-k).
Lemma lam3_four : 4<=lam3.
Proof. pose proof (wt_quad 0) as Q. rewrite (wt_step 0) in Q. pose proof (wt_pos 0). nia. Qed.
Lemma coef_zero u : coefAt u 0=wt u.
Proof. unfold coefAt. replace (u-0)%nat with u by lia. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring. Qed.
Lemma coef_next u k : (k<=u)%nat -> coefAt (S u) (S k)=4*coefAt (S u) k-3*coefAt u k.
Proof.
 intros H. unfold coefAt. replace (S u-S k)%nat with (u-k)%nat by lia. replace (S u-k)%nat with (S (u-k)) by lia.
 rewrite wt_step,Nat2Z.inj_succ,Z.pow_succ_r by lia. unfold muL. ring.
Qed.
Lemma mu_pos k : 1<=muL lam3^Z.of_nat k.
Proof. pose proof lam3_four. assert (0<muL lam3^Z.of_nat k) by (apply Z.pow_pos_nonneg;unfold muL;lia). lia. Qed.
Lemma coef_low u k : wt 0<=coefAt u k.
Proof.
 unfold coefAt. pose proof (mu_pos k). pose proof (wt_mono 0 (u-k) ltac:(lia)). pose proof (wt_pos 0). nia.
Qed.
Lemma wt_add a b : wt (a+b)=lam3^Z.of_nat b*wt a.
Proof.
 induction b as [|b IH].
 - replace (a+0)%nat with a by lia. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring.
 - replace (a+S b)%nat with (S (a+b)) by lia. rewrite wt_step,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma coef_high u k : (k<=u)%nat -> coefAt u k<=wt (u+k).
Proof.
 intros H. unfold coefAt. replace (u+k)%nat with ((u-k)+(k+k))%nat by lia. rewrite wt_add.
 pose proof (wt_pos (u-k)) as W. apply Z.mul_le_mono_nonneg_r;[lia|].
 rewrite Nat2Z.inj_add,Z.pow_add_r,<-Z.pow_mul_l by lia.
 pose proof lam3_four. apply Z.pow_le_mono_l. unfold muL. nia.
Qed.
Lemma mix_alg l kap F S c1 c0 r a : (l-1)*r+kap=F*(c1*S) -> (l-1)*a+kap=F*(c0*S) ->
 (l-1)*(4*r-3*a)+kap=F*((4*c1-3*c0)*S).
Proof. intros A B. replace ((l-1)*(4*r-3*a)+kap) with (4*((l-1)*r+kap)-3*((l-1)*a+kap)) by ring. rewrite A,B. ring. Qed.
Section Line.
Context {LINE_ : Line}.
Definition massAt ka (c v:Z) : Prop := vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)).
Local Opaque lam3 wt kap3K kap2K due factor coefAt.
Fixpoint ladder ka (u k:nat) (rs:list Z) : Prop :=
 match rs with
 | [] => True
 | v::t => massAt ka (coefAt u k) v /\ ladder ka u (S k) t
 end.
Lemma mass_mix ka c1 c0 r a : massAt ka c1 r -> massAt ka c0 a -> massAt ka (4*c1-3*c0) (4*r-3*a).
Proof. unfold massAt,vL. apply mix_alg. Qed.
Lemma ladder_tr ka u K0 rs : forall k r, (k+length rs<=S u)%nat -> massAt ka (coefAt (S u) k) r ->
 ladder ka u k rs -> ladder ka (S u) k (trR K0 r (map (gOut K0) rs)).
Proof.
 induction rs as [|a rs IH];intros k r H A L.
 - exact (conj A I).
 - destruct L as [B L].
   change (massAt ka (coefAt (S u) k) r /\ ladder ka (S u) (S k) (trR K0 (gOut K0 a+4*r-K0) (map (gOut K0) rs))).
   split;[exact A|].
   assert (H2:(S k+length rs<=S u)%nat) by (cbn [length] in H;lia).
   apply (IH (S k) _ H2);[|exact L]. rewrite (coef_next u k) by lia.
   replace (gOut K0 a+4*r-K0) with (4*r-3*a) by (unfold gOut;ring).
   exact (mass_mix ka _ _ r a A B).
Qed.
Lemma ladder_new ka u P x rs : (length rs<=S u)%nat -> massAt ka (wt (S u)) x ->
 ladder ka u 0 rs -> ladder ka (S u) 0 (newL P x rs).
Proof. intros H A L. unfold newL. apply ladder_tr;[lia|rewrite coef_zero;exact A|exact L]. Qed.
Lemma ladder_cut ka u rs : forall k, ladder ka u k rs -> ladder ka u k (removelast rs).
Proof.
 induction rs as [|a rs IH];intros k L;[exact I|].
 destruct rs as [|b rs];[exact I|]. change (removelast (a::b::rs)) with (a::removelast (b::rs)).
 destruct L as [A L]. split;[exact A|exact (IH _ L)].
Qed.
Lemma newL_length P r rs : length (newL P r rs)=S (length rs).
Proof. unfold newL. generalize r. induction rs as [|a rs IH];intros r0;[reflexivity|]. cbn [map trR length]. rewrite IH. reflexivity. Qed.
Lemma cut_length (l:list Z) : length (removelast l)=(length l-1)%nat.
Proof.
 induction l as [|a l IH];[reflexivity|]. destruct l as [|b l];[reflexivity|].
 change (removelast (a::b::l)) with (a::removelast (b::l)). cbn [length] in *. lia.
Qed.
Local Opaque hold ownOf keep save train_cost lin3e237_amount.budget3 lin3e504_age.aged lin3e257_exit.exitR.
End Line.
End lin3h30_ladder.

Module lin3h31_full.
Import Znumtheory Zpow_facts lin3h30_ladder lin3e39_inst lin3e257_exit lin3e34_tr lin3e27_geo lin3h16_e511_scale lin3h17_e546_gate lin3e525_tick
 lin3h22_values lin3h24_two.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Lemma exit_alg l k r v (n:nat) W : 2<=l -> vL l k r=l^Z.of_nat n*W -> vL l k v=muL l^Z.of_nat n*W -> exitR l k r n=v.
Proof.
 intros L A B. unfold exitR. rewrite A.
 assert (P:l^Z.of_nat n<>0) by (apply Z.pow_nonzero;lia).
 replace (muL l^Z.of_nat n*(l^Z.of_nat n*W)) with (muL l^Z.of_nat n*W*l^Z.of_nat n) by ring.
 rewrite (Z.div_mul _ _ P),<-B. unfold vL. replace ((l-1)*v+k-k) with (v*(l-1)) by ring.
 apply Z.div_mul. lia.
Qed.
Lemma alg_move F a w S0 : F*(a*w*S0)=a*(F*(w*S0)).
Proof. ring. Qed.
Lemma ladder_last ka u rs : forall k, rs<>[] -> lad ka u k rs -> mass ka (coefAt u (k+length rs-1)) (last rs 0).
Proof.
 induction rs as [|a rs IH];intros k N L;[congruence|].
 destruct L as [A L]. destruct rs as [|b rs].
 - cbn [last length]. replace (k+1-1)%nat with k by lia. exact A.
 - change (last (a::b::rs) 0) with (last (b::rs) 0).
   replace (k+length (a::b::rs)-1)%nat with (S k+length (b::rs)-1)%nat by (cbn [length];lia).
   apply IH;[discriminate|exact L].
Qed.
Lemma paid_mass ka u P x rs : (length rs<=S u)%nat -> mass ka (wt (S u)) x -> lad ka u 0 rs ->
 mass ka (coefAt (S u) (length rs)) (lastPaid P x rs).
Proof.
 intros H A L. pose proof (@ladder_new true ka u P x rs H A L) as L1.
 pose proof (newL_length P x rs) as N. unfold lastPaid.
 replace (length rs) with (0+length (newL P x rs)-1)%nat by lia.
 apply ladder_last;[|exact L1]. intros E. rewrite E in N. discriminate.
Qed.
Lemma coef_order u1 k1 u2 k2 : (k1<=k2)%nat -> (u1-k1<=u2-k2)%nat -> coefAt u1 k1<=coefAt u2 k2.
Proof.
 intros H1 H2. unfold coefAt. pose proof lam3_four as L4.
 assert (M0:0<muL lam3).
 { unfold muL. lia. }
 assert (HA:muL lam3^Z.of_nat k1<=muL lam3^Z.of_nat k2).
 { apply Z.pow_le_mono_r. exact M0. lia. }
 pose proof (mu_pos k1) as M1. pose proof (wt_mono _ _ H2) as W. pose proof (wt_pos (u1-k1)) as W1.
 revert HA M1 W W1. generalize (muL lam3^Z.of_nat k1),(muL lam3^Z.of_nat k2),(wt (u1-k1)),(wt (u2-k2)). intros. nia.
Qed.
Local Opaque lin3e38_k2.kap2K exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged lin3e288_reserve.hold ownOf keep lin3e288_reserve.save
 lin3e271_full.train_cost lin3e229_hit.hitValue.
End lin3h31_full.

Module lin3h32_line.
Import lin3e8_arith Znumtheory Zpow_facts lin3e28_cert lin3e41_tow lin3e229_hit lin3e42_fast lin3h30_ladder lin3e34_tr lin3e27_geo lin3e525_tick
 lin3e15_ucls lin3e503_direct.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition cfL (l:Z) (u k:nat) : Z := muL l^Z.of_nat k*l^Z.of_nat (u-k).
Lemma cf_zero l u : cfL l u 0=l^Z.of_nat u.
Proof. unfold cfL. replace (u-0)%nat with u by lia. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring. Qed.
Lemma cf_next l u k : (k<=u)%nat -> cfL l (S u) (S k)=4*cfL l (S u) k-3*cfL l u k.
Proof.
 intros H. unfold cfL. replace (S u-S k)%nat with (u-k)%nat by lia. replace (S u-k)%nat with (S (u-k)) by lia.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia. unfold muL. ring.
Qed.
Lemma cf_pos l u k : 4<=l -> 1<=cfL l u k.
Proof.
 intro L. unfold cfL.
 assert (0<muL l^Z.of_nat k) by (apply Z.pow_pos_nonneg;unfold muL;lia).
 assert (0<l^Z.of_nat (u-k)) by (apply Z.pow_pos_nonneg;lia). nia.
Qed.
Lemma cf_order l u1 k1 u2 k2 : 4<=l -> (k1<=k2)%nat -> (u1-k1<=u2-k2)%nat -> cfL l u1 k1<=cfL l u2 k2.
Proof.
 intros L H1 H2. unfold cfL.
 assert (M0:0<muL l) by (unfold muL;lia).
 assert (HA:muL l^Z.of_nat k1<=muL l^Z.of_nat k2) by (apply Z.pow_le_mono_r;[exact M0|lia]).
 assert (HB:l^Z.of_nat (u1-k1)<=l^Z.of_nat (u2-k2)) by (apply Z.pow_le_mono_r;lia).
 assert (M1:0<muL l^Z.of_nat k1) by (apply Z.pow_pos_nonneg;lia).
 assert (W1:0<l^Z.of_nat (u1-k1)) by (apply Z.pow_pos_nonneg;lia).
 revert HA HB M1 W1. generalize (muL l^Z.of_nat k1),(muL l^Z.of_nat k2),(l^Z.of_nat (u1-k1)),(l^Z.of_nat (u2-k2)). intros. nia.
Qed.
Lemma cf_split l u n : (n<=u)%nat -> l^Z.of_nat u=l^Z.of_nat n*l^Z.of_nat (u-n).
Proof. intro H. rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Local Opaque lin3e257_exit.exitR lin3e288_reserve.hold lin3h24_two.ownOf lin3h24_two.keep lin3e288_reserve.save lin3e271_full.train_cost hitValue.
Section RowLine.
Variable e : ldat.
Variable W : Z.
Local Notation P := (dP e).
Local Notation l := (dlam e).
Local Notation kp := (dkap e).
Definition massG (c v:Z) : Prop := vL l kp v=c*W.
Definition okG (v:Z) : Prop := dlo e<=v<=dM e /\ LandG (dcl e) P (Z.to_N v) /\ merge_test P (dD0 e) v.
Fixpoint ladderG (u k:nat) (rs:list Z) : Prop :=
 match rs with
 | [] => True
 | v::t => massG (cfL l u k) v /\ ladderG u (S k) t
 end.
Hypothesis HD : LvD e.
Hypothesis H4 : (4<=P)%nat.
Hypothesis Hl : 4<=l.
Hypothesis HW : 0<=W.
Lemma mass_mixG c1 c0 r a : massG c1 r -> massG c0 a -> massG (4*c1-3*c0) (4*r-3*a).
Proof. unfold massG,vL. intros A B. replace ((l-1)*(4*r-3*a)+kp) with (4*((l-1)*r+kp)-3*((l-1)*a+kp)) by ring. rewrite A,B. ring. Qed.
Lemma mass_leG c1 c2 b d : massG c1 b -> massG c2 d -> c1<=c2 -> b<=d.
Proof.
 unfold massG,vL. intros A B O. assert (X:c1*W<=c2*W) by (apply Z.mul_le_mono_nonneg_r;lia).
 apply (Z.mul_le_mono_pos_l _ _ (l-1));lia.
Qed.
Lemma ladder_trG u K0 rs : forall k r, (k+length rs<=S u)%nat -> massG (cfL l (S u) k) r ->
 ladderG u k rs -> ladderG (S u) k (trR K0 r (map (gOut K0) rs)).
Proof.
 induction rs as [|a rs IH];intros k r H A L.
 - exact (conj A I).
 - destruct L as [B L].
   change (massG (cfL l (S u) k) r /\ ladderG (S u) (S k) (trR K0 (gOut K0 a+4*r-K0) (map (gOut K0) rs))).
   split;[exact A|].
   assert (H2:(S k+length rs<=S u)%nat) by (cbn [length] in H;lia).
   apply (IH (S k) _ H2);[|exact L]. rewrite (cf_next l u k) by lia.
   replace (gOut K0 a+4*r-K0) with (4*r-3*a) by (unfold gOut;ring).
   exact (mass_mixG _ _ r a A B).
Qed.
Lemma ladder_newG u P0 r rs : (length rs<=S u)%nat -> massG (l^Z.of_nat (S u)) r ->
 ladderG u 0 rs -> ladderG (S u) 0 (newL P0 r rs).
Proof. intros H A L. unfold newL. apply ladder_trG;[lia|rewrite cf_zero;exact A|exact L]. Qed.
Lemma ladder_cutG u rs : forall k, ladderG u k rs -> ladderG u k (removelast rs).
Proof.
 induction rs as [|a rs IH];intros k L;[exact I|].
 destruct rs as [|b rs];[exact I|]. change (removelast (a::b::rs)) with (a::removelast (b::rs)).
 destruct L as [A L]. split;[exact A|exact (IH _ L)].
Qed.
Lemma ladder_lastG u rs : forall k, rs<>[] -> ladderG u k rs -> massG (cfL l u (k+length rs-1)) (last rs 0).
Proof.
 induction rs as [|a rs IH];intros k N L;[congruence|].
 destruct L as [A L]. destruct rs as [|b rs].
 - cbn [last length]. replace (k+1-1)%nat with k by lia. exact A.
 - change (last (a::b::rs) 0) with (last (b::rs) 0).
   replace (k+length (a::b::rs)-1)%nat with (S k+length (b::rs)-1)%nat by (cbn [length];lia).
   apply IH;[discriminate|exact L].
Qed.
Lemma paid_massG u P0 r rs : (length rs<=S u)%nat -> massG (l^Z.of_nat (S u)) r -> ladderG u 0 rs ->
 massG (cfL l (S u) (length rs)) (lastPaid P0 r rs).
Proof.
 intros H A L. pose proof (ladder_newG u P0 r rs H A L) as L1.
 pose proof (newL_length P0 r rs) as N. unfold lastPaid.
 replace (length rs) with (0+length (newL P0 r rs)-1)%nat by lia.
 apply ladder_lastG;[|exact L1]. intros E. rewrite E in N. discriminate.
Qed.
Lemma ok_budgetedG r rs : Forall okG rs -> Forall okG (newL P r rs) -> budgeted e r rs.
Proof.
 intros Frs Fnew. split;[exact HD|]. split;[exact H4|]. split.
 - eapply Forall_impl;[|exact Frs]. intros v Gv. exact (proj1 Gv).
 - eapply Forall_impl;[|exact Fnew]. intros v (X & Y & _). exact (conj X Y).
Qed.
End RowLine.
End lin3h32_line.

Module lin3h40_row.
Import Znumtheory Zpow_facts lin3e35_kap lin3e93_sweep lin3e41_tow lin3e526_scan lin3e288_class lin3e288_reserve lin3h24_row lin3e271_full lin3e9_inv
 lin3e525_tick lin3e38_lvl lin3e42_fast lin3h32_line lin3e229_hit lin3h40_route lin3e582_route lin3e581_paid lin3e581_range lin3e267_law
 lin3e270_range.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Theorem route_full e G a b c r rs :
 let P:=dP e in let d:=lastPaid P r rs in
 LvD e -> RegA P -> scanned e r rs -> rich P G -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P ->
 b<=d -> 4*d<=4^Z.of_nat P ->
 accepts P (hitY P b c d) ->
 fullRoute e r rs (train_cost P b c) (save P G a b) /\
 0<=hitValue P d (Z.of_N (train_cost P b c)) /\
 4*hitValue P d (Z.of_N (train_cost P b c))<=p4 (2*S P+2).
Proof.
 intros P d D R Sc Ri A B Bu C Cu O Du W.
 pose proof (max_width _ D) as M. fold P in M.
 assert (P2:(2<=P)%nat) by (destruct R as [[X _] _];lia).
 pose proof (linear_quad P P2) as Lq.
 assert (E:hitValue P d (Z.of_N (train_cost P b c))=hitY P b c d).
 { unfold P. rewrite (train_price e b c D B C). apply hit_closed. exact (proj1 R). }
 set (q:=4^Z.of_nat P) in *. assert (Q:0<q) by (apply Z.pow_pos_nonneg;lia).
 assert (Y:hitY P b c d=q*(32+128*(d-b))-15*Z.of_nat P-26-b-4*c).
 { Local Transparent hitY. unfold hitY. reflexivity.
Local Opaque hitY.
}
 assert (Y0:0<=hitY P b c d).
 { rewrite Y. assert (0<=q*(d-b)) by (apply Z.mul_nonneg_nonneg;lia). lia. }
 assert (Y1:4*hitY P b c d<=p4 (2*S P+2)).
 { rewrite Y,p4_eq. replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
   rewrite !Z.pow_add_r by lia. fold q. change (4^4) with 256.
   assert (q*(4*d)<=q*q) by (apply Z.mul_le_mono_nonneg_l;lia).
   assert (0<=q*b) by (apply Z.mul_nonneg_nonneg;lia).
   assert (1*q<=q*q) by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 split;[|rewrite E;exact (conj Y0 Y1)].
 split;[exact Sc|]. split;[exact (lin3e557_hit.cost_floor e b c D B C)|].
 assert (T:2*hitValue P d (Z.of_N (train_cost P b c))<=5*4^Z.of_nat (2*S P+2)).
 { rewrite E. rewrite p4_eq in Y1. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (2*S P+2)) ltac:(lia) ltac:(lia)). lia. }
 split;[|split].
 - fold P. fold d. apply accepted_route;[rewrite E;exact (conj Y0 Y1)|rewrite E;exact W].
 - exact (rich_gap P G a b R Ri A Bu).
 - fold P. apply (lin3e274_return.return_reserve P (dM e) d _ R M);[lia|exact T].
Qed.
Theorem upper_cert ka i b c d :
 let j:=childH ka i in let P:=sizeAt ka i in
 (6<=ka)%nat -> (2<=i)%nat -> (2*S j<=PbK ka)%nat -> (j<=PL ka 2)%nat ->
 b mod mZ j=residue ka j i -> c mod mZ j=residue ka j i ->
 0<=hitY P b c d -> accepts P (hitY P b c d).
Proof.
 intros j P K I J U B C Y0.
 assert (E:hitValue P d (hitCost P b c)=hitY P b c d)
   by (apply hit_closed;exact (lin3e38_lvl.regPL ka _ ltac:(lia))).
 exists j,j,0%nat. rewrite <-E. rewrite <-E in Y0.
 exact (lin3h38_accept.upper_accepts ka i b c d K I J U B C Y0).
Qed.
End lin3h40_row.

Module lin3h50_bridge.
Import Znumtheory Zpow_facts lin3e93_sweep lin3e41_tow lin3e288_reserve lin3e537_cross lin3e34_tr lin3e27_geo lin3h22_general lin3e39_link
 lin3h32_line lin3e229_hit lin3e582_route lin3e583_four lin3e583_block lin3e570_row lin3e570_slots lin3e530_ledger lin3e566_core.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Lemma vL_step l k r : vL l k (scG l k r)=l*vL l k r.
Proof. unfold vL,scG. ring. Qed.
Lemma vL_input l k r u : vL l k (inputAt l k r u)=l^Z.of_nat u*vL l k r.
Proof.
 induction u as [|u IH];[change (inputAt l k r 0) with r;change (l^Z.of_nat 0) with 1;ring|].
 change (inputAt l k r (S u)) with (scG l k (inputAt l k r u)).
 rewrite vL_step,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma vL_inj l k a b : 2<=l -> vL l k a=vL l k b -> a=b.
Proof. unfold vL. intros L E. nia. Qed.
End lin3h50_bridge.
