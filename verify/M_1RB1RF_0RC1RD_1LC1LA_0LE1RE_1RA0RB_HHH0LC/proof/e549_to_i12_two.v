(* 20 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d31_to_e16_pi e110_to_h08_path e17_to_f74_low e184_to_e227_upper e224_to_e483_uniform e227_to_e335_child e229_to_e302_slope
 e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_i25_sizes e252_to_e391_range e27_to_e28_merge e290_to_e549_weight
 e305_to_e568_ratio e30_to_e40_chk e313_to_e593_input e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_e523_paid e39_to_w08_pow
 e437_to_e566_core e491_to_e706_join e499_to_e512_hit e503_to_e538_tests e505_to_e537_single e516_to_e715_compare e522_to_e566_weight
 e527_to_e595_birth e534_to_e575_words e534_to_e596_child e537_to_e575_mod e544_to_h24_row e547_to_h17_limit e554_to_e596_marker
 e554_to_e596_variation e554_to_e698_cut e557_to_e557_band e565_to_exv_law e83_to_e89_tokj e92_to_e509_factor m1_to_m2_reent.
From L3 Require lin3e572_depth.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e549_six.
Import lin3e39_inst lin3e549_normal.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3h15_e504_hist.due lin3e227_relay.balanceAt lam3.
Lemma price_shift ka u t :
 regularPrice ka (u+t)=lam3^Z.of_nat t*regularPrice ka u.
Proof.
 unfold regularPrice. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. ring.
Qed.
End lin3e549_six.

Module lin3e563_hit.
Import lin3e41_tow lin3e229_hit lin3e271_full lin3e42_fast lin3e550_first lin3e40_l3 lin3e41_fin lin3e38_lvl lin3e514_deficit lin3e562_history
 lin3e555_price lin3e391_narrow lin3e534_size lin3e555_order lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e230_cost.thirdGap lin3e257_div.token
 lin3e257_div.bill lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Transparent lin3e257_exit.exitR.
Definition askingHit k u :=
 hitValue (upstairs k) (lastAt k (u+3)) (Z.of_N (askingFee k u)).
End lin3e563_hit.

Module lin3e563_land.
Import lin3e257_gate lin3e550_first lin3e41_fin lin3e562_history lin3e562_fields lin3e534_size lin3e555_age lin3e563_hit lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad outR lin3e553_scan.upperAmount
 lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL
 lin3e554_guard.upperValue ageValue.
Local Transparent lin3e257_exit.exitR.
Lemma asking_ages k u : (u mod 4=1)%nat ->
 let j:=(S u/2)%nat in let a:=(S u-j)%nat in
 (j<=2+2*a)%nat /\ lastAt k (S u)=ageValue k a j /\
 lastAt k (S (S u))=ageValue k (S a) j.
Proof.
 intros U j a. destruct (slot_offsets u U) as [A [B _]].
 pose proof (Nat.Div0.mul_div_le (S u) 2). unfold lastAt,a,j. split;[lia|].
 rewrite <-B,A. rewrite !age_at by lia.
 replace (S (S u)-S u/2)%nat with (S (S u-S u/2)) by lia. auto.
Qed.
End lin3e563_land.

Module lin3e567_exact.
Import lin3e39_inst lin3e550_first lin3e41_fin lin3e565_seed lin3e565_tail lin3e549_gate lin3e304_many lin3e40_w4 lin3e566_law lin3e537_cross
 lin3e567_age lin3e567_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap
 lin3e257_div.token lin3e257_div.bill lam3 kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save lin3e252_amount.budget4 lamT
 kapT.
Local Transparent lin3e257_exit.exitR.
Definition fitsThird k h j :=
 priceTest (lamT 2) (threshold k 2) (thirdPrice k h) j.
End lin3e567_exact.

Module lin3e568_gain.
Import lin3e27_geo lin3e549_gate lin3e555_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e302_pure.factor lin3e39_inst.lamT lin3e39_inst.kapT.
Lemma price_gain l T V u j :
 2<=l -> (j<=u)%nat ->
 (priceTest l T (l^Z.of_nat u*V) j <-> gainAt l u j*V<T).
Proof.
 intros L J. unfold priceTest,gainAt.
 replace (muL l^Z.of_nat j*(l^Z.of_nat u*V)) with
   (l^Z.of_nat j*(muL l^Z.of_nat j*l^Z.of_nat (u-j)*V)).
 - symmetry. apply Z.mul_lt_mono_pos_l. apply Z.pow_pos_nonneg;lia.
 - replace (l^Z.of_nat u) with (l^Z.of_nat j*l^Z.of_nat (u-j))
     by (rewrite <-Z.pow_add_r by lia;f_equal;lia). ring.
Qed.
Lemma growth_cap l u h j :
 2<=l -> (2*h<=j /\ j+2*h<=u)%nat ->
 gainAt l u j<=lamNext l^Z.of_nat h*muL l^Z.of_nat (u-4*h).
Proof.
 intros L [A B].
 assert (V:l<=muL l) by (unfold muL;lia).
 unfold gainAt,lamNext.
 rewrite <-Z.pow_mul_r,Z.pow_mul_l by lia.
 replace (Z.of_nat j) with (2*Z.of_nat h+Z.of_nat (j-2*h)) by lia.
 replace (Z.of_nat (u-j)) with (2*Z.of_nat h+Z.of_nat (u-j-2*h)) by lia.
 replace (Z.of_nat (u-4*h)) with (Z.of_nat (j-2*h)+Z.of_nat (u-j-2*h)) by lia.
 rewrite !Z.pow_add_r by lia.
 replace (muL l^(2*Z.of_nat h)*muL l^Z.of_nat (j-2*h)*
   (l^(2*Z.of_nat h)*l^Z.of_nat (u-j-2*h))) with
   (l^(2*Z.of_nat h)*muL l^(2*Z.of_nat h)*
    (muL l^Z.of_nat (j-2*h)*l^Z.of_nat (u-j-2*h))) by ring.
 repeat apply Z.mul_le_mono_nonneg_l;try (apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia);
   try (apply Z.pow_nonneg;lia). apply Z.pow_le_mono_l;lia.
Qed.
End lin3e568_gain.

Module lin3e568_boost.
Import lin3e27_geo lin3e302_pure lin3e549_gate lin3e566_weight lin3e555_order lin3e302_positive lin3e568_gain.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 factor lin3e39_inst.lamT lin3e39_inst.kapT.
Lemma gain_floor H h m :
 2<=H -> (m<=h)%nat -> H^Z.of_nat h*2^Z.of_nat m<=gainAt H h m.
Proof.
 intros L M. unfold gainAt.
 replace (H^Z.of_nat h) with (H^Z.of_nat m*H^Z.of_nat (h-m))
   by (rewrite <-Z.pow_add_r by lia;f_equal;lia).
 rewrite (Z.mul_comm (H^Z.of_nat m)).
 replace (H^Z.of_nat (h-m)*H^Z.of_nat m*2^Z.of_nat m)
    with ((H*2)^Z.of_nat m*H^Z.of_nat (h-m)) by (rewrite Z.pow_mul_l;ring).
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. apply Z.pow_le_mono_l;unfold muL;lia.
Qed.
Lemma age_lead l u j h m :
 2<=l -> (2*h<=j /\ j+2*h<=u)%nat -> (m<=h)%nat ->
 muL l^Z.of_nat (u-4*h)<=2^Z.of_nat m ->
 gainAt l u j<=gainAt (lamNext l) h m.
Proof.
 intros L J B M.
 eapply Z.le_trans;[exact (growth_cap l u h j L J)|].
 eapply Z.le_trans;[|exact (gain_floor _ h m (lamNext_ge _ L) B)].
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;pose proof (lamNext_ge _ L);lia|exact M].
Qed.
Theorem child_lead P l V T U u j h m :
 2<=l -> 0<V -> U<=factor P l*T ->
 (2*h<=j /\ j+2*h<=u)%nat -> (m<=h)%nat ->
 muL l^Z.of_nat (u-4*h)<=2^Z.of_nat m ->
 priceTest (lamNext l) U (lamNext l^Z.of_nat h*childWeight P l V) m ->
 priceTest l T (l^Z.of_nat u*V) j.
Proof.
 intros L B C J D A.
 rewrite !price_gain by (try apply lamNext_ge;lia).
 intro Y. pose proof (factor_pos P l L) as R.
 apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ R)).
 eapply Z.lt_le_trans;[|exact C]. eapply Z.le_lt_trans;[|exact Y].
 unfold childWeight.
 replace (factor P l*(gainAt l u j*V)) with (gainAt l u j*(factor P l*V)) by ring.
 apply Z.mul_le_mono_nonneg.
 - unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold muL;lia.
 - exact (age_lead l u j h m L J D A).
 - apply Z.mul_nonneg_nonneg;lia.
 - apply Z.mul_le_mono_nonneg_l;[lia|].
   assert (I:1<=l^3) by (pose proof (Z.pow_pos_nonneg l 3 ltac:(lia) ltac:(lia));lia).
   assert (F:1<=muL l) by (clear - L;unfold muL;lia).
   rewrite Z.mul_assoc. transitivity (1*V);[lia|].
   apply Z.mul_le_mono_nonneg_r;[lia|clear - F I;nia].
Qed.
End lin3e568_boost.

Module lin3e568_cut.
Import lin3e550_first lin3e40_w4 lin3e566_law lin3e567_age lin3e567_exact lin3e565_tail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap
 lin3e257_div.token lin3e257_div.bill lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save
 lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
Local Transparent lin3e257_exit.exitR.
Definition thirdOK k h := fitsThird k h (h/2).
Definition firstThird k x y :=
 1<=y /\ y<thirdLength x /\ forall h,h<thirdLength x -> (thirdOK k h <-> h<y).
End lin3e568_cut.

Module lin3e568_lead.
Import lin3e27_geo lin3e39_inst lin3e304_many lin3e549_second lin3e549_normal lin3e92_crossz lin3e83_law lin3e549_curve lin3e311_kappa lin3e550_scale
 lin3e550_gain lin3e566_law lin3e550_first lin3e568_ratio lin3e568_boost lin3e567_exact lin3e252_link lin3e514_deficit.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3 lin3e302_pure.factor lamT kapT.
Lemma growth_allowance t m :
 150*Z.of_nat t<=Z.of_nat m -> muL lam3^Z.of_nat t<=2^Z.of_nat m.
Proof.
 intro H. assert (B:0<=muL lam3<=2^150) by (unfold muL;pose proof high_scale;lia).
 transitivity ((2^150)^Z.of_nat t).
 - apply Z.pow_le_mono_l;lia.
 - rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Theorem third_lead k x h m :
 (6<=k)%nat -> (4*h<=x)%nat -> (m<=h)%nat ->
 150*Z.of_nat (x-4*h)<=Z.of_nat m ->
 fitsThird k h m -> accepts k x.
Proof.
 intros K J B A F. unfold fitsThird,thirdPrice,thirdBase in F.
 rewrite lam4_eq in F.
 pose proof (ceiling_step k 1 K (next_constant k 0 ltac:(lia) (root_constant k K))) as D.
 assert (G:(2*h<=x/2 /\ x/2+2*h<=x)%nat).
 { pose proof (Nat.div_mod x 2 ltac:(lia)). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). lia. }
 exact (child_lead (upstairs k) lam3 (basePrice k) (threshold k 1) (threshold k 2)
   x (x/2) h m (proj1 high_scale) (base_positive k K) D G B (growth_allowance _ _ A) F).
Qed.
Theorem early_refusal k x h :
 (6<=k)%nat -> firstPrice k x -> (4*h<=x)%nat ->
 fitsThird k h (h/2) -> 1201*Z.of_nat h<300*Z.of_nat x.
Proof.
 intros K X H F.
 assert (U:Z.of_nat (h/2)<150*Z.of_nat (x-4*h)).
 { apply Z.lt_nge. intro N.
   exact (Nat.lt_irrefl x (proj1 (X x) (third_lead k x h (h/2) K H
     ltac:(pose proof (Nat.Div0.mul_div_le h 2);lia) N F))). }
 pose proof (Nat.div_mod h 2 ltac:(lia)). pose proof (Nat.mod_upper_bound h 2 ltac:(lia)). lia.
Qed.
Lemma far_price k x : (60<=k)%nat -> firstPrice k x -> 20000<Z.of_nat x.
Proof.
 intros K X. pose proof (proj1 (second_before_root k x ltac:(lia) X)) as R.
 pose proof (uK_l k ltac:(lia)) as Y. unfold uK in Y. rewrite pK_l in R.
 assert (A:10000000+6*Z.of_nat k<=23*4^Z.of_nat k).
 { clear - K. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
 lia.
Qed.
End lin3e568_lead.

Module lin3e568_bound.
Import lin3e550_first lin3e565_seed lin3e565_tail lin3e568_lead lin3e568_cut.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap
 lin3e257_div.token lin3e257_div.bill lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save
 lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
Local Transparent lin3e257_exit.exitR.
Theorem lead_at_cut k x y :
 60<=k -> firstPrice k x -> firstThird k x y ->
 (1201*Z.of_nat (y-1)<300*Z.of_nat x)%Z.
Proof.
 intros K X (L & H & F).
 pose proof (far_price k x K X) as P.
 pose proof (third_tail x ltac:(lia)) as J. unfold thirdDate in J.
 apply (early_refusal k x (y-1) ltac:(lia) X ltac:(lia)).
 apply (proj2 (F (y-1) ltac:(lia))). lia.
Qed.
End lin3e568_bound.

Module lin3e572_real.
Import Individual62 lin3e41_tow lin3e229_hit lin3e257_gate lin3e35_kap lin3e550_first lin3e514_deficit lin3e437_six lin3e554_source lin3e554_guard
 lin3e476_step lin3e20_zone lin3e559_bill lin3e521_scale lin3e562_history lin3e563_hit lin3e563_land lin3e564_request lin3e565_seed lin3e565_tail
 lin3e566_law lin3e41_fin lin3e42_fast lin3e570_row lin3e570_tune lin3e570_block lin3e570_slots lin3e566_core lin3e572_short lin3e572_step
 lin3e572_depth lin3e513_gap lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K upperValue lin3e555_age.ageValue.
Local Transparent lin3e257_exit.exitR.
Definition secondData k x := rowDataOf (secondD k) (initialUpper k) x (jump_at k).
Definition thirdData k x := rowDataOf (d4K k 0 0 0)
  (nextBase (secondD k) (initialUpper k)) (thirdLength x) (riseHeight k).
Definition firstSeed k j := rest k 2 (firstToken k j).
Local Transparent upperValue.
End lin3e572_real.

Module lin3e572_frame.
Import Individual62 lin3e41_tow lin3e514_deficit lin3e437_six lin3e554_source lin3e555_age lin3e559_prefix lin3e566_law lin3e570_row lin3e572_start
 lin3e572_real.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e554_guard.upperValue ageValue.
Local Transparent lin3e257_exit.exitR.
Lemma size_second k : dP (secondD k)=upstairs k.
Proof. reflexivity. Qed.
Lemma seed_second k j : singleton (upstairs k) (firstSeed k j)=firstAbove k j.
Proof. reflexivity. Qed.
Lemma input_second k : rowIn (secondD k) (initialUpper k)=ageBase k.
Proof. unfold rowIn. rewrite scale3_here,offset3_here. reflexivity. Qed.
End lin3e572_frame.

Module lin3e595_mass.
Import lin3e530_ledger lin3e288_reserve lin3e27_geo lin3e39_inst lin3e549_gate lin3e257_measured lin3e546_gate lin3e223_place lin3e549_bounds
 lin3e549_second lin3e549_normal lin3e549_six lin3e550_scale lin3e551_call lin3e553_scan lin3e554_source lin3e504_hist lin3e523_paid lin3e555_age
 lin3e556_head lin3e557_band lin3e557_fields lin3e578_head lin3e595_range lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR upperAmount lam3 kap3K lin3e554_guard.upperValue ageValue
 lin3e257_forget.atR lin3e257_forget.moveR lin3h15_e504_hist.due lin3h15_e505_pay.exitPay lin3e257_div.token lin3e525_tick.lastPaid.
Local Transparent lin3e257_exit.exitR.
Lemma remove_gap l k r p delta :
 vL l k r=p+(l-1)*delta -> vL l k (r-delta)=p.
Proof. unfold vL. intros E. rewrite <- (Z.add_simpl_r p ((l-1)*delta)).
 rewrite <-E. ring.
Qed.
Theorem initial_mass k :
 (6<=k)%nat -> vL lam3 (kap3K k) (initialUpper k)=regularPrice k 0.
Proof.
 intro K. set (G:=Z.to_N (4096*(p4 (upperP k)*p4 (upperP k)))).
 assert (F:rich (upperP k) G) by (unfold rich,G;lia).
 pose proof (forecast_mass (lowD k 3) (due k 0) (4*0+3) (2*0+1) G
     ltac:(lia) (root_ready_cycle k 0 G K (safe_small k 11 K ltac:(lia)) F)) as B.
 rewrite as_upper,root_mass in B. unfold secondMass in B.
 pose proof (remove_gap _ _ _ _ _ B) as A.
 unfold initialUpper. rewrite (recover_price k 0 _ A). exact A.
Qed.
Theorem regular_mass k u :
 (6<=k)%nat -> vL lam3 (kap3K k) (ageBase k u)=regularPrice k u.
Proof.
 intro K. unfold ageBase,inputAt. rewrite scaled_mass,initial_mass by exact K.
 exact (eq_sym (price_shift k 0 u)).
Qed.
Local Open Scope nat_scope.
Lemma regular_amount k u z :
 6<=k -> rootCall k u z -> rootLimit k (callDate u) -> onCall k u z=ageBase k u.
Proof.
 intros K T R. assert (A:6<=k) by lia.
 destruct (proj2 (call_fields _ _ _ T)) as (G & F & E & Y).
 rewrite <-(recover_price _ _ _ (regular_mass k u K)). symmetry. apply recover_price.
 rewrite Y,root_forecast by exact A.
 pose proof (forecast_mass (lowD k 3) (due k 0) (4*u+3) (2*u+1) G
     ltac:(lia) (root_ready_cycle k u G A R F)) as B.
 rewrite as_upper,root_mass in B. unfold secondMass in B. rewrite E,Z.sub_diag,Z.mul_0_r,Z.add_0_r in B.
 exact B.
Qed.
Lemma regular_call_gate ka u z :
 (6<=ka)%nat -> rootCall ka u z -> rootLimit ka (callDate u) ->
 rootGate ka u.
Proof.
 intros K T L. assert (A:(6<=ka)%nat) by lia.
 destruct (proj2 (call_fields _ _ _ T)) as (G & Y & E & _).
 assert (D:callDate u=(2*rootAge u+3)%nat) by (unfold callDate,rootAge;lia).
 rewrite D in L. destruct (regular_gate _ _ _ K (at_four _ _ A L) Y) as (B & h & F).
 unfold rootGate. rewrite request_fields by exact A. rewrite <-E,N2Z.id,D.
 split;[reflexivity|]. split;[exact B|]. exists h,h,3%nat. exact F.
Qed.
End lin3e595_mass.

Module lin3e596_price.
Import lin3e530_ledger lin3e27_geo lin3e39_inst lin3e302_test lin3e549_gate lin3e304_many lin3e549_normal lin3e550_gain lin3e40_l3 lin3e554_source
 lin3e554_guard lin3e554_aged lin3e554_actual lin3e555_age lin3e555_order lin3e555_price lin3e596_base lin3e596_marker lin3e595_mass.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e551_call.onCall lin3e553_scan.upperAmount regularPrice lam3 kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma first_band ka :
 (6<=ka)%nat -> lo3K ka<=initialUpper ka /\ 0<=vL lam3 (kap3K ka) (initialUpper ka).
Proof. intro K. destruct (initial_band ka K) as [[A _] B]. exact (conj A B). Qed.
Theorem regular_order ka u j v k :
 (6<=ka)%nat -> (j<=u)%nat -> (k<=v)%nat -> (u<=v)%nat -> (j<=k)%nat ->
 upperValue ka u j<=upperValue ka v k.
Proof.
 intros K J B U I. pose proof (proj1 high_scale) as L.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (proj2 (first_band ka K))
    (gain_order lam3 u j v k L J B U I)) as E.
 rewrite <-!measured_value in E by assumption. unfold vL in E.
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (lam3-1) ltac:(lia))).
 exact (proj2 (Z.add_le_mono_r _ _ _) E).
Qed.
Theorem regular_within ka u v j :
 (6<=ka)%nat -> (j<=v<=u)%nat -> (j<=u/2)%nat ->
 upperValue ka u (u/2)<=M3K ka -> upperBand ka (upperValue ka v j).
Proof.
 intros K B I H. pose proof (Nat.Div0.mul_div_le u 2).
 split.
 - pose proof (regular_order ka 0 0 v j K (le_n _) ltac:(lia) ltac:(lia) ltac:(lia)) as A.
   rewrite age_at in A by lia. exact (Z.le_trans _ _ _ (proj1 (first_band ka K)) A).
 - exact (Z.le_trans _ _ _ (regular_order ka v j u (u/2) K ltac:(lia) ltac:(lia) ltac:(lia) I) H).
Qed.
Lemma regular_upper ka u :
 (6<=ka)%nat ->
 (secondTests ka u <-> upperValue ka u (u/2)<=M3K ka).
Proof.
 intro K. split.
 - intros [[_ H] _]. exact (proj2 (proj1 (H (u/2)%nat (le_n _)))).
 - intro B. pose proof (Nat.Div0.mul_div_le u 2).
   assert (P:forall j, (j<=u/2)%nat -> upperPass ka u j).
   { intros j J. apply (proj2 (marker_iff ka u j K J)).
     exact (regular_within ka u u j K ltac:(lia) J B). }
   split;[split|].
   + intros j J. exact (regular_within ka u (u-1) j K ltac:(lia) ltac:(lia) B).
   + intros j J. destruct (P j J) as (Y & L & _). exact (conj Y L).
   + intro E. exact (proj2 (proj2 (P (u/2)%nat (le_n _)))).
Qed.
Theorem regular_prices ka u j :
 (6<=ka)%nat ->
 (upperValue ka u j<=M3K ka <-> priceTest lam3 (threshold ka 1) (regularPrice ka u) j).
Proof.
 intro K. unfold upperValue,passAt,priceTest.
 rewrite exact_fit by exact (proj1 high_scale).
 rewrite level_threshold,<-regular_mass by exact K. reflexivity.
Qed.
Theorem regular_second ka u :
 (6<=ka)%nat -> (secondTests ka u <-> accepts ka u).
Proof.
 intro K. rewrite regular_upper by exact K. exact (regular_prices ka u _ K).
Qed.
End lin3e596_price.

Module lin3e596_hit.
Import lin3e41_tow lin3e229_hit lin3e271_full lin3e42_fast lin3e257_gate lin3e550_first lin3e40_l3 lin3e41_fin lin3e38_lvl lin3e514_deficit
 lin3e562_history lin3e391_narrow lin3e534_size lin3e563_hit lin3e563_land lin3e596_price lin3e596_child lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad outR lin3e553_scan.upperAmount
 lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL
 lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Transparent lin3e257_exit.exitR.
Lemma regular_last k x u : (6<=k)%nat -> firstPrice k x -> (u<x)%nat ->
 0<=lastAt k u<=M3K k.
Proof.
 intros K X H. destruct (proj2 (regular_second k u K) (proj2 (X u) H)) as [[_ B] _].
 destruct (proj1 (B (u/2)%nat (le_n _))) as [L U].
 unfold lastAt. split;[unfold lo3K in L;lia|exact U].
Qed.
Lemma regular_last_order k u v : (6<=k)%nat -> (u<=v)%nat -> lastAt k u<=lastAt k v.
Proof.
 intros K H. unfold lastAt. apply regular_order;try assumption;try (apply Nat.div_le_mono;lia);
   [pose proof (Nat.Div0.mul_div_le u 2)|pose proof (Nat.Div0.mul_div_le v 2)];lia.
Qed.
Lemma regular_bounds k x u :
 (6<=k)%nat -> firstPrice k x -> (u+3<x)%nat ->
 0<=askingHit k u /\ 4*askingHit k u<=p4 (extent k).
Proof.
 intros K X H.
 destruct (regular_last k x (S u) K X ltac:(lia)) as [A _].
 destruct (regular_last k x (S (S u)) K X ltac:(lia)) as [B C].
 destruct (regular_last k x (u+3) K X H) as [_ D].
 exact (narrow_value (d3K k 0 0 0) (lastAt k (S u)) (lastAt k (S (S u))) (lastAt k (u+3))
     (lvg3_T k ltac:(lia)) (regA_PL k 2 ltac:(lia))
     (conj A (regular_last_order k (S u) (u+3) K ltac:(lia))) B C D).
Qed.
Lemma regular_closed k x u :
 (6<=k)%nat -> firstPrice k x -> (u+3<x)%nat ->
 askingHit k u=hitY (upstairs k) (lastAt k (S u)) (lastAt k (S (S u))) (lastAt k (u+3)).
Proof.
 intros K X H.
 pose proof (lin3e271_full.train_price (d3K k 0 0 0) _ _ (lvg3_T k ltac:(lia))
   (proj1 (regular_last k x (S u) K X ltac:(lia))) (proj1 (regular_last k x (S (S u)) K X ltac:(lia)))) as E.
 change (dP (d3K k 0 0 0)) with (upstairs k) in E.
 unfold askingHit,askingFee. rewrite E. apply hit_closed. exact (regPL k 2 ltac:(lia)).
Qed.
Theorem regular_lands3 k x u :
 (6<=k)%nat -> firstPrice k x -> (u+3<x)%nat -> (u mod 4=1)%nat ->
 exists h, lands (d3K k h h 0) (lastAt k (u+3)) (askingFee k u).
Proof.
 intros K X H U.
 destruct (regular_bounds k x u K X H) as [L B].
 destruct (asking_ages k u U) as [J [A C]].
 assert (E:=regular_closed k x u K X H). rewrite A,C in E.
 rewrite E in L.
 destruct (regular_child k _ _ _ K J L) as [h W].
 rewrite <-E in L,W. exists h. split;[exact L|]. split;[|exact W].
 change (2*askingHit k u<=5*4^Z.of_nat (extent k)). rewrite p4_eq in B. lia.
Qed.
End lin3e596_hit.

Module lin3e597_stream.
Import lin3e41_tow lin3e39_inst lin3e288_reserve lin3e42_fast lin3e549_fee lin3e549_error lin3e550_first lin3e41_fin lin3e514_deficit lin3e437_six
 lin3e554_source lin3e562_history lin3e565_pass lin3e565_seed lin3e566_stream lin3e566_core lin3e565_tail lin3e596_hit.
Local Open Scope nat_scope.
Local Opaque lastAt.
Lemma rich_regular k x u :
 6<=k -> firstPrice k x -> u mod 4=1 -> u+3<x ->
 rich (upstairs k) (nextGap k u).
Proof.
 intros K X U H. destruct (regular_lands3 k x u K X H U) as [h L].
 exact (rich_return (upstairs k) (lastAt k (u+3)) (askingFee k u) (regA_PL k 2 ltac:(lia))
    (proj1 (regular_last k x (u+3) K X H)) (proj1 (proj2 L))).
Qed.
Local Open Scope Z_scope.
Lemma paid_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (localDate h+3<x)%nat ->
 payable4 (secondD k) (coreAt k h).
Proof.
 intros K X H. destruct (pay_cycle k h) as (A & B & C & D).
 unfold payable4. cbv zeta. change (dlam (secondD k)) with (lamT 1).
 change (dkap (secondD k)) with (kapT k 1).
 rewrite <-lam3_T,<-kap3K_T,<-A,<-B,<-C,<-D.
 exact (conj (proj1 (regular_last k x (localDate h) K X ltac:(lia)))
   (conj (regular_last k x (S (localDate h)) K X ltac:(lia))
    (conj (proj1 (regular_last k x (S (S (localDate h))) K X ltac:(lia)))
          (proj1 (regular_last k x (localDate h+3) K X H))))).
Qed.
Theorem ready_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 rowReady (secondD k) (initialUpper k) h.
Proof.
 intros K X H.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 pose proof (proj1 (third_tail x ltac:(lia))) as T.
 assert (A:(localDate (S h)+3<x)%nat) by (unfold localDate,thirdDate in *;lia).
 assert (B:(localDate h+3<x)%nat) by (unfold localDate in *;lia).
 assert (U:(localDate h mod 4=1)%nat) by
   (symmetry;apply (Nat.mod_unique _ _ (1+h));unfold localDate;lia).
 assert (D:LvD (secondD k)) by exact (lvg3_T k ltac:(lia)).
 unfold rowReady,cycleReady. split;[exact D|].
 split;[exact (regA_PL k 2 ltac:(lia))|]. split;[exact (paid_regular k x h K X B)|].
 rewrite <-step_core by exact (proj1 (proj2 D)). rewrite <-gap_cycle.
 exact (conj (paid_regular k x (S h) K X A) (rich_regular k x (localDate h) K X U B)).
Qed.
End lin3e597_stream.

Module lin3e597_mass.
Import lin3e27_geo lin3e257_exit lin3e530_ledger lin3e236_deposit lin3e41_tow lin3e39_inst lin3e259_origin lin3e549_weight lin3e302_test lin3e549_gate
 lin3e304_many lin3e549_second lin3e549_normal lin3e550_first lin3e437_six lin3e554_source lin3e555_age lin3e565_seed lin3e566_weight lin3e566_core
 lin3e565_tail lin3e40_w4 lin3e566_law lin3e595_mass lin3e252_amount lin3e252_cycle lin3e252_link lin3e597_stream lin3e567_identify.
Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3
 kap3K lin3e553_scan.upperAmount lin3e554_guard.upperValue ageValue lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL
 lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
Theorem mass_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 vL (lamT 2) (kapT k 2) (thirdInput k h)=thirdPrice k h.
Proof.
 intros K X H. rewrite real_send.
 pose proof (stream_mass (secondD k) (initialUpper k) h
    (fun i B=>ready_regular k x i K X ltac:(lia))) as M.
 unfold upMass in M.
 rewrite (next_offset3 k),(next_scale3 k),(scale3_here k),(offset3_here k) in M.
 assert (E:vL lam3 (kap3K k) (initialUpper k)=basePrice k)
    by (rewrite initial_mass by exact K;unfold regularPrice;rewrite Z.pow_0_r,Z.mul_1_l;reflexivity).
 rewrite E in M. exact M.
Qed.
Theorem formula_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 thirdInput k h=thirdValue k h.
Proof.
 intros K X H. unfold thirdValue. rewrite <-(mass_regular k x h K X H).
 pose proof third_growth. unfold vL. rewrite Z.add_simpl_r,Z.mul_comm,Z.div_mul by lia.
 reflexivity.
Qed.
Theorem progression_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 thirdInput k h=inputAt (lamT 2) (kapT k 2) (thirdValue k 0) h.
Proof.
 intros K X H.
 rewrite <-(formula_regular k x 0 K X ltac:(lia)),!real_send.
 rewrite (stream_law (secondD k) (initialUpper k) h
   (fun i B=>ready_regular k x i K X ltac:(lia))).
 rewrite (start_payment _ _ (ready_regular k x 0 K X ltac:(lia))). unfold childTerm. rewrite (next_offset3 k),(next_scale3 k). reflexivity.
Qed.
Theorem test_regular k x h m :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 (exitR (lamT 2) (kapT k 2) (thirdInput k h) m<=M4K k <->
    priceTest (lamT 2) (threshold k 2) (thirdPrice k h) m).
Proof.
 intros K X H. unfold priceTest. rewrite exact_fit by exact third_growth.
 rewrite (mass_regular k x h K X H). reflexivity.
Qed.
Local Transparent budget4.
Theorem budget_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 thirdValue k h=budget4 k (ageValue k (3+2*h) (1+2*h)).
Proof.
 intros K X H. rewrite <-(formula_regular k x h K X H),real_send.
 rewrite (calculated _ _ _ (ready_regular k x h K X H)). fold (coreAt k h).
 rewrite base_core. unfold income,linkPhi,nextCore,budget4,give4,cost4,next4. cbv zeta.
 rewrite scale3_here,offset3_here. change (dP (secondD k)) with (front3 k). reflexivity.
Qed.
End lin3e597_mass.

Module lin3e597_order.
Import lin3e27_geo lin3e523_paid lin3e524_update lin3e530_ledger lin3e236_deposit lin3e39_inst lin3e550_gain lin3e550_first lin3e40_l3 lin3e554_source
 lin3e554_guard lin3e555_age lin3e555_order lin3e565_seed lin3e565_tail lin3e40_w4 lin3e566_law lin3e596_price lin3e252_formula lin3e252_tiny
 lin3e252_range lin3e567_age lin3e597_mass lin3e567_class.
Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3
 kap3K lin3e553_scan.upperAmount lin3e549_normal.regularPrice upperValue ageValue lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL
 lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
Lemma zero_regular k x :
 (6<=k)%nat -> firstPrice k x ->
 tiny4 k (ageValue k 3 1).
Proof.
 intros K X. pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as H.
 pose proof (kap3_positive k ltac:(lia)) as C.
 assert (A:0<=ageValue k 3 1).
 { pose proof (regular_order k 0 0 4 1 K ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
   rewrite !age_at in E by lia.
   pose proof (proj1 (first_band k K)) as B. unfold lo3K in B.
   change (initialUpper k<=ageValue k 3 1) in E. lia. }
 split;[exact A|]. split;[exact C|]. apply (reserve4 _ _ _ (M3K k) A C).
 - change ((4^Z.of_nat (front3 k)-(12*Z.of_nat (front3 k)+16))/4<=4^Z.of_nat (front3 k)).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (front3 k)) ltac:(lia)). lia.
 - assert (U:upperValue k 14 1<=M3K k).
   { destruct (proj2 (regular_second k 14 K) (proj2 (X 14%nat) ltac:(lia))) as [[_ F] _].
     exact (proj2 (proj1 (F 1%nat ltac:(change (1<=7)%nat;lia)))). }
   eapply Z.le_trans;[|exact (vL_mono' lam3 (proj1 high_scale) _ _ _ U)].
   rewrite age_at by lia. rewrite !age_mass.
   change (Z.of_nat (14-1)) with 13. change (Z.of_nat 3) with 3.
   replace (lam3^13) with (lam3^10*lam3^3) by (rewrite <-Z.pow_add_r by lia;reflexivity).
   apply Z.eq_le_incl;ring.
Qed.
Theorem band_regular k x :
 (6<=k)%nat -> firstPrice k x ->
 lo4K k<=thirdValue k 0<=M4K k /\ 0<=vL (lamT 2) (kapT k 2) (thirdValue k 0).
Proof.
 intros K X. pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as L.
 pose proof (third_tail x ltac:(lia)) as T.
 rewrite (budget_regular k x 0 K X ltac:(unfold thirdDate in T;lia)).
 exact (fourth_range k _ ltac:(lia) (zero_regular k x K X)).
Qed.
Lemma iter_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 thirdValue k h=inputAt (lamT 2) (kapT k 2) (thirdValue k 0) h.
Proof.
 intros K X H. rewrite <-(formula_regular k x h K X H). exact (progression_regular k x h K X H).
Qed.
Lemma gain_regular k x h j :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat -> (j<=h)%nat ->
 vL (lamT 2) (kapT k 2) (thirdMarker k h j)=gainAt (lamT 2) h j*vL (lamT 2) (kapT k 2) (thirdValue k 0).
Proof.
 intros K X H J. unfold thirdMarker. rewrite (iter_regular k x h K X H).
 unfold inputAt,gainAt. rewrite exit_mass,scaled_mass by (exact third_growth || lia). ring.
Qed.
Lemma order_regular k x u j v m :
 (6<=k)%nat -> firstPrice k x -> (v<thirdLength x)%nat ->
 (j<=u)%nat -> (m<=v)%nat -> (u<=v)%nat -> (j<=m)%nat ->
 thirdMarker k u j<=thirdMarker k v m.
Proof.
 intros K X H J B U I. pose proof third_growth as L.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (proj2 (band_regular k x K X))
    (gain_order (lamT 2) u j v m L J B U I)) as E.
 rewrite <-(gain_regular k x u j K X ltac:(lia) J),<-(gain_regular k x v m K X H B) in E.
 unfold vL in E. apply (proj2 (Z.mul_le_mono_pos_l _ _ (lamT 2-1) ltac:(lia))).
 exact (proj2 (Z.add_le_mono_r _ _ _) E).
Qed.
Lemma age_regular k x h j :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat -> (j<=h)%nat ->
 thirdMarker k h j=diagonalAge k (3+2*(h-j)) (1+2*(h-j)) j.
Proof.
 intros K X H J.
 assert (E:forall t,(t<=h)%nat ->
   thirdValue k t=inputAt (lamT 2) (kapT k 2) (thirdValue k 0) t).
 { intros t B. rewrite <-(formula_regular k x t K X ltac:(lia)). apply (progression_regular k x);try assumption;lia. }
 unfold thirdMarker. rewrite (E h (le_n _)).
 change (passAt (lamT 2) (kapT k 2) (thirdValue k 0) h j=
    diagonalAge k (3+2*(h-j)) (1+2*(h-j)) j).
 rewrite read_marker by (exact third_growth || lia).
 rewrite <-(E (h-j)%nat ltac:(lia)),(budget_regular k x (h-j) K X ltac:(lia)). reflexivity.
Qed.
End lin3e597_order.

Module lin3e597_cut.
Import lin3e550_first lin3e565_seed lin3e565_tail lin3e40_w4 lin3e566_law lin3e567_age lin3e567_order lin3e567_exact lin3e568_cut lin3e597_mass
 lin3e597_order lin3e568_lead.
Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e554_guard.upperValue lin3e555_age.ageValue
 lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
Lemma priced_regular k x h :
 6<=k -> firstPrice k x -> h<thirdLength x ->
 (thirdOK k h <-> (thirdMarker k h (h/2)<=M4K k)%Z).
Proof.
 intros K X H. unfold thirdOK,fitsThird.
 rewrite <-(test_regular k x h (h/2) K X H),(formula_regular k x h K X H). reflexivity.
Qed.
Lemma earlier_regular k x h t :
 6<=k -> firstPrice k x -> t<thirdLength x -> h<=t -> thirdOK k t -> thirdOK k h.
Proof.
 intros K X H B. rewrite (priced_regular k x h K X ltac:(lia)),(priced_regular k x t K X H).
 intro U. eapply Z.le_trans;[|exact U].
 apply (order_regular k x h (h/2) t (t/2) K X H);try assumption.
 - pose proof (Nat.Div0.mul_div_le h 2);lia.
 - pose proof (Nat.Div0.mul_div_le t 2);lia.
 - apply Nat.div_le_mono;lia.
Qed.
Definition thirdLimit k x y :=
 1<=y /\ y<=thirdLength x /\ forall h,h<thirdLength x -> (thirdOK k h <-> h<y).
Lemma below_length k x y : firstThird k x y -> thirdLimit k x y.
Proof. unfold firstThird,thirdLimit. intros (A & B & C). split;[exact A|split;[apply Nat.lt_le_incl;exact B|exact C]]. Qed.
Theorem regular_limit k x :
 6<=k -> firstPrice k x -> exists! y,thirdLimit k x y.
Proof.
 intros K X. pose proof (proj1 (proj2 (second_before_root k x K X))) as P.
 pose proof (third_tail x ltac:(lia)) as J. unfold thirdDate in J.
 set (q:=thirdLength x) in *.
 assert (B:thirdOK k 0).
 { apply (proj2 (priced_regular k x 0 K X ltac:(fold q;lia))).
   unfold thirdMarker. rewrite marker_zero by exact third_growth.
   exact (proj2 (proj1 (band_regular k x K X))). }
 assert (A:forall h,h<=q -> (h<q -> ~thirdOK k h) -> exists y,thirdLimit k x y).
 { intros h. induction h as [|h IH];intros L N;[exfalso;apply N;[lia|exact B]|].
   destruct (Z_le_dec (thirdMarker k h (h/2)) (M4K k)) as [U|U].
   - pose proof (proj2 (priced_regular k x h K X ltac:(fold q;lia)) U) as F.
     exists (S h). split;[lia|]. split;[exact L|]. intros t T. fold q in T.
     split.
     + intros V. apply Nat.lt_nge. intro Y.
       exact (N ltac:(lia) (earlier_regular k x (S h) t K X T Y V)).
     + intro W. exact (earlier_regular k x t h K X ltac:(fold q;lia) ltac:(lia) F).
   - apply IH;[lia|]. intros _ F. exact (U (proj1 (priced_regular k x h K X ltac:(fold q;lia)) F)). }
 destruct (A q (le_n _) (fun H=>False_rect _ (Nat.lt_irrefl _ H))) as [y Y].
 exists y. split;[exact Y|]. intros z Z0.
 destruct Y as (_ & L & F). destruct Z0 as (_ & M & G).
 destruct (Nat.lt_trichotomy z y) as [V|[V|V]].
 - exact (False_rect _ (Nat.lt_irrefl z (proj1 (G z ltac:(lia)) (proj2 (F z ltac:(lia)) V)))).
 - lia.
 - exact (False_rect _ (Nat.lt_irrefl y (proj1 (F y ltac:(lia)) (proj2 (G y ltac:(lia)) V)))).
Qed.
Lemma limit_guard k x y :
 thirdLimit k x y -> (firstThird k x y \/ y=thirdLength x).
Proof.
 intros (B & L & F). destruct (Nat.eq_dec y (thirdLength x));[now right|].
 left. split;[exact B|]. split;[lia|exact F].
Qed.
Theorem limit_bound k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 (1201*Z.of_nat (y-1)<300*Z.of_nat x)%Z.
Proof.
 intros K X (B & L & F). pose proof (proj1 (proj2 (second_before_root k x K X))). pose proof (third_tail x ltac:(lia)) as T.
 apply (early_refusal k);[exact K|exact X|unfold thirdDate in T;lia|].
 exact (proj2 (F (y-1) ltac:(lia)) ltac:(lia)).
Qed.
Lemma strict_limit k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 (19216<=Z.of_nat x)%Z -> firstThird k x y.
Proof.
 intros K X Y L. destruct (limit_guard _ _ _ Y) as [A|A];[exact A|].
 pose proof (third_tail x ltac:(lia)) as T. unfold thirdDate in T.
 pose proof (limit_bound k x y K X Y). pose proof (proj1 Y). lia.
Qed.
End lin3e597_cut.

Module lin3e597_permit.
Import lin3e27_geo lin3e39_link lin3e93_sweep lin3e39_inst lin3e9_inv lin3e20_zone lin3e550_first lin3e537_cross lin3e41_fin lin3e514_deficit
 lin3e15_ucls lin3e516_digit lin3e555_age lin3e565_tail lin3e40_w4 lin3e566_law lin3e252_amount lin3e252_range lin3e567_tests lin3e567_class
 lin3e537_test lin3e567_age lin3e567_order lin3e537_single lin3e39_ncfz lin3e597_order lin3e596_digit lin3e538_tests.
Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3
 kap3K lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e554_guard.upperValue ageValue lin3e230_cost.thirdGap lin3e257_div.bill
 lin3e227_upper.tollL lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save budget4 lamT kapT.
Lemma fourth_regular k a b j :
 (6<=k)%nat -> (k+10<=41+16*a)%nat ->
 diagonalAge k a b j mod mZ (k+9)=c4h k.
Proof.
 intros K H. rewrite c4h_eq.
 apply (proj2 (class_divides _ _ _ _ _
    (res_tower k (k+9) 2 ltac:(lia) (Hj9 k ltac:(lia))) fourth_prime)).
 unfold diagonalAge,mZ. rewrite <-p4_eq.
 pose proof (proj2 (odd_width _ _ (S (k+9)) (regular_digit k a b K)) ltac:(lia)) as D.
 induction j as [|j IH].
 - change (p4 (S (k+9)) | 15*vL (lamT 2) (kapT k 2) (budget4 k (ageValue k a b))). rewrite (fourth_factor k (ageValue k a b)) by lia.
   rewrite Z.mul_assoc,(Z.mul_comm 15),<-Z.mul_assoc.
   apply Z.divide_mul_r. exact D.
 - change (p4 (S (k+9)) | 15*vL (lamT 2) (kapT k 2) (reG (lamT 2) (kapT k 2) (diagonalAge k a b j))). rewrite vL_reG.
   rewrite Z.mul_assoc,(Z.mul_comm 15),<-Z.mul_assoc.
   apply Z.divide_mul_r. exact IH.
Qed.
Theorem regular_diagonal k a b j :
 let d:=(2+2*a)%nat in let v:=diagonalAge k a b j in
 (6<=k)%nat -> (8<=d /\ b<=d /\ 4*j<=d)%nat ->
 lo4K k<=v<=M4K k -> fourthTests k v.
Proof.
 intros d v K J B.
 destruct (le_dec 60 k) as [L|L];[exact (diagonal_tests k a b j L J B)|].
 set (P:=Pnx (upstairs k)).
 assert (H:(4<=P)%nat) by (unfold P,Pnx;lia).
 exact (next_tests P (k+9) (c4h k) (lamT 2) (kapT k 2) _ _ _ v H
     (lvg4_K k ltac:(lia)) B (fourth_regular k a b j K ltac:(unfold d in J;lia))).
Qed.
Local Open Scope nat_scope.
Theorem iff_regular ka x :
 6<=ka -> (lo4K ka<=x<=M4K ka)%Z ->
 (loneAdmission (d4K ka 0 0 0) x <-> fourthTests ka x).
Proof.
 intros K B. set (C:=Pnx (upstairs ka)).
 assert (U:4<=C) by (unfold C,Pnx;lia).
 pose proof (single_iff C (Z.to_N x) ltac:(lia)) as E.
 split.
 - intros [[_ [_ [_ T]]] M].
   change (Forall (fun r=>(lo4K ka<=r<=M4K ka)%Z /\ LandG ucb3 C (Z.to_N r)) [x]) in T.
   inversion T as [|? ? [_ A] _]. exact (conj (proj1 E A) M).
 - intros [A M]. split;[|exact M].
   split;[exact (lvg4_K ka ltac:(lia))|]. split;[exact U|].
   split;[constructor|].
   change (Forall (fun r=>(lo4K ka<=r<=M4K ka)%Z /\ LandG ucb3 C (Z.to_N r)) [x]).
   constructor;[exact (conj B (proj2 E A))|constructor].
Qed.
Local Open Scope Z_scope.
Theorem admt_regular k x h j :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat -> (j<=h /\ 2*j<=h+2)%nat ->
 let v:=thirdMarker k h j in
 lo4K k<=v<=M4K k -> loneAdmission (d4K k 0 0 0) v.
Proof.
 intros K X H [J M] v B. apply (proj2 (iff_regular k v K B)).
 unfold v in B |- *. rewrite (age_regular k x h j K X H J) in B |- *.
 apply regular_diagonal;try assumption;lia.
Qed.
Lemma lower_regular k x h j :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat -> (j<=h)%nat ->
 lo4K k<=thirdMarker k h j.
Proof.
 intros K X H J. pose proof (order_regular k x 0 0 h j K X H ltac:(lia) J ltac:(lia) ltac:(lia)) as E.
 unfold thirdMarker at 1 in E. rewrite marker_zero in E by exact third_growth.
 exact (Z.le_trans _ _ _ (proj1 (proj1 (band_regular k x K X))) E).
Qed.
End lin3e597_permit.

Module lin3i12_two.
Import lin3e27_geo lin3e39_inst lin3e549_second lin3e549_normal lin3e554_source lin3e595_mass.
Local Open Scope Z_scope.
Local Opaque Z.pow lin3e35_kap.P0K lamT kapT lin3e227_upper.tollL lam3.
Lemma second_start k : (6<=k)%nat -> vL lam3 (kap3K k) (initialUpper k)=basePrice k.
Proof.
 intro K. rewrite initial_mass by lia. unfold regularPrice. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
End lin3i12_two.
