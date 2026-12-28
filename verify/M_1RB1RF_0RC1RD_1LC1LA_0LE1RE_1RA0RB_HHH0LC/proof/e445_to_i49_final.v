(* 54 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk c7_to_e531_head d0_to_e18_cycle e0_to_e0_fastphi e107_to_e472_return e110_to_e766_turn e111_conv_to_int e111_to_e111_item
 e112_to_e216_room e121_to_e202_path e126_to_e402_gate e131_to_f79_base e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e206_to_e482_bill e206_to_e618_low
 e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e237_to_xx0_contact e252_to_e620_drop e270_to_e615_leaf e27_to_e38_up
 e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge
 e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e407_to_e490_ten e478_to_e478_gen e494_to_h10_route e495_to_e498_short e516_to_e581_gate e522_to_e596_marker
 e540_to_e559_prefix e595_to_e595_mass e596_child_to_child e74_to_e96_ind e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi h17_to_x17_mark.
From L3 Require lin3e641_seed lin3e679_early.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e596_hit.
Import lin3e437_six lin3e549_curve lin3e549_normal lin3e554_source lin3e554_guard lin3e562_history lin3e563_land lin3e566_law lin3e570_row lin3e573_order
 lin3e583_link lin3e595_mass lin3e596_child.
Local Open Scope nat_scope.
Lemma second_capital k : 4<=k -> (0<capital (secondD k) (initialUpper k))%Z.
Proof.
 intro K. unfold capital. rewrite scale3_here,offset3_here,(initial_mass k K).
 unfold regularPrice. rewrite Z.mul_1_l. exact (base_positive k K).
Qed.

Lemma second_age k u : rowPrice (secondD k) (initialUpper k) u=lastAt k u.
Proof.
 unfold rowPrice,lastAt,upperValue. rewrite scale3_here,offset3_here. reflexivity.
Qed.

Lemma regular_accept3 k u p : 6<=k -> u mod 4=1 ->
 priceAccepts (secondD k) (initialUpper k) u p.
Proof.
 intros K U. unfold priceAccepts. rewrite !second_age.
 destruct (asking_ages k u U) as (J & A & B). rewrite A,B. intro Pos.
 destruct (regular_child k _ _ p K J Pos) as [w W].
 exists w,w,0. apply orb_true_iff. left. apply orb_true_iff. left. exact W.
Qed.
End lin3e596_hit.

Module lin3e596_price.
Import lin3e530_ledger lin3e27_geo lin3e39_inst lin3e302_test lin3e549_gate lin3e304_many lin3e549_normal lin3e550_gain lin3e40_l3 lin3e554_source
 lin3e554_guard lin3e554_aged lin3e554_actual lin3e555_age lin3e555_order lin3e555_price lin3e596_base lin3e596_marker lin3e595_mass.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque regularPrice lam3 kap3K.
Lemma first_band ka :
 (4<=ka)%nat -> lo3K ka<=initialUpper ka /\ 0<=vL lam3 (kap3K ka) (initialUpper ka).
Proof. intro K. destruct (initial_band ka K) as [[A _] B]. exact (conj A B). Qed.
Theorem regular_order ka u j v k :
 (4<=ka)%nat -> (j<=u)%nat -> (k<=v)%nat -> (u<=v)%nat -> (j<=k)%nat ->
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
 (4<=ka)%nat -> (j<=v<=u)%nat -> (j<=u/2)%nat ->
 upperValue ka u (u/2)<=M3K ka -> upperBand ka (upperValue ka v j).
Proof.
 intros K B I H. pose proof (Nat.Div0.mul_div_le u 2).
 split.
 - pose proof (regular_order ka 0 0 v j K (le_n _) ltac:(lia) ltac:(lia) ltac:(lia)) as A.
   rewrite age_at in A by lia. exact (Z.le_trans _ _ _ (proj1 (first_band ka K)) A).
 - exact (Z.le_trans _ _ _ (regular_order ka v j u (u/2) K ltac:(lia) ltac:(lia) ltac:(lia) I) H).
Qed.
Lemma regular_upper ka u :
 (4<=ka)%nat ->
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
 (4<=ka)%nat ->
 (upperValue ka u j<=M3K ka <-> priceTest lam3 (threshold ka 1) (regularPrice ka u) j).
Proof.
 intro K. unfold upperValue,passAt,priceTest.
 rewrite exact_fit by exact (proj1 high_scale).
 rewrite level_threshold,<-regular_mass by exact K. reflexivity.
Qed.
Theorem regular_second ka u :
 (4<=ka)%nat -> (secondTests ka u <-> accepts ka u).
Proof.
 intro K. rewrite regular_upper by exact K. exact (regular_prices ka u _ K).
Qed.
End lin3e596_price.

Module lin3e596_link.
Import Individual62 lin3e525_tick lin3e35_kap lin3e550_first lin3e40_l3 lin3e514_deficit lin3e437_six lin3e554_source lin3e503_direct lin3e554_actual
 lin3e555_age lin3e476_step lin3e20_zone lin3e521_scale lin3e564_request lin3e565_tail lin3e566_law lin3e42_fast lin3e552_start lin3e570_row lin3e562_exit
 lin3e572_real lin3e596_price lin3e596_marker lin3e596_hit lin3e93_sweep lin3e566_stream lin3e583_block lin3e583_link lin3e583_depth.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid.
Lemma second_funded k u :
 4<=k -> lin3e549_normal.accepts k u -> rowFund (secondD k) (initialUpper k) u.
Proof.
 intros K A. pose proof (proj2 (regular_second k u K) A) as B.
 pose proof (proj1 (proj2 (proj1 B) (u/2) (le_n _))) as T.
 pose proof (proj2 (proj2 (proj2 (marker_iff k u (u/2) K (le_n _)) T))) as M.
 unfold rowFund,rowIn,rowList. rewrite scale3_here,offset3_here.
 split.
 - assert (H:exists a, spare a=u mod 2).
   { pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
     destruct (Nat.eq_dec (u mod 2) 0);[exists (Some 0%N)|exists (@None N)];cbn [spare];lia. }
   destruct H as [a H].
   exact (proj1 (proj2 (bill_equiv k u a ltac:(lia) H) B) (k+7) (k+8) 3).
 - change (merge_test (upstairs k) (D03K k) (lastPaid (upstairs k) (ageBase k u) (upperList k u))).
   rewrite (proj1 (upper_paid k u 0 0 0)). exact M.
Qed.

Lemma regular_paid3 k x u :
 4<=k -> firstPrice k x -> u<x -> rowFund (secondD k) (initialUpper k) u.
Proof. intros K X U. exact (second_funded k u K (proj2 (X u) U)). Qed.

Theorem regular_link k x i :
 6<=k -> firstPrice k x -> riseHeight k+3<=i ->
 routeLink i (secondData k x) (thirdData k x).
Proof.
 intros K X Cap. pose proof (proj1 (proj2 (second_before_root k x K X))) as L.
 pose proof (proj1 (third_tail x ltac:(lia))) as H.
 split;[exact (conj eq_refl (conj (eq_sym (next_scale3 k)) (eq_sym (next_offset3 k))))|].
 split;[reflexivity|]. split;[reflexivity|].
 refine (accepted_guard (secondD k) (initialUpper k) i x (thirdLength x) (jump_at k)
   (regA_PL k 2 ltac:(lia)) (start_spacing k) _ H Cap
   (Z.lt_le_incl _ _ (second_capital k ltac:(lia))) _ _).
 - change (jump_at k+6<=PEof (upstairs k)). rewrite exponent_distance. unfold P0K. lia.
 - intros u U. exact (regular_paid3 k x u ltac:(lia) X ltac:(lia)).
 - intros u _ J. exact (regular_accept3 k u _ K J).
Qed.

Theorem ready_regular k x h :
 6<=k -> firstPrice k x -> h<thirdLength x ->
 rowReady (secondD k) (initialUpper k) h.
Proof.
 intros K X H. destruct (regular_link k x (riseHeight k+3) K X (le_n _))
   as (_ & _ & _ & R & _ & _ & _ & _ & Pay & _).
 exact (route_ready _ _ _ R (Pay h (Nat.lt_le_incl _ _ H)) (Pay (S h) H)).
Qed.
End lin3e596_link.

Module lin3e597_mass.
Import lin3e27_geo lin3e257_exit lin3e530_ledger lin3e236_deposit lin3e41_tow lin3e39_inst lin3e259_origin lin3e549_weight lin3e302_test lin3e549_gate
 lin3e304_many lin3e549_second lin3e549_normal lin3e550_first lin3e437_six lin3e554_source lin3e555_age lin3e565_seed lin3e566_weight lin3e566_core
 lin3e565_tail lin3e40_w4 lin3e566_law lin3e595_mass lin3e252_amount lin3e596_link lin3e567_identify.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K ageValue.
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
    by (rewrite initial_mass by exact (lin3r_rules.le_4_6 _ K);unfold regularPrice;rewrite Z.pow_0_r,Z.mul_1_l;reflexivity).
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
 rewrite base_core. unfold income,linkPhi,nextCore,budget4,lin3e237_budget.rowBudget. cbv zeta.
 rewrite scale3_here,offset3_here. change (dP (secondD k)) with (front3 k). reflexivity.
Qed.
End lin3e597_mass.

Module lin3e597_order.
Import lin3e27_geo lin3e523_paid lin3e524_update lin3e530_ledger lin3e236_deposit lin3e39_inst lin3e550_gain lin3e550_first lin3e40_l3 lin3e554_source
 lin3e554_guard lin3e555_age lin3e555_order lin3e565_seed lin3e565_tail lin3e40_w4 lin3e566_law lin3e596_price lin3e252_range lin3e567_age
 lin3e597_mass lin3e567_class.
Local Open Scope Z_scope.
Local Opaque lam3 upperValue ageValue.
Lemma zero_regular k x :
 (6<=k)%nat -> firstPrice k x ->
 tiny4 k (ageValue k 3 1).
Proof.
 intros K X. pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as H.
 pose proof (kap3_positive k ltac:(lia)) as C.
 assert (A:0<=ageValue k 3 1).
 { pose proof (regular_order k 0 0 4 1 (lin3r_rules.le_4_6 _ K) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
   rewrite !age_at in E by lia.
   pose proof (proj1 (first_band k (lin3r_rules.le_4_6 _ K))) as B. unfold lo3K in B.
   change (initialUpper k<=ageValue k 3 1) in E. lia. }
 split;[exact A|]. split;[exact C|]. apply (reserve4 _ _ _ (M3K k) A C).
 - change ((4^Z.of_nat (front3 k)-(12*Z.of_nat (front3 k)+16))/4<=4^Z.of_nat (front3 k)).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (front3 k)) ltac:(lia)). lia.
 - assert (U:upperValue k 14 1<=M3K k).
   { destruct (proj2 (regular_second k 14 (lin3r_rules.le_4_6 _ K)) (proj2 (X 14%nat) ltac:(lia))) as [[_ F] _].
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
 lin3e597_order.
Local Open Scope nat_scope.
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
End lin3e597_cut.

Module lin3e569_position.
Import lin3e530_ledger lin3e39_inst lin3e566_law.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lamT kapT.
Definition thirdList k h :=
 ledger (lamT 2) (kapT k 2) (thirdValue k 0) h (h/2).
End lin3e569_position.

Module lin3e597_permit.
Import lin3e27_geo lin3e39_link lin3e93_sweep lin3e39_inst lin3e9_inv lin3e20_zone lin3e550_first lin3e537_cross lin3e41_fin lin3e514_deficit
 lin3e15_ucls lin3e516_digit lin3e555_age lin3e565_tail lin3e40_w4 lin3e566_law lin3e252_amount lin3e252_range lin3e567_tests lin3e567_class
 lin3e537_test lin3e567_age lin3e567_order lin3e39_ncfz lin3e597_order lin3e596_digit.
Local Open Scope Z_scope.
Local Opaque ageValue budget4 lamT kapT.
Lemma fourth_regular k a b j :
 (4<=k)%nat -> (k+10<=41+16*a)%nat ->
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
 (4<=k)%nat -> (8<=d /\ b<=d /\ 4*j<=d)%nat ->
 lo4K k<=v<=M4K k -> fourthTests k v.
Proof.
 intros d v K J B.
 destruct (le_dec 60 k) as [L|L];[exact (diagonal_tests k a b j L J B)|].
 set (P:=Pnx (upstairs k)).
 assert (H:(4<=P)%nat) by (unfold P,Pnx;lia).
 exact (lin3e522_pattern.class_tests P v
     (lvg4_K k ltac:(lia)) B (fourth_regular k a b j K ltac:(unfold d in J;lia))).
Qed.
Local Open Scope nat_scope.
Theorem iff_regular ka x :
 4<=ka -> (lo4K ka<=x<=M4K ka)%Z ->
 (loneAdmission (d4K ka 0 0 0) x <-> fourthTests ka x).
Proof.
 intros K B. set (C:=Pnx (upstairs ka)).
 assert (U:4<=C) by (unfold C,Pnx;lia).
 split.
 - intros [[_ [_ [_ T]]] M].
   change (Forall (fun r=>(lo4K ka<=r<=M4K ka)%Z /\ LandG ucb3 C (Z.to_N r)) [x]) in T.
   inversion T as [|? ? [_ A] _]. exact (conj A M).
 - intros [A M]. split;[|exact M].
   split;[exact (lvg4_K ka ltac:(lia))|]. split;[exact U|].
   split;[constructor|].
   change (Forall (fun r=>(lo4K ka<=r<=M4K ka)%Z /\ LandG ucb3 C (Z.to_N r)) [x]).
   constructor;[exact (conj B A)|constructor].
Qed.
Local Open Scope Z_scope.
Theorem admt_regular k x h j :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat -> (j<=h /\ 2*j<=h+2)%nat ->
 let v:=thirdMarker k h j in
 lo4K k<=v<=M4K k -> loneAdmission (d4K k 0 0 0) v.
Proof.
 intros K X H [J M] v B. apply (proj2 (iff_regular k v (lin3r_rules.le_4_6 _ K) B)).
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

Module lin3e597_fund.
Import lin3e530_ledger lin3e39_inst lin3e550_first lin3e537_cross lin3e41_fin lin3e437_six lin3e554_source lin3e565_seed lin3e566_weight lin3e566_core
 lin3e565_tail lin3e40_w4 lin3e566_law lin3e567_age lin3e569_scan lin3e569_position lin3e597_order lin3e597_cut lin3e597_mass lin3e570_row
 lin3e572_step lin3e597_permit lin3e596_link.
Local Open Scope nat_scope.
Local Opaque lamT kapT.
Lemma at_regular k x h j :
 6<=k -> firstPrice k x -> h<thirdLength x ->
 passAt (lamT 2) (kapT k 2) (thirdValue k 0) h j=thirdMarker k h j.
Proof. intros K X H. unfold passAt. rewrite <-(iter_regular k x h K X H). reflexivity. Qed.
Lemma prior_regular k x y h j :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h<y -> j<=h/2 ->
 loneAdmission (d4K k 0 0 0) (thirdMarker k h j).
Proof.
 intros K X (B & L & F) H J. pose proof (Nat.Div0.mul_div_le h 2).
 pose proof (proj1 (priced_regular k x h K X ltac:(lia)) (proj2 (F h ltac:(lia)) H)) as U.
 apply (admt_regular k x h j K X ltac:(lia) ltac:(lia)).
 split;[exact (lower_regular k x h j K X ltac:(lia) ltac:(lia))|].
 exact (Z.le_trans _ _ _ (order_regular k x h j h (h/2) K X ltac:(lia) ltac:(lia) ltac:(lia) (le_n _) J) U).
Qed.
Lemma previous_regular k x y h j :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h<=y -> j<h/2 ->
 (lo4K k<=passAt (lamT 2) (kapT k 2) (thirdValue k 0) (h-1) j<=M4K k)%Z.
Proof.
 intros K X Y H J. pose proof (Nat.Div0.mul_div_le h 2).
 pose proof (Nat.div_mod (h-1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (h-1) 2 ltac:(lia)).
 pose proof (proj1 (proj2 Y)).
 rewrite (at_regular k x (h-1) j K X ltac:(lia)).
 exact (proj1 (lone_range _ _ (prior_regular k x y (h-1) j K X Y ltac:(lia) ltac:(lia)))).
Qed.
Theorem scan_regular k x y h :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h<y ->
 fundedScan (d4K k 0 0 0) (thirdValue k h) (thirdList k h).
Proof.
 intros K X Y H. pose proof (proj1 (proj2 Y)) as L.
 rewrite (iter_regular k x h K X ltac:(lia)). unfold thirdList.
 apply scan_ledger;[exact third_growth|pose proof (Nat.Div0.mul_div_le h 2);lia| |].
 - intros j J. exact (previous_regular k x y h j K X Y ltac:(lia) J).
 - intros j J. rewrite (at_regular k x h j K X ltac:(lia)).
   exact (prior_regular k x y h j K X Y H J).
Qed.
Theorem scan_iff_regular k x y h :
 6<=k -> firstPrice k x -> thirdLimit k x y -> h<thirdLength x ->
 (fundedScan (d4K k 0 0 0) (thirdValue k h) (thirdList k h) <-> h<y).
Proof.
 intros K X Y H. split;[|exact (scan_regular k x y h K X Y)].
 intros [B _]. apply (proj1 (proj2 (proj2 Y) h H)).
 apply (proj2 (priced_regular k x h K X H)).
 rewrite (iter_regular k x h K X H) in B. rewrite <-(at_regular k x h (h/2) K X H).
 exact (scan_final (d4K k 0 0 0) (lamT 2) (kapT k 2) (thirdValue k 0) h (h/2)
   third_growth ltac:(pose proof (Nat.Div0.mul_div_le h 2);lia) B).
Qed.
Lemma start_regular k x :
 6<=k -> firstPrice k x -> nextBase (secondD k) (initialUpper k)=thirdValue k 0.
Proof.
 intros K X. pose proof (proj1 (proj2 (second_before_root k x K X))).
 pose proof (third_tail x ltac:(lia)) as T. unfold thirdDate in T.
 assert (J:0<thirdLength x) by lia.
 rewrite <-(formula_regular k x 0 K X J),real_send.
 exact (eq_sym (start_payment _ _ (ready_regular k x 0 K X J))).
Qed.
Theorem fund_regular k x y u :
 6<=k -> firstPrice k x -> thirdLimit k x y -> u<thirdLength x ->
 (rowFund (d4K k 0 0 0) (thirdValue k 0) u <-> u<y).
Proof.
 intros K X Y U. pose proof (scan_iff_regular k x y u K X Y U) as H.
 rewrite (iter_regular k x u K X U) in H. exact H.
Qed.
End lin3e597_fund.

Module lin3e650_second.
Import lin3e38_lvl lin3e41_tow lin3e437_six lin3e550_first lin3e554_source lin3e555_age lin3e566_law lin3e570_row lin3e573_order lin3e596_link
 lin3e596_price lin3e664_prefix.
Local Open Scope nat_scope.
Local Opaque initialUpper.
Lemma second_input k :
 rowIn (secondD k) (initialUpper k)=ageBase k.
Proof. unfold rowIn,ageBase. rewrite scale3_here,offset3_here. reflexivity. Qed.

Lemma second_loss k x :
 let d:=secondD k in let r:=initialUpper k in
 6<=k -> firstPrice k x -> viable d r /\ (dM d<rowPrice d r x)%Z.
Proof.
 intros d r K X. destruct (first_band k ltac:(lia)) as [U V].
 split.
 - pose proof (proj1 (proj2 (second_before_root k x K X))) as B.
   pose proof (regular_paid3 k x 0 ltac:(lia) X ltac:(lia)) as F.
   split;[exact (proj1 (proj1 F))|]. split;[exact (regPL k 2 ltac:(lia))|].
   split;[unfold capital,d;rewrite scale3_here,offset3_here;exact V|exact U].
 - unfold rowPrice,d. rewrite scale3_here,offset3_here.
   apply Z.nle_gt. intro A.
   exact (Nat.lt_irrefl x (proj1 (X x) (proj1 (regular_prices k x (x/2) ltac:(lia)) A))).
Qed.
End lin3e650_second.

Module lin3e653_start.
(* Search only through the caller's deadline. For row two this is
   the successor of the last complete root call. *)
Import lin3e41_fin lin3e437_six lin3e550_first lin3e554_source lin3e565_tail lin3e566_law lin3e570_block lin3e596_link lin3e597_cut lin3e597_fund
 lin3e650_second lin3e653_find lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate finalCall limitAt firstPrice thirdLength.
Definition horizonX k :=
 limitAt (secondD k) (initialUpper k) (S (finalCall (rootDate k))).
Definition horizonY k :=
 limitAt (d4K k 0 0 0) (thirdValue k 0) (thirdLength (horizonX k)).

Lemma computed_second k : 6<=k -> firstPrice k (horizonX k).
Proof.
 intro K. destruct (first_price k K) as (x & X & _).
 pose proof (proj1 (final_bounds k x _ K X (root_date k ltac:(lia)))) as U.
 assert (E:horizonX k=x).
 { apply limit_eq. split;[lia|]. split;[right;exact (proj2 (second_loss k x K X))|].
   intros i I. exact (proj2 (price_bounds _ _ _ (regular_paid3 k x i ltac:(lia) X I))). }
 rewrite E. exact X.
Qed.

Lemma computed_third k : 6<=k -> thirdLimit k (horizonX k) (horizonY k).
Proof.
 intro K. pose proof (computed_second k K) as X.
 destruct (lin3e597_cut.regular_limit k _ K X) as (y & Y & _).
 pose proof (proj1 (proj2 Y)) as U.
 assert (E:horizonY k=y).
 { apply limit_eq. split;[exact U|]. split.
   - destruct (Nat.eq_dec y (thirdLength (horizonX k))) as [->|N];[left;reflexivity|].
     right. apply Z.nle_gt. intro A. apply (Nat.lt_irrefl y).
     apply (proj1 (proj2 (proj2 Y) y ltac:(lia))).
     apply (proj2 (priced_regular k _ y K X ltac:(lia))).
     rewrite <-(at_regular k _ y _ K X ltac:(lia)). exact A.
   - intros i I. exact (proj2 (price_bounds _ _ _
       (proj2 (fund_regular k _ y i K X Y ltac:(lia)) I))). }
 rewrite E. exact Y.
Qed.
End lin3e653_start.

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
Import Individual62 lin3e550_early lin3e566_law lin3e555_order lin3e641_seed lin3e641_rate lin3e549_gate lin3e597_cut lin3e565_tail lin3e565_seed
 lin3e550_first.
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

Module lin3e669_origin.
Import lin3e549_bounds lin3e570_row lin3e38_lvl lin3e573_order lin3e653_start lin3e664_prefix lin3e548_cut lin3e668_law lin3e323_land lin3e504_hist
 lin3e504_class lin3e504_band lin3e505_pay lin3e502_date lin3e641_early lin3e257_measured lin3e318_ratio lin3e318_three lin3e305_room lin3e530_ledger
 lin3e594_prefix lin3e504_update.
Local Open Scope nat_scope.
Local Opaque first_date.
Lemma bottom_cash k u :
 4<=k -> rowIn (lowD k 3) (lin3e504_hist.due k 0) u=lin3e504_hist.due k u.
Proof.
 intro K. induction u as [|u IH];[reflexivity|].
 rewrite due_step by exact K. rewrite <-IH. reflexivity.
Qed.
Lemma bottom_price k u j :
 4<=k -> valueAt (lowD k 3) (lin3e504_hist.due k 0) u j=mark k (S u) j.
Proof.
 intro K. rewrite mark_out by exact K. unfold lin3h15_e505_pay.exitPay. rewrite <-(bottom_cash k u K). reflexivity.
Qed.
Lemma bottom_writes k u m :
 4<=k -> 0<u -> saved (lowD k 3) (lin3e504_hist.due k 0) u m=writes k u m.
Proof.
 intros K U. unfold saved,ledger,lin3h15_e504_class.writes. apply map_ext. intro i.
 change (valueAt (lowD k 3) (lin3e504_hist.due k 0) (u-1) i=mark k u i).
 rewrite bottom_price by exact K. replace (S (u-1)) with u by lia. reflexivity.
Qed.
Lemma bottom_ready k :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 4<=k -> viable d r /\ rapid d.
Proof.
 intros d r K.
 destruct (due_band k 0 ltac:(lia) ltac:(lia)) as [Lo [_ B]].
 pose proof (regPL k 1 ltac:(lia)) as Reg.
 split.
 - exact (conj (proj1 (bottom_ledger k 3 ltac:(lia))) (conj Reg (conj B Lo))).
 - split;[change (16<=68317413376)%Z;lia|].
   exact (conj (kap_all k 0 ltac:(lia)) (toll_ratio _ Reg)).
Qed.
Lemma bottom_age k C :
 4<=k -> lin3e548_cut.firstOver k C -> 2*first_date k+2<=C.
Proof.
 intros K0 F. destruct (le_lt_dec 6 k) as [K|K].
 - destruct (final_bounds k _ C K (lin3e653_start.computed_second k K) F) as [J L].
   pose proof (early_limit6 k (k-6) _ ltac:(lia) (computed_second k K)).
   pose proof (lin3e641_seed.age_floor (S (S (k-6)))).
   pose proof (proj2 (correct_date k k) ltac:(lia)).
   unfold callDate in L. lia.
 - pose proof (proj2 (correct_date k 0) ltac:(lia)) as E.
   destruct (le_lt_dec 2 C) as [L|L];[lia|]. exfalso. exact (proj2 F (lin3e550_scale.safe_early k C K0 ltac:(lia))).
Qed.
End lin3e669_origin.

Module lin3e696_room.
Import Individual62 lin3e221_loop lin3e83_law lin3e35_kap lin3e224_margin lin3e221_next lin3e525_relay lin3e548_count lin3e548_cut lin3e547_unit
 lin3e547_bounds lin3e669_origin.
Local Open Scope nat_scope.
Local Opaque P0K.
Definition lastRoom k := (P0K k-(257+2*k))/36.
Lemma room_exact n Q :
 let k:=level n in 6<=k -> (roomAt n Q <-> Q<=lastRoom k).
Proof.
 intros k K. pose proof (stack_size n) as X. fold k in X.
 pose proof (psize k ltac:(lia)) as H.
 unfold roomAt,margin,smallIndex,lastRoom. fold k.
 pose proof (Nat.div_mod (P0K k-(257+2*k)) 36 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (P0K k-(257+2*k)) 36 ltac:(lia)).
 unfold pK in *. split;[intros [_ M];lia|intro B;split;lia].
Qed.
Theorem room_past k C :
 6<=k -> lin3e548_cut.firstOver k C -> C+2<=lastRoom k.
Proof.
 intros K F. pose proof (bottom_age k C (lin3r_rules.le_4_6 _ K) F) as B.
 pose proof (psize k ltac:(lia)) as H.
 assert (D:(slow (C-1)+2*Z.of_nat k+162<pK k)%Z).
 { apply Z.lt_nge. intro A. exact (late_date k (C-1) ltac:(lia) ltac:(lia) A (proj1 F (C-1) ltac:(lia))). }
 unfold slow,pK in *. unfold lastRoom.
 pose proof (Nat.div_mod (P0K k-(257+2*k)) 36 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (P0K k-(257+2*k)) 36 ltac:(lia)). lia.
Qed.
End lin3e696_room.

Module lin3e699_bound.
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e547_amount lin3e548_count lin3e653_find lin3e696_room lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque Yq pK P0K lastRoom lastTurn.
Lemma charge_band k q :
 2^(35*Z.of_nat (q+2))<=charge k q<=2^(36+(2*Z.of_nat k+98)+36*Z.of_nat (q+2)).
Proof.
 destruct (firstY k) as [A B].
 assert (U:1<=Yq k 20 5).
 { refine (Z.le_trans _ _ _ _ A). apply (Z.pow_le_mono_r 2 0);lia. }
 assert (L:2^35<=lam2<=2^36) by (unfold lam2;lia).
 unfold charge. rewrite (Z.pow_add_r 2 (36+_)),(Z.pow_add_r 2 36), (Z.pow_mul_r 2 35), (Z.pow_mul_r 2 36) by lia.
 split.
 - transitivity (lam2^Z.of_nat (q+2));[apply Z.pow_le_mono_l;lia|nia].
 - rewrite <- (Z.mul_assoc (2^36)). apply Z.mul_le_mono_nonneg;try lia.
   + apply Z.mul_le_mono_nonneg;try lia. apply Z.pow_le_mono_l;lia.
Qed.
Local Transparent pK lastRoom.
Lemma charge_early k q :
 (6<=k)%nat -> (q<=lastRoom k)%nat -> turnsOK k q=true.
Proof.
 intros K L. unfold turnsOK. apply Z.ltb_lt.
 refine (Z.le_lt_trans _ _ _ (proj2 (charge_band k q)) _).
 apply Z.pow_lt_mono_r;[lia|unfold pK;lia|].
 pose proof (psize k ltac:(lia)). unfold pK in *. unfold lastRoom in L.
 pose proof (Nat.Div0.mul_div_le (P0K k-(257+2*k)) 36). lia.
Qed.
Lemma charge_late k q :
 turnsOK k q=true -> (35*(q+2)<P0K k)%nat.
Proof.
 unfold turnsOK,pK. rewrite Z.ltb_lt. intro H.
 pose proof (Z.le_lt_trans _ _ _ (proj1 (charge_band k q)) H) as L.
 apply Z.pow_lt_mono_r_iff in L;lia.
Qed.
Local Transparent lastTurn.
Theorem turn_spec k :
 (6<=k)%nat ->
 (lastRoom k<lastTurn k)%nat /\ turnsOK k (lastTurn k)=false /\
 forall q,(q<lastTurn k)%nat -> turnsOK k q=true.
Proof.
 intro K. destruct (boundary_spec (turnsOK k) (P0K k)) as (L & E & B).
 fold (lastTurn k) in *.
 assert (H:turnsOK k (lastTurn k)=false).
 { destruct E as [E|E];[|exact E]. destruct (turnsOK k (lastTurn k)) eqn:A;[|reflexivity].
   pose proof (charge_late k _ A). lia. }
 split;[|exact (conj H B)].
 destruct (le_dec (lastTurn k) (lastRoom k)) as [T|T];[rewrite (charge_early _ _ K T) in H;discriminate|lia].
Qed.
End lin3e699_bound.

Module lin3e445_root.
Import lin3r_rules lin3e223_cycle lin3e221_loop lin3e36_resK lin3e368_origin lin3e374_dates lin3e137_cnt.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition root_budget n irr A Q :=
 let ka:=level n in
 2*pairsB irr A (Q+1)<=cntA (S n) irr /\
 fitsK ka (pairBase ka irr (pairsB irr A Q)+10) /\
 gates ka (indexB irr A (Q+2)) (waitB irr A (Q+2)).
End lin3e445_root.

Module lin3e699_space.
Import lin3e35_kap lin3e36_resK lin3e83_law lin3e221_loop lin3e259_block lin3e368_origin lin3e374_dates lin3e445_root lin3e502_date lin3e548_count
 lin3e696_room lin3e699_guard lin3e699_bound lin3e36_res.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque pK P0K lastRoom.
Lemma indices q :
 pairsB false 2 q=18+4*q /\ indexB false 2 q=20+8*q /\ waitB false 2 q=3+2*q.
Proof. unfold pairsB,indexB,waitB,indexAt,waitingAt,pairsAt,origin. lia. Qed.
Local Transparent pK lastRoom.
Theorem exact_budget n q :
 let k:=level n in 6<=k -> first_date k<=q ->
 (root_budget n false 2 q <-> turnsOK k q=true).
Proof.
 intros k K L. unfold root_budget. fold k.
 destruct (indices (q+2)) as (_ & E & H).
 rewrite E,H,gates_exact by lia.
 rewrite (proj1 (indices q)),(proj1 (indices (q+1))).
 split;[tauto|]. intro T. pose proof (charge_late k _ T) as B.
 pose proof (stack_size n) as C. fold k in C.
 pose proof (psize k ltac:(lia)) as D. unfold pK in *.
 unfold fitsK,PbK,pairBase,firstIndex,origin,i0K.
 pose proof (Nat.Div0.mul_div_le k 2). split;[lia|split;[split;lia|exact T]].
Qed.
Lemma mature_room k :
 6<=k -> first_date k<=lastRoom k.
Proof.
 intro K. rewrite correct_date.
 pose proof (psize k ltac:(lia)) as D. unfold pK in D.
 unfold lin3e696_room.lastRoom.
 pose proof (Nat.div_mod (P0K k-(257+2*k)) 36 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (P0K k-(257+2*k)) 36 ltac:(lia)). lia.
Qed.
End lin3e699_space.

Module lin3e699_pin.
Import lin3e27_geo lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e525_relay lin3e547_amount lin3e699_guard lin3e699_bound lin3e699_space
 lin3e308_factor lin3e134_tok lin3e221_full lin3e221_blocks lin3e92_inv.
Local Open Scope Z_scope.
Local Opaque Yq pK lastTurn.
Definition measured k q := Yq k 20 5*lam2^Z.of_nat (q+2).
Definition fourthBand k q :=
 let x:=1021*256*1021*measured k q in 5*x<2^pK k<=160*x.
Lemma charge_rise k i j :
 (i<j)%nat -> lam2*charge k i<=charge k j.
Proof.
 intro L. unfold charge.
 replace (lam2*(160*1021*256*1021*(Yq k 20 5*lam2^Z.of_nat (i+2)))) with
  (160*1021*256*1021*(Yq k 20 5*(lam2*lam2^Z.of_nat (i+2)))) by ring.
 apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_l.
 - refine (Z.le_trans _ _ _ _ (proj1 (firstY k))). apply Z.pow_nonneg;lia.
 - rewrite <-Z.pow_succ_r by lia. apply Z.pow_le_mono_r;[unfold lam2;lia|lia].
Qed.
Theorem fourth_date k q :
 (6<=k)%nat -> fourthBand k q -> lastTurn k=q.
Proof.
 intros K H. unfold fourthBand in H. cbv zeta in H.
 assert (F:charge k q=160*(1021*256*1021*measured k q)) by (unfold charge,measured;ring).
 destruct (turn_spec k K) as (_ & X & B). unfold turnsOK in X,B. apply Z.ltb_ge in X.
 destruct (Nat.lt_trichotomy (lastTurn k) q) as [D|[D|D]];[|exact D|].
 - pose proof (charge_rise k _ _ D). unfold lam2 in H0. lia.
 - specialize (B q D). apply Z.ltb_lt in B. lia.
Qed.
Definition fourthFailure k i t :=
 mergeOK k i t /\ mergeOK k (i+2) (S t) /\ enables k (i+4) (S t) /\
 enables k (i+6) (S (S t)) /\ ~mergeOK k (i+6) (S (S t)).
Theorem fourth_break k q :
 (6<=k)%nat -> fourthBand k q ->
 fourthFailure k (20+8*(q+2)) (3+2*(q+2)).
Proof.
 intros K H. pose proof (fourth_date k q K H) as E.
 pose proof (proj1 (turn_spec k K)). pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A) as V.
 destruct (four_amounts k i t ltac:(lia) A) as (B & C & D & _).
 assert (U:amount k i t=measured k q) by (apply meter_formula).
 pose proof (V (i+4)%nat (S t) ltac:(lia)) as F.
 pose proof (V (i+6)%nat (S (S t)) ltac:(lia)) as G.
 unfold fourthBand in H. cbv zeta in H. unfold fourthFailure.
 rewrite !merge_amount by (try lia;apply V;lia).
 unfold enables.
 rewrite (cross_Y k ltac:(lia) (i+4) (2+S t) ltac:(lia) (valOKh_exp k ltac:(lia) _ _ F)).
 rewrite (cross_Y k ltac:(lia) (i+6) (2+S (S t)) ltac:(lia) (valOKh_exp k ltac:(lia) _ _ G)).
 fold (amount k (i+4) (S t)) (amount k (i+6) (S (S t))).
 pose proof (valOKh_valOK k ltac:(lia) _ _ F). pose proof (valOKh_valOK k ltac:(lia) _ _ G).
 intuition lia.
Qed.
End lin3e699_pin.

Module lin3e700_space.
Import lin3e35_kap lin3e36_resK lin3e83_law lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e368_origin lin3e502_date lin3e548_count lin3e699_guard
 lin3e36_res lin3e699_bound lin3e699_space.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque cntA lastTurn.
Definition partialSpace n q :=
 let k:=level n in let h:=18+4*q in
 first_date k<=q /\ 2*fourMore h<=cntA (S n) false /\
 fitsK k (pairBase k false h+10).
Theorem room_to_cross n :
 let k:=level n in 6<=k -> partialSpace n (lastTurn k).
Proof.
 intros k K. destruct (turn_spec k K) as (H & _ & B).
 pose proof (charge_late k _ (B (lastTurn k-1) ltac:(lia))) as L.
 pose proof (stack_size n) as C. fold k in C.
 pose proof (psize k ltac:(lia)) as D. unfold pK in *.
 unfold partialSpace. fold k.
 pose proof (mature_room k K). split;[lia|].
 unfold fourMore,fitsK,PbK,pairBase,firstIndex,origin,i0K.
 pose proof (Nat.Div0.mul_div_le k 2). split;[lia|split;lia].
Qed.
End lin3e700_space.

Module lin3e703_open.
Import lin3e94_reg lin3e92_inv lin3e222_guard lin3e221_blocks lin3e221_full lin3e222_values lin3e222_pair lin3e223_cycle lin3e224_balance.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition baseGates ka i t :=
 mergeOK ka i t /\ mergeOK ka (i+2) (S t) /\ enables ka (i+4) (S t).
Definition carryGates ka i t :=
 baseGates ka i t /\ childOK ka (i+6) (S (S (2+t))) (produced ka i t).
Lemma ordinary_gates ka i t : 3<=ka -> gates ka i t -> carryGates ka i t.
Proof.
 intros K (A & B & C & D). exact (conj (conj A (conj B C)) (next_test _ _ _ K A B C D)).
Qed.
Local Open Scope Z_scope.
Lemma base_rem ka i t : (3<=ka)%nat -> baseGates ka i t ->
 let j:=(2+t)%nat in let x:=remT ka i j in
 remT ka (i+2) (S j)=fullR ka x /\ remT ka (i+4) (S j)=placeR ka x /\
 remT ka (i+6) (S (S j))=childR ka x.
Proof. intros K H. exact (three_direct ka i t K (merge_exp _ _ _ (proj1 H))). Qed.
Lemma base_child ka i t :
 (3<=ka)%nat -> baseGates ka i t ->
 let j:=(2+t)%nat in let x:=remT ka i j in let w:=produced ka i t in
 childPsi15 ka (i+6) (S (S j)) w=outputPsi ka x /\
 childMass3 ka (i+6) (S (S j)) w=outputMass ka x.
Proof. intros K (A & (T & _) & U). exact (normalized_at ka i t K (merge_exp _ _ _ A) (computed_gap _ _ _ K T U)). Qed.
End lin3e703_open.

Module lin3e703_balance.
Import lin3e92_inv lin3e9_unit lin3e38_l1c lin3e38_cyc lin3e222_child lin3e223_place lin3e223_token lin3e223_cycle lin3e224_balance lin3e224_rear
 lin3e703_open lin3e93_sweep lin3e222_pair.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma base_rear ka i t X : (3<=ka)%nat -> baseGates ka i t ->
 3*p4 (upperP ka)<=Z.of_N X ->
 let g:=cycleRear ka i t (lowerGap ka i t X) in
 Z.of_nat (afterChild ka g)=outputGap ka (remT ka i (2+t)) (Z.of_N X).
Proof. intros K (A & B & _) U. exact (merge_rear ka i t X K A B U). Qed.
Lemma base_data ka i t s m :
 (3<=ka)%nat -> carryGates ka i t -> carryData ka i t s m ->
 let x:=remT ka i (2+t) in let X:=Z.of_N (bigToken s m) in
 3*p4 (upperP ka)<=X /\ 15*(X-6)=outputPsi ka x+5*outputMass ka x /\
 15*Z.of_N (bOf (above ka) s)=outputPsi ka x-15*psiO0K ka+15*uEcQK ka.
Proof.
 intros K ((A & (T & _) & U) & O) C. exact (data_at ka i t s m K (merge_exp _ _ _ A) (computed_gap _ _ _ K T U) C (upper_from_bound _ _ _ _ _ _ K (proj1 (proj2 O)) C)).
Qed.
End lin3e703_balance.

Module lin3e704_size.
Import Individual62 lin3e20_zone lin3e223_place lin3e35_kap lin3e216_room lin3e37_lean lin3e0_fastphi lin3e93_sweep.
Local Open Scope nat_scope.
Lemma big_gap k X :
 (3*p4 (upperP k)<=Z.of_N X)%Z -> (L6K k<=X-2)%N.
Proof.
 intro H. rewrite LpF_eq.
 pose proof (lin3e17_law.LpN_Z (PK k)) as L.
 rewrite <-p4_eq in L.
 pose proof (compare_p4 (S (PK k)) (upperP k) ltac:(unfold upperP,Pnx;lia)).
 lia.
Qed.
End lin3e704_size.

Module lin3e705_gate.
Import lin3e368_origin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition tailBase k q := pairBase k false (18+4*q)+10.
Definition tailWait q := S (S (3+2*(q+2))).
Definition tailPairs q := 18+4*S q.
End lin3e705_gate.

Module lin3e710_exact.
Import lin3e221_loop lin3r_rules lin3e96_ind lin3e368_origin lin3e137_cnt lin3e92_inv lin3e224_balance lin3e108_l1s lin3e705_gate.
Local Open Scope nat_scope.
Definition tokenPrice k q :=
 let x:=remT k (20+8*S q+8) (2+S (S (3+2*S q))) in
 (outputPsi k x+5*outputMass k x)%Z.
Definition externalGap k q := Z.to_N (4+tokenPrice k q/15).
Definition readyWith n Fb q g R dst :=
 let k:=level n in
 TrL k (tailBase k q) (tailWait q) g [] R
 (restAt k false (cntA (S n) false) (tailPairs q) (Lres (S n) Fb)) dst.
End lin3e710_exact.

Module lin3e712_rest.
Import Individual62 lin3r_rules lin3e257_measured lin3e504_hist lin3e659_bound lin3e594_prefix.
Local Open Scope nat_scope.
Local Opaque wideMarker.
Definition previousGaps k q :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in passGaps d r (S q) (wideMarker d r q).
End lin3e712_rest.

Module lin3e714_digit.
Import lin3e27_geo lin3e38_k2 lin3e39_inst lin3e38_win.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma payment_digit k : (3<=k)%nat -> kap2K k mod 4=3.
Proof.
 intro K.
 pose proof (hres2_K k K) as E. pose proof (c2K_m4 k K) as C.
 apply Z.mod_divide in E;[|change (4^Z.of_nat (S (k+5))<>0);apply Z.pow_nonzero;lia].
 destruct E as [u U].
 change (kap2K k+(lam2-1)*c2K k=u*4^Z.of_nat (S (k+5))) in U.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in U by lia.
 replace (u*(4*4^Z.of_nat (k+5))) with (4*(u*4^Z.of_nat (k+5))) in U by ring.
 unfold lam2 in U. lia.
Qed.
End lin3e714_digit.

Module lin3e715_saved.
Import lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e223_place lin3e257_measured lin3e504_hist lin3e573_order
 lin3e669_origin lin3e9_unit lin3e659_bound lin3e665_align lin3e105_skel lin3e20_zone lin3e714_digit lin3e714_train lin3e664_prefix lin3e11_inv
 lin3e594_prefix lin3e530_ledger lin3e712_rest lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque valueAt wideMarker.
Definition taggedGap P g := ranged P g /\ rN g=3.
Lemma marker_digit k q j :
 4<=k -> j<q ->
 (valueAt (lowD k 3) (due k 0) q j mod 4=3)%Z.
Proof.
 intros K H. destruct q as [|q];[lia|].
 pose proof (payment_digit k ltac:(lia)) as B.
 rewrite aged_mark by (exact (proj1 (proj1 (bottom_ready k K)))||lia).
 change ((lam2*valueAt (lowD k 3) (due k 0) q j+kap2K k) mod 4=3)%Z.
 unfold lam2. lia.
Qed.
Lemma tagged_price P x :
 RegSz P -> P mod 4=0 -> (0<=x<=AP P)%Z -> (x mod 4=3)%Z ->
 taggedGap P (Z.to_N (KR P+4-3*x)).
Proof.
 intros R M X D. rewrite (AP_R _ R) in X. rewrite (KR_R _ R).
 pose proof (L_A _ R) as A. pose proof (lin3e38_sz.A_big _ R).
 split.
 - unfold ranged. rewrite p4_eq. lia.
 - apply Nat.mod_divide in M;[|lia]. destruct M as [w M]. apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4%Z. lia.
Qed.
Theorem saved_gaps k q :
 let d:=lowD k 3 in let r:=due k 0 in
 4<=k -> length (previousGaps k q)=wideMarker d r q /\
 Forall (taggedGap (upperP k)) (previousGaps k q).
Proof.
 intros d r K.
 destruct (usable d r q (proj1 (bottom_ready k K))) as (J & _ & H).
 unfold previousGaps,passGaps,gapsOf,saved,ledger,tagged. fold d r.
 replace (S q-1) with q by lia.
 split;[rewrite !length_map,length_seq;reflexivity|].
 rewrite !Forall_map. apply Forall_forall. intros i I. apply in_seq in I.
 assert (L:i<wideMarker d r q) by lia.
 pose proof (Nat.Div0.mul_div_le q 2).
 specialize (H i L).
 change (taggedGap (upperP k) (Z.to_N (KR (upperP k)+4-3*valueAt d r q i))).
 apply tagged_price.
 - exact (regPL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - change (lo2K k<=valueAt d r q i<=AP (upperP k))%Z in H. unfold lo2K in H. lia.
 - exact (marker_digit k q i K ltac:(lia)).
Qed.
End lin3e715_saved.

Module lin3e669_align.
Import lin3e41_tow lin3e664_prefix lin3e665_align lin3e548_cut lin3e323_land lin3e504_hist lin3e504_class lin3e257_measured lin3e259_index
 lin3e530_ledger lin3e594_prefix lin3e544_head lin3e669_origin lin3e664_solid lin3e653_find lin3e9_unit lin3e15_ucls lin3e573_order lin3e594_pass
 lin3e567_order.
Local Open Scope nat_scope.
Definition limitMarker d r u m :=
 boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) m.
Definition rootLen k Q :=
 limitMarker (lowD k 3) (lin3e504_hist.due k 0) Q (markerAt 2 Q).
Lemma bottom_land k C Q i :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 4<=k -> lin3e548_cut.firstOver k C -> C<=Q -> i<=markerAt 2 Q ->
 (dlo d<=valueAt d r Q i<=AP (dP d))%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r Q i)).
Proof.
 intros d r K F L J B.
 pose proof (bottom_age k C K F). pose proof (Nat.Div0.mul_div_le (Q+1) 2).
 unfold markerAt in J. destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Act & _).
 apply Act;[|exact B].
 unfold d,r. rewrite bottom_price by lia.
 exact (proj2 (lin3e504_class.marker_class k (S Q) i ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Theorem bottom_long k C u :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 4<=k -> lin3e548_cut.firstOver k C -> C<=u -> durable d r u.
Proof.
 intros d r K F U v i L J B.
 refine (bottom_land k C v i K F ltac:(lia) _ B).
 unfold markerAt. exact (Nat.le_trans _ _ _ J (Nat.Div0.div_le_mono u (v+1) 2 ltac:(lia))).
Qed.
Lemma floor_value d r C i :
 viable d r -> i<=C -> (dlo d<=valueAt d r C i)%Z.
Proof.
 intros (D & A & B & R) L.
 pose proof (mark_order d r 0 0 C i D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as V.
 unfold valueAt,passAt in V. rewrite marker_zero in V by exact (proj1 (proj2 D)).
 exact (Z.le_trans _ _ _ R V).
Qed.
Local Opaque lin3h15_e504_hist.due lowD.
Theorem first_prefix k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=rootLen k C in
 4<=k -> lin3e548_cut.firstOver k C ->
 h<=markerAt 2 C /\ markerAt 2 C<=C /\
 intact d r (S C) h /\ paidSteps d r C h.
Proof.
 intros d r h K F.
 destruct (boundary_spec (fun i=>(valueAt d r C i<=?AP (dP d))%Z) (markerAt 2 C)) as (J & _ & G).
 change (h<=markerAt 2 C) in J.
 assert (U:markerAt 2 C<=C).
 { unfold markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). lia. }
 split;[exact J|]. split;[exact U|].
 destruct (proj1 (bottom_ready k K)) as (D & A & B & R).
 fold d r in D,A,B,R.
 assert (Offer:forall i,i<h -> (dlo d<=valueAt d r C i<=AP (dP d))%Z).
 { intros i I. split;[|apply Z.leb_le,G,I].
   exact (floor_value d r C i (proj1 (bottom_ready k K)) ltac:(lia)). }
 split.
 - unfold intact,solid,saved,ledger,tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   exact (proj2 (proj2 (proj2 (proj2 (bottom_ledger k 3 ltac:(lia))))) _ (Offer i ltac:(lia))).
 - intros i I. split.
   + exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (Offer i I))).
   + exact (bottom_land k C C i K F (le_n _) ltac:(lia) (Offer i I)).
Qed.
End lin3e669_align.

Module lin3e717_cap.
Import lin3e27_geo lin3e41_tow lin3e257_measured lin3e504_hist lin3e573_order lin3e669_origin lin3e38_fin lin3e669_align lin3e555_order.
Local Open Scope Z_scope.
Local Opaque valueAt.
Lemma mark_across d r u j :
 LvD d -> (j<u)%nat ->
 valueAt d r u (S j)=4*valueAt d r u j-3*valueAt d r (u-1) j.
Proof.
 intros D J.
 assert (E:capital d (valueAt d r u (S j))=
   4*capital d (valueAt d r u j)-3*capital d (valueAt d r (u-1) j)).
 { rewrite !mass_mark by (exact D || lia). unfold gainAt,muL.
   replace (u-j)%nat with (S (u-S j)) by lia.
   replace (u-1-j)%nat with (u-S j)%nat by lia.
   rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia. ring. }
 pose proof (proj1 (proj2 D)) as L. unfold capital,vL in E.
 apply (Z.mul_reg_l _ _ (dlam d-1) ltac:(lia)). nia.
Qed.
Lemma floor_root k u j :
 (4<=k)%nat -> (j<=u)%nat -> 0<=valueAt (lowD k 3) (due k 0%nat) u j.
Proof.
 intros K J. pose proof (floor_value _ _ _ _ (proj1 (bottom_ready k K)) J) as H.
 change (lo2K k<=valueAt (lowD k 3) (due k 0%nat) u j) in H. unfold lo2K in H. lia.
Qed.
End lin3e717_cap.

Module lin3e717_digits.
Import lin3e9_inv lin3e20_zone lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_inst lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist
 lin3e548_count lin3e549_bounds lin3e573_order lin3e641_early lin3e641_seed lin3e653_start lin3e665_align lin3e668_law lin3e669_origin lin3e671_law.
Local Open Scope Z_scope.
Local Opaque rootDate valueAt kap2K.
Definition clearanceExp k := (8*k+64)%nat.
Lemma age_growth6 a : (128+8*a<=bound_age (S (S a)))%nat.
Proof.
 induction a as [|a IH];[cbn;lia|].
 change (128+8*S a<=4*bound_age (S (S a))+12)%nat. lia.
Qed.
Lemma room_digits k u j :
 (6<=k)%nat -> (rootDate k<=u)%nat -> (j<=(u+1)/2)%nat ->
 (j+clearanceExp k<=u /\ 2*clearanceExp k<=PbK k /\ clearanceExp k<=upperP k)%nat.
Proof.
 intros K A J.
 destruct (final_bounds k _ (rootDate k) K (lin3e653_start.computed_second k K) (root_date k (lin3r_rules.le_4_6 _ K))) as [X L].
 pose proof (early_limit6 k (k-6) _ ltac:(lia) (computed_second k K)).
 pose proof (age_growth6 (k-6)).
 pose proof (psize k ltac:(lia)).
 pose proof (Nat.Div0.mul_div_le (u+1) 2).
 unfold clearanceExp,callDate,upperP,Pnx,PbK,pK in *.
 unfold PK. lia.
Qed.
Lemma cash_digits k j a u :
 (4<=k)%nat -> (j+a<=u)%nat -> (2*a<=PbK k)%nat ->
 exists w,valueAt (lowD k 3) (due k 0%nat) u j-c2z k=w*4^Z.of_nat a.
Proof.
 intro K. revert u. induction a as [|a IH];intros u A B.
 - exists (valueAt (lowD k 3) (due k 0%nat) u j-c2z k). cbn [Z.of_nat]. ring.
 - destruct u as [|u];[lia|].
   destruct (IH u ltac:(lia) ltac:(lia)) as [w W].
   pose proof (hres2_J k a ltac:(lia) B) as E.
   apply Z.mod_divide in E;[|pose proof (mZ_pos a);lia].
   destruct E as [v V]. unfold mZ in V.
   rewrite aged_mark by (exact (proj1 (proj1 (bottom_ready k K)))||lia).
   change (exists t,lam2*valueAt (lowD k 3) (due k 0%nat) u j+kap2K k-c2z k=t*4^Z.of_nat (S a)).
   exists (17079353344*w+v).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in V |- * by lia.
   replace ((17079353344*w+v)*(4*4^Z.of_nat a)) with
     (68317413376*(w*4^Z.of_nat a)+v*(4*4^Z.of_nat a)) by ring.
   unfold lam2 in *. lia.
Qed.
Theorem root_digits k u j :
 (6<=k)%nat -> (rootDate k<=u)%nat -> (j<=(u+1)/2)%nat ->
 exists w,valueAt (lowD k 3) (due k 0%nat) u j-c2z k=w*4^Z.of_nat (clearanceExp k).
Proof.
 intros K U J. destruct (room_digits k u j K U J) as (A & B & _).
 exact (cash_digits _ _ _ _ (lin3r_rules.le_4_6 _ K) A B).
Qed.
End lin3e717_digits.

Module lin3e717_space.
Import lin3e20_zone lin3e35_hcr lin3e38_k2 lin3e111_marg lin3e123_tg lin3e223_place lin3e714_train lin3e717_digits.
Local Open Scope Z_scope.
Lemma cost_poly k y :
 (4<=k)%nat -> (y<=limit (upperP k))%nat ->
 BQ y<=2^75*(4^Z.of_nat k)^8.
Proof.
 intros K Y. pose proof (P_u k ltac:(lia)) as F.
 set (X:=4^Z.of_nat k) in *.
 assert (V:Z.of_nat (4*upperP k+16)+1<=256*X) by (unfold upperP,Pnx;lia).
 assert (M:Z.of_nat y+2<=(256*X)^2).
 { unfold limit in Y. rewrite Nat.pow_2_r in Y. apply Nat2Z.inj_le in Y.
   rewrite Nat2Z.inj_mul in Y. set (z:=Z.of_nat (4*upperP k+16)) in *.
   assert (H:1<=z) by (unfold z;lia).
   transitivity ((z+1)^2);[(clear - F H V X Y z;nia)|apply Z.pow_le_mono_l;(clear - H V X z;lia)]. }
 refine (Z.le_trans _ _ _ (BQ_poly y) _).
 transitivity (2048*((256*X)^2)^4).
 - apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia].
 - apply Z.eq_le_incl. ring.
Qed.
Definition correction k := -20-9*Z.of_nat (upperP k)-3*c2z k.
Lemma gap_scale k y :
 (4<=k)%nat -> (y<=limit (upperP k))%nat ->
 let M:=4^Z.of_nat (clearanceExp k) in
 0<correction k /\ correction k+256*BQ y<=M.
Proof.
 intros K Y M.
 pose proof (P_u k ltac:(lia)). pose proof (lK_Z k ltac:(clear - K;lia)).
 pose proof (cost_poly k y K Y).
 assert (D:M=2^128*(4^Z.of_nat k)^8).
 { unfold M,clearanceExp. rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
   rewrite (Z.mul_comm (Z.of_nat 8)),Z.pow_mul_r by lia. change (Z.of_nat 64) with 64. change (Z.of_nat 8) with 8. ring. }
 set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;(clear - K;lia)).
 unfold correction,c2z,upperP,Pnx. fold X. lia.
Qed.
End lin3e717_space.

Module lin3e717_gap.
Import lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e39_inst lin3e111_marg lin3e123_tg lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist
 lin3e573_order lin3e671_law lin3e714_train lin3e717_digits lin3b1_jump lin3e717_space.
Local Open Scope Z_scope.
Local Opaque rootDate valueAt.
Lemma gap_multiple k x :
 (4<=k)%nat -> (clearanceExp k<=upperP k)%nat ->
 (exists w,x-c2z k=w*4^Z.of_nat (clearanceExp k)) ->
 exists z,z<>0 /\ 3*(tollL (upperP k)-x)=z*4^Z.of_nat (clearanceExp k)+correction k.
Proof.
 intros K L [w W]. set (P:=upperP k) in *.
 destruct (pow4_div (clearanceExp k) P L) as [b B].
 pose proof (L_A P (regPL k 1 ltac:(lia))) as G.
 unfold tollL. rewrite (UK_R P (regPL k 1 ltac:(lia))).
 exists (32*b-3*w).
 assert (E:3*(8*Z.of_N (LpN P)-3*Z.of_nat P-4-x)=
   (32*b-3*w)*4^Z.of_nat (clearanceExp k)+correction k).
 { unfold correction. fold P. rewrite Z.mul_sub_distr_r,<-!Z.mul_assoc. lia. }
 split;[|exact E]. intro N. rewrite N,Z.mul_0_l in E. unfold correction in E. lia.
Qed.
Theorem root_clearance k u j y :
 let P:=upperP k in let x:=valueAt (lowD k 3) (due k 0%nat) u j in
 (6<=k)%nat -> (rootDate k<=u)%nat -> (j<=(u+1)/2)%nat -> (y<=limit P)%nat ->
 64*BQ y<=x-tollL P \/ 64*BQ y<=tollL P-x.
Proof.
 intros P x K U J Y.
 destruct (gap_multiple k x (lin3r_rules.le_4_6 _ K) (proj2 (proj2 (room_digits k u j K U J)))
    (root_digits k u j K U J)) as (z & N & E).
 destruct (gap_scale k y (lin3r_rules.le_4_6 _ K) Y) as [A B]. fold P in E. pose proof (BQ_ge y).
 set (M:=4^Z.of_nat (clearanceExp k)) in *.
 destruct (Z_lt_ge_dec z 0);[left|right].
 - pose proof (Z.mul_le_mono_nonneg_r z (-1) M ltac:(lia) ltac:(lia)). lia.
 - pose proof (Z.mul_le_mono_nonneg_r 1 z M ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3e717_gap.

Module lin3e717_paid.
Import lin3e20_zone lin3e38_lvl lin3e38_sz lin3e111_marg lin3e123_tg lin3e223_place lin3e227_upper lin3e105_skel lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Definition endBounds P y g :=
 BQ y<=Z.of_N g<=64*p4 P /\ rN g=3%nat.
Lemma toll_digit k : (4<=k)%nat -> tollL (upperP k) mod 4=0.
Proof.
 intro K. unfold tollL. rewrite (UK_R (upperP k) (regPL k 1 ltac:(lia))).
 unfold upperP,Pnx. lia.
Qed.
Lemma end_form P y g :
 BQ y<=g<=64*p4 P -> g mod 4=3 -> endBounds P y (Z.to_N g).
Proof.
 intros G D. pose proof (BQ_ge y). split;[lia|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4. lia.
Qed.
End lin3e717_paid.

Module lin3e697_power.
Import lin3e27_geo lin3e259_index lin3e547_product.
Local Open Scope Z_scope.
Definition paired := muL lam2*lam2.
Lemma paid_pair a :
 increase (2*a)=paired^Z.of_nat a /\
 increase (S (2*a))=paired^Z.of_nat a * muL lam2.
Proof.
 assert (J:markerAt 2 (2*a)=a).
 { unfold markerAt. pose proof (Nat.div_mod (2*a+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (2*a+1) 2 ltac:(lia)). lia. }
 assert (H:markerAt 2 (S (2*a))=S a).
 { unfold markerAt. pose proof (Nat.div_mod (S (2*a)+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S (2*a)+1) 2 ltac:(lia)). lia. }
 unfold increase,paired. rewrite J,H. cbv zeta.
 replace (2*a-a)%nat with a by lia. replace (S (2*a)-S a)%nat with a by lia.
 rewrite Z.pow_mul_l,Nat2Z.inj_succ,Z.pow_succ_r by lia. split;ring.
Qed.
End lin3e697_power.

Module lin3h68_root.
Import lin3e9_unit lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_k2 lin3e38_fin lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured
 lin3e259_index lin3e546_gate lin3e547_product lin3e547_unit lin3e547_bounds lin3e570_row lin3e573_order lin3e653_find lin3e671_law lin3e697_power
 lin3e697_mass lin3e92_crossz lin3h15_base lin3h15_e504_hist lin3h17_e546_gate lin3h17_limit.
Local Open Scope Z_scope.
Definition startMassL (b:Line) ka := vL lam2 (kap2K ka) (@lin3h15_e504_hist.due b ka 0%nat).
Definition limitL (b:Line) ka Q := @lin3h17_e546_gate.rootLimit b ka Q.
Definition firstOverL (b:Line) k C := (forall q, (q<C)%nat -> limitL b k q) /\ ~limitL b k C.
Definition rootDateL (b:Line) k :=
 boundary_at (fun u=>(increase u*startMassL b k<=?limitMass k)%Z) (S (P0K k)).
Definition rootFirstL (b:Line) k C :=
 let d:=lowD k 3 in let x:=rowPrice d (@lin3h15_e504_hist.due b k 0%nat) C in
 tollL (dP d)<=x \/ ((C mod 2=1)%nat /\ AP (dP d)<x).
Definition rootEmptyL (b:Line) k C :=
 (C mod 2=0)%nat /\ valueAt (lowD k 3) (@lin3h15_e504_hist.due b k 0%nat) C (markerAt 2 C)<=AP (upperP k).
Theorem full_limitL b ka Q :
 limitL b ka Q <-> increase Q*startMassL b ka<=limitMass ka.
Proof.
 unfold limitL,lin3h17_e546_gate.rootLimit,increase,startMassL,limitMass. cbv zeta.
 set (m:=markerAt 2 Q).
 assert (H:(m<=Q)%nat) by (unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 replace (lam2^Z.of_nat Q) with (lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)).
 2:{ rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 generalize (vL lam2 (kap2K ka) (M2K ka)). generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due b ka 0%nat)).
 intros t M.
 replace (muL lam2^Z.of_nat m*(lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)*t))
    with (lam2^Z.of_nat m*(muL lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)*t)) by ring.
 rewrite <-Z.mul_le_mono_pos_l by (apply Z.pow_pos_nonneg;unfold lam2;lia). reflexivity.
Qed.
Lemma start_regular ka : startMassL false ka=startMass ka.
Proof. unfold startMassL. symmetry. apply initial_eq. Qed.
Definition seedFactor (b:Line) : Z := if b then 16336 else 1.
Lemma mass_scale b ka : (4<=ka)%nat -> startMass ka=seedFactor b*startMassL b ka.
Proof.
 intro K. destruct b.
 - rewrite initial_eq. exact (seed_scale ka K).
 - unfold seedFactor. rewrite Z.mul_1_l. symmetry. exact (start_regular ka).
Qed.
Lemma factor_range b : 1<=seedFactor b<=16336.
Proof. destruct b;unfold seedFactor;lia. Qed.
Lemma start_positive b ka : (4<=ka)%nat -> 0<startMassL b ka.
Proof.
 intro K. pose proof (proj1 (proj2 (proj2 (initial_ratio ka K)))) as P.
 rewrite (mass_scale b ka K) in P. pose proof (factor_range b). nia.
Qed.
Lemma line_limit b ka Q : (4<=ka)%nat -> lin3e546_gate.rootLimit ka Q -> limitL b ka Q.
Proof.
 intros K H. apply full_limit in H. apply full_limitL. rewrite (mass_scale b ka K) in H.
 pose proof (factor_range b) as F. pose proof (start_positive b ka K) as SP.
 assert (A:0<=increase Q).
 { unfold increase. cbv zeta. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold muL,lam2;lia. }
 revert H. generalize (limitMass ka). generalize (increase Q) A. generalize (startMassL b ka) SP.
 generalize (seedFactor b) F. clear. intros f F s SP i A M H.
 replace (i*(f*s)) with (f*(i*s)) in H by ring. nia.
Qed.
Lemma increase_step Q : 0<=increase Q /\ lam2*increase Q<=increase (S Q).
Proof.
 assert (L:0<=lam2) by (unfold lam2;lia). assert (M:lam2<=muL lam2) by (unfold muL,lam2;lia).
 pose proof (Nat.div_mod Q 2 ltac:(lia)) as D. pose proof (Nat.mod_upper_bound Q 2 ltac:(lia)) as R.
 set (a:=(Q/2)%nat) in *.
 assert (P:0<=paired^Z.of_nat a) by (apply Z.pow_nonneg;unfold paired,muL,lam2;lia).
 destruct (Nat.eq_dec (Q mod 2) 0) as [E|E].
 - assert (X:Q=(2*a)%nat) by lia. rewrite X.
   destruct (paid_pair a) as [A B]. rewrite A,B. split;[exact P|]. nia.
 - assert (X:Q=S (2*a)) by lia. rewrite X.
   assert (Y:S (S (2*a))=(2*S a)%nat) by lia. rewrite Y.
   destruct (paid_pair a) as [_ B]. destruct (paid_pair (S a)) as [A _]. rewrite A,B.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   split;[apply Z.mul_nonneg_nonneg;[exact P|lia]|].
   replace (paired*paired^Z.of_nat a) with (lam2*(paired^Z.of_nat a*muL lam2)) by (unfold paired;ring). lia.
Qed.
Lemma regular_limit b ka Q : (4<=ka)%nat -> limitL b ka (S Q) -> lin3e546_gate.rootLimit ka Q.
Proof.
 intros K H. apply full_limitL in H. apply full_limit. rewrite (mass_scale b ka K).
 pose proof (factor_range b) as F. pose proof (start_positive b ka K) as SP.
 destruct (increase_step Q) as [A B].
 revert H. generalize (limitMass ka). revert B. generalize (increase (S Q)). revert A. generalize (increase Q).
 revert SP. generalize (startMassL b ka). revert F. generalize (seedFactor b). unfold lam2. clear.
 intros f F s SP i A j B M H.
 assert (T:0<=i*s) by (apply Z.mul_nonneg_nonneg;lia).
 replace (i*(f*s)) with (f*(i*s)) by ring. nia.
Qed.
Theorem root_dateL b k : (5<=k)%nat -> firstOverL b k (rootDateL b k).
Proof.
 intro K.
 destruct (boundary_spec (fun u=>(increase u*startMassL b k<=?limitMass k)%Z) (S (P0K k)))
   as (_ & J & H). fold (rootDateL b k) in J,H. split.
 - intros i I. exact (proj2 (full_limitL b k i) (proj1 (Z.leb_le _ _) (H i I))).
 - destruct J as [J|J].
   + rewrite J. intro L. apply regular_limit in L;[|lia]. revert L.
     pose proof (pK_big k ltac:(lia)) as G.
     apply late_date;[lia|unfold pK in G;lia|unfold slow;fold (pK k);lia].
   + apply Z.leb_gt in J. intro L. apply full_limitL in L. lia.
Qed.
Lemma root_uniqueL b k C D : (4<=k)%nat -> firstOverL b k C -> firstOverL b k D -> C=D.
Proof.
 intros K X Y. destruct (lt_eq_lt_dec C D) as [[L|E]|L];[|exact E|].
 - exact (False_rect _ (proj2 X (proj1 Y C L))).
 - exact (False_rect _ (proj2 Y (proj1 X D L))).
Qed.
Theorem date_window b k : (5<=k)%nat -> (rootDate k<=rootDateL b k<=S (rootDate k))%nat.
Proof.
 intro K. pose proof (root_date k ((ltac:(lia)))) as [A B]. pose proof (root_dateL b k K) as F. split.
 - apply Nat.nlt_ge. intro L.
   exact (proj2 F (line_limit b k _ ltac:(lia) (A _ L))).
 - apply Nat.nlt_ge. intro L.
   exact (B (regular_limit b k _ ltac:(lia) (proj1 F _ L))).
Qed.
End lin3h68_root.

Module lin3h68_price.
Import lin3e27_geo lin3e223_place lin3e302_pure lin3e547_product lin3e549_second lin3h15_base lin3h68_root.
Local Open Scope Z_scope.
Definition basePriceL (b:Line) ka := factor (upperP ka) lam2*(muL lam2*(lam2^2*startMassL b ka)).
Lemma base_scale b ka : (4<=ka)%nat -> basePrice ka=seedFactor b*basePriceL b ka.
Proof.
 intro K. unfold basePrice,basePriceL. generalize (mass_scale b ka K).
 generalize (startMass ka) (startMassL b ka). intros s t E. rewrite E. ring.
Qed.
End lin3h68_price.

Module lin3h36_four.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e41_tow lin3e39_inst lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3e41_fin lin3e252_range
 lin3e302_pure.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K lam3 lamT.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Definition W4 (ka:nat) (c0:Z) : Z := factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c0*seed ka)).
Definition e4 (ka w:nat) : ldat := d4K ka (ka+9) (S (ka+9)) w.
Lemma lam3_sixteen : 16<=lam3.
Proof. rewrite lin3e252_range.lam3_num. lia. Qed.
Lemma lam4_low : 4<=lamT 2.
Proof.
 rewrite lin3e252_range.lam4_eq. unfold lamNext,muL. pose proof lam3_sixteen as L.
 rewrite Z.pow_2_r. nia.
Qed.
Lemma alg4 (f1 f2 s c c0:Z) : c*(f1*(f2*(c0*s)))=f1*(f2*(c*c0*s)).
Proof. ring. Qed.
End lin3h36_four.

Module lin3e725_tag.
Import Arith List ZArith NArith Lia Individual62 ES_v3 lin3e9_unit lin3e9_inv lin3e20_zone lin3e41_tow lin3e223_place lin3e573_order lin3e659_bound
 lin3e664_prefix lin3e715_saved lin3e594_prefix lin3e39_inst lin3e669_align lin3e530_ledger lin3e11_inv lin3e437_six lin3e554_source lin3e650_second
 lin3e653_start lin3e40_w3 lin3e41_fin lin3e665_align ListNotations.
Local Open Scope nat_scope.
Local Opaque valueAt wideMarker initialUpper.
Definition plainRow d r :=
 viable d r /\ dP d mod 4=0 /\
 (forall x,(dlam d*x+dkap d) mod 4=3)%Z.
Lemma plain_digit d r u j : plainRow d r -> j<u ->
 (valueAt d r u j mod 4=3)%Z.
Proof.
 intros [[D _] [_ B]] H. destruct u as [|u];[lia|].
 rewrite aged_mark by (exact D||lia). apply B.
Qed.
Definition pricesFit d r u m :=
 length (passGaps d r u m)=m /\ Forall (taggedGap (dP d)) (passGaps d r u m).
Lemma tags_before d r u m :
 plainRow d r -> m<=u ->
 (forall j,j<m -> (valueAt d r u j<=AP (dP d))%Z) ->
 pricesFit d r (S u) m.
Proof.
 intros R M H. pose proof R as [V [D _]]. pose proof V as [A [L _]].
 unfold pricesFit,passGaps,gapsOf,saved,ledger,tagged. replace (S u-1) with u by lia.
 split;[rewrite !length_map,length_seq;reflexivity|].
 rewrite !Forall_map. apply Forall_forall. intros i I. apply in_seq in I.
 change (taggedGap (dP d) (Z.to_N (KR (dP d)+4-3*valueAt d r u i))).
 apply tagged_price;[exact L|exact D| |exact (plain_digit d r u i R ltac:(lia))].
 split;[|apply H;lia].
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 A)))) (floor_value d r u i V ltac:(lia))).
Qed.
Lemma emitted_tags d r u :
 plainRow d r -> pricesFit d r (S u) (wideMarker d r u).
Proof.
 intro P. destruct (usable _ _ u (proj1 P)) as [H [_ B]].
 apply tags_before;[exact P|pose proof (Nat.Div0.mul_div_le u 2);lia|].
 intros j J. exact (proj2 (B _ J)).
Qed.
Theorem plain_second k : 6<=k -> plainRow (secondD k) (initialUpper k).
Proof.
 intro K. pose proof (computed_second k K) as X.
 split;[exact (proj1 (second_loss k _ K X))|].
 split.
 - change (Pnx (upperP k) mod 4=0).
   apply Nat.mod_divide;[lia|]. exists (upperP k+2). unfold Pnx. lia.
 - intro x. pose proof (Hj9 k ltac:(lia)) as J.
   change ((lam3*x+kap3K k) mod 4=3)%Z.
   pose proof (c3K_m4 k ltac:(lia)) as E. unfold c3K in E. rewrite mod_mZ_4 in E.
   exact (eq_trans (class3_auto k 0 x ltac:(lia) ltac:(lia) ltac:(lia)) E).
Qed.
End lin3e725_tag.

Module lin3e735_plain.
Import Individual62 lin3e20_zone lin3e38_lvl lin3e725_tag lin3e41_fin lin3e653_start lin3e27_geo lin3e39_inst lin3e566_law lin3e597_order
 lin3e597_fund.
Local Open Scope nat_scope.
Local Opaque thirdValue.
Lemma tier_residue k i : 4<=k ->
 forall x,((lamT i*x+kapT k i) mod 4=3)%Z.
Proof.
 intros K x.
 assert (D:forall j,(4 | lamT j)%Z).
 { induction j as [|j [v V]].
   - exists 17079353344%Z. reflexivity.
   - change (4 | lamNext (lamT j))%Z. unfold lamNext. rewrite V.
     exists (4*(v*muL (v*4))^2)%Z. ring. }
 rewrite (res_auto 4 _ _ (cT k i) x ltac:(lia) (D i)).
 - exact (cT_mod4 k ltac:(lia) i).
 - apply (res_tower k 0 i ltac:(lia)). pose proof (Hj9 k ltac:(lia));lia.
Qed.
Theorem plain_third k : 6<=k -> plainRow (d4K k 0 0 0) (thirdValue k 0).
Proof.
 intro K. pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 destruct (band_regular k _ ltac:(lia) X) as [[Lo _] V].
 pose proof (proj2 (fund_regular k _ _ 0 ltac:(lia) X Y
    ltac:(pose proof (proj1 Y);pose proof (proj1 (proj2 Y));lia)) (proj1 Y)) as F.
 split.
 - exact (conj (proj1 (proj1 F)) (conj (regPL k 3 ltac:(lia)) (conj V Lo))).
 - split;[|exact (tier_residue k 2 (lin3r_rules.le_4_6 _ K))].
   change (Pnx (PL k 2) mod 4=0). apply Nat.mod_divide;[lia|].
   exists (PL k 2+2). unfold Pnx. lia.
Qed.
End lin3e735_plain.

Module lin3e717_lean.
Import lin3e9_unit lin3e38_sz lin3e227_upper lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma lean_cost P x z :
 RegSz P -> AP P<x<tollL P -> 0<=3*z<=x ->
 let D:=tollL P-x in let g:=KR P+4-3*z in
 0<=g /\ 0<=3*D+12<=64*p4 P /\ p4 P<=g-4*D-12<=64*p4 P.
Proof.
 intros A H V D g. unfold g,D,tollL in *. rewrite (AP_R _ A),(UK_R _ A) in H.
 rewrite (KR_R _ A),(UK_R _ A),p4_eq.
 pose proof (L_A _ A). pose proof (n_A _ A). pose proof (A_big _ A). lia.
Qed.
End lin3e717_lean.

Module lin3e726_digits.
Import lin3e9_inv lin3e41_tow lin3e573_order lin3e665_align.
Local Open Scope Z_scope.
Local Opaque valueAt.
Lemma clock_digits d r c cap j a u :
 LvD d -> (4|dlam d) ->
 (forall t,(2*S t<=cap)%nat -> (dkap d+(dlam d-1)*c) mod mZ t=0) ->
 (j+a<=u)%nat -> (2*a<=cap)%nat ->
 exists w,valueAt d r u j-c=w*4^Z.of_nat a.
Proof.
 intros L [b B] Res. revert u. induction a as [|a IH];intros u A T.
 - exists (valueAt d r u j-c). cbn [Z.of_nat]. ring.
 - destruct u as [|u];[lia|]. destruct (IH u ltac:(lia) ltac:(lia)) as [w W].
   pose proof (Res a T) as E.
   apply Z.mod_divide in E;[|pose proof (mZ_pos a);lia].
   destruct E as [v V]. unfold mZ in V.
   rewrite aged_mark by (exact L||lia).
   exists (b*w+v).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in V |- * by lia.
   rewrite Z.mul_add_distr_r.
   replace (b*w*(4*4^Z.of_nat a)) with (dlam d*(w*4^Z.of_nat a)) by (rewrite B;ring).
   rewrite <-W,<-V. ring.
Qed.
End lin3e726_digits.

Module lin3e716_fields.
Import Individual62 lin3e20_zone lin3e34_tr lin3e41_tow lin3e323_base lin3e594_prefix lin3e659_bound lin3e664_solid lin3e716_rear lin3e223_place
 lin3e257_measured lin3e259_index lin3e437_six lin3e504_hist lin3e505_clock lin3e554_source lin3e558_quiet lin3e668_law.
Local Open Scope nat_scope.
Local Opaque wideMarker.
Definition secondRear k C T :=
 let d:=secondD k in let r:=initialUpper k in let v:=finalCall C in
 intact d r (S v) (wideMarker d r v) /\
 exists B,T=trailRuns (passGaps d r (S v) (wideMarker d r v)) B.
Definition rootFields k C G a b T :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 let rs:=saved d r C m in
 ordinary C (length rs,G,a,b) /\
 stocked (dP d) (dM d) [lvOf (dP d) (rs,G,a,b)] /\ secondRear k C T.
Definition originalRear k G a b T :=
 let P:=upperP k in trailRuns [G] (runsA P a (runsB P b T)).
Lemma root_kept d r C m G a b T :
 intact d r C m ->
 kept d r C m T [lvOf (dP d) (saved d r C m,G,a,b)]
  (trailRuns [G] (runsA (dP d) a (runsB (dP d) b T))).
Proof. intro I. split;[exact I|]. cbn [lvOf runsZ]. rewrite split_trail. reflexivity. Qed.
End lin3e716_fields.

Module lin3e718_object.
Import Individual62 lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e111_item lin3e123_chk lin3e331_unit lin3e93_sweep.
Local Open Scope nat_scope.
Lemma view_unit gs p g R :
 1<=p -> den (trailRuns gs (runsA p (Some g) R)) 0inf =
 objsV [OA (gs++dtsN p) g] (den R 0inf).
Proof.
 intro H. rewrite trailRuns_den.
 pose proof (packed_unit gs p g R H) as E. unfold packA in E. cbn [toS itemsV] in E.
 rewrite combined,explicit_gaps,unit_expand in E by exact H. exact E.
Qed.
End lin3e718_object.

Module lin3e731_render.
Import Individual62 lin3e51_sweepv lin3e126_foldz lin3e131_foldw lin3e136_foldv.
Local Open Scope nat_scope.
Definition asItem o := VW (WO (ZO o)).
Definition Bword p g := asItem (OB (2*p+3) g).
End lin3e731_render.

Module lin3e679_cfz.
Import Individual62 lin3e316_wide lin3e38_win lin3e257_measured lin3e669_origin.
Local Open Scope nat_scope.
Theorem bottom_wide k :
 4<=k -> wide (lowD k 3).
Proof.
 intro K. split;[exact (proj1 (proj2 (proj1 (bottom_ready k K))))|].
 split.
 - reflexivity.
 - split;[change (0<=4<=1000)%Z;lia|]. exact (wok2_generic _ _ _ (wok2_K k ltac:(lia))).
Qed.
End lin3e679_cfz.

Module lin3e695_base.
Import Individual62 lin3b1_jump lin3e9_unit lin3e9_inv lin3e38_sz lin3e35_kap lin3e35_hcr lin3e269_low lin3e270_range lin3e695_drop lin3e257_measured
 lin3e679_early lin3e269_middle lin3e38_k2 lin3e38_lvl lin3e679_cfz.
Local Open Scope nat_scope.
Local Opaque LpN mZ PL AP.
Definition firstTarget k := (-3*Z.of_nat (PL k 1)-9-c2z k)%Z.
Lemma room_first k : 4<=k -> room (PL k 1) (k+5) (firstTarget k).
Proof.
 intro K. unfold room,firstTarget,c2z.
 pose proof (width_small k 0 K) as B. change (2*(k+9)<=PK k) in B.
 pose proof (P_u k ltac:(lia)) as A. pose proof (lK_Z k ltac:(lia)) as D.
 rewrite powZ_plus. change (powZ 4 5) with 1024%Z. unfold powZ.
 change (PL k 1) with (4*PK k+8). lia.
Qed.
Lemma root_lined k : 4<=k -> linedUp (lowD k 3).
Proof.
 intro K. split;[exact (bottom_wide k K)|]. split;[change (1<=k+5);lia|].
 destruct (width_div (k+5) (PL k 1) ltac:(pose proof (width_small k 1 K);lia)) as [a A].
 exists (firstTarget k),(2*a+c2z k/mZ (k+5))%Z. split;[exact (room_first k K)|].
 change (AP (PL k 1)-(c2z k mod mZ (k+5)-3)=firstTarget k+(2*a+c2z k/mZ (k+5))*mZ (k+5))%Z.
 rewrite (AP_R _ (regPL k 1 ltac:(lia))). unfold firstTarget.
 pose proof (pow4_L (PL k 1)) as G. change (mZ (PL k 1)=3*Z.of_N (LpN (PL k 1))+1)%Z in G.
 rewrite A in G. pose proof (Z.div_mod (c2z k) (mZ (k+5)) ltac:(pose proof (mZ_pos (k+5));lia)).
 rewrite Z.mul_add_distr_r,<-Z.mul_assoc,(Z.mul_comm (_ / _)). lia.
Qed.
End lin3e695_base.

Module lin3h70_root.
Import Individual62 lin3e573_order lin3e664_prefix lin3e663_drift lin3e257_measured lin3e259_index lin3e669_origin lin3e671_law lin3e675_zero
 lin3e695_base lin3e695_turn lin3e695_edge lin3e570_row lin3e323_land lin3e502_date lin3e38_lvl lin3e318_three lin3h68_root.
Local Open Scope nat_scope.
Local Opaque fitsRow forced.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
Local Opaque lin3h15_e504_hist.due.
Lemma bottom_cashL (b:lin3h15_base.Line) k u :
 5<=k -> rowIn (lowD k 3) (dueL b k 0) u=dueL b k u.
Proof.
 intro K. induction u as [|u IH];[reflexivity|].
 rewrite (@lin3h15_e504_hist.due_step b) by exact (PeanoNat.Nat.lt_le_incl 4 _ K). rewrite <-IH. reflexivity.
Qed.
Lemma bottom_priceL (b:lin3h15_base.Line) k u j :
 5<=k -> valueAt (lowD k 3) (dueL b k 0) u j= @lin3h15_e504_update.mark b k (S u) j.
Proof.
 intro K. rewrite (@lin3h15_e505_pay.mark_out b) by exact (PeanoNat.Nat.lt_le_incl 4 _ K). unfold lin3h15_e505_pay.exitPay.
 rewrite <-(bottom_cashL b k u K). reflexivity.
Qed.
Lemma bottom_readyL (b:lin3h15_base.Line) k :
 5<=k -> viable (lowD k 3) (dueL b k 0) /\ rapid (lowD k 3).
Proof.
 intro K. destruct (@lin3h15_e504_band.due_band b k 0 ltac:(lia) ltac:(lia)) as [Lo [_ B]].
 pose proof (regPL k 1 ltac:(lia)) as Reg.
 split;[exact (conj (proj1 (bottom_ledger k 3 ltac:(lia))) (conj Reg (conj B Lo)))|exact (proj2 (bottom_ready k (PeanoNat.Nat.lt_le_incl 4 _ K)))].
Qed.
Lemma first_dateL (b:lin3h15_base.Line) k : @lin3h15_base.first_date b k<=S (first_date k).
Proof.
 apply (@lin3h15_base.correct_date b). left.
 pose proof (proj1 (correct_date k (first_date k)) (le_n _)).
 pose proof (@lin3h15_base.origin_range b). lia.
Qed.
Lemma bottom_ageL (b:lin3h15_base.Line) k C :
 5<=k -> firstOverL b k C -> 2* @lin3h15_base.first_date b k<=C.
Proof.
 intros K F. pose proof (root_uniqueL b k _ _ ltac:(lia) F (root_dateL b k K)) as E.
 pose proof (proj1 (date_window b k K)) as W.
 pose proof (bottom_age k _ (PeanoNat.Nat.lt_le_incl _ _ K) (root_date k (PeanoNat.Nat.lt_le_incl _ _ K))). pose proof (first_dateL b k). lia.
Qed.
Lemma root_marksL (b:lin3h15_base.Line) k C :
 5<=k -> firstOverL b k C -> markedFrom (lowD k 3) (dueL b k 0) C.
Proof.
 intros K F Q j L J. pose proof (bottom_ageL b k C K F). pose proof (Nat.Div0.mul_div_le C 2).
 rewrite bottom_priceL by lia.
 exact (proj2 (@lin3h15_e504_class.marker_class b k (S Q) j ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Local Transparent fitsRow.
Theorem root_onceL (b:lin3h15_base.Line) k C q :
 let d:=lowD k 3 in let r:=dueL b k 0 in
 5<=k -> firstOverL b k C -> rootFirstL b k C ->
 fitsRow d r C (markerAt 2 C) /\ turnWindow d r 0 C (S (S C+q)).
Proof.
 intros d r K F T. destruct (bottom_readyL b k (ltac:(lia))) as [V A]. fold d in V,A. fold r in V.
 assert (B:fitsRow d r C (markerAt 2 C) /\ forced d r C).
 { pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
   pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)).
   destruct T as [T|[E T]].
   - pose proof (proj2 (first_iff d r C V A) T) as X. split;[|exact (forced_fit d r C A X)].
     unfold markerAt,fitsRow in *. destruct X as [X|[X P]];[left;lia|right;split;[lia|exact P]].
   - destruct (reached_bar d r C (C/2) (le_n _) T) as [P U].
     split;[left;unfold markerAt;lia|exact P]. }
 split;[exact (proj1 B)|]. intros v J _.
 exact (automatic_turns d r 0 C V eq_refl (root_lined k (PeanoNat.Nat.lt_le_incl _ _ K)) (root_marksL b k C K F)
    (proj2 B) v (proj1 J)).
Qed.
End lin3h70_root.

Module lin3h70_third.
Import lin3e27_geo lin3e39_inst lin3e302_pure lin3h15_base lin3h68_root lin3e514_deficit lin3e566_weight lin3e566_law lin3h68_price.
Local Open Scope Z_scope.
Definition thirdBaseL (b:Line) k := childWeight (upstairs k) lam3 (basePriceL b k).
Lemma third_scaleL b k : (4<=k)%nat -> thirdBase k=seedFactor b*thirdBaseL b k.
Proof.
 intro K. unfold thirdBase,thirdBaseL,childWeight. rewrite (base_scale b k K).
 generalize (factor (upstairs k) lam3) (muL lam3) (lam3^3) (seedFactor b) (basePriceL b k). intros. ring.
Qed.
End lin3h70_third.

Module lin3e695_low.
Import lin3e530_ledger List Arith Lia ZArith NArith Individual62 ES_v3 lin3e39_inst lin3e573_order lin3e9_inv lin3e40_w4 lin3e641_early lin3e641_seed
 lin3e650_second lin3e566_law lin3e596_marker lin3e597_fund lin3e597_permit lin3e597_order lin3e597_cut lin3e550_first lin3e554_source lin3e437_six
 lin3e41_fin lin3e257_measured lin3e669_origin lin3e504_hist lin3e504_class lin3e548_cut lin3e695_turn ListNotations.
Local Open Scope nat_scope.
Local Opaque lamT kapT mZ firstPrice thirdValue initialUpper.
Lemma root_marks k C :
 4<=k -> lin3e548_cut.firstOver k C ->
 markedFrom (lowD k 3) (lin3e504_hist.due k 0) C.
Proof.
 intros K F Q j L J.  pose proof (bottom_age k C K F). pose proof (Nat.Div0.mul_div_le C 2).
   rewrite bottom_price by lia.
   exact (proj2 (lin3e504_class.marker_class k (S Q) j ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Lemma second_marks k x :
 6<=k -> firstPrice k x -> markedFrom (secondD k) (initialUpper k) x.
Proof.
 intros K X.
 pose proof (proj1 (proj1 (second_loss k x K X))) as D.
 pose proof (early_limit6 k (k-6) x ltac:(lia) X) as A.
 pose proof (age_floor (S (S (k-6)))).
 apply (marked_later (secondD k) (initialUpper k) x D (hres3_T k ltac:(lia))). intros j J.
 unfold valueAt. rewrite scale3_here,offset3_here.
 exact (proj2 (lin3e596_marker.marker_class k x j ltac:(lia) ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))
   ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
Qed.
(* Even if the third row reaches its deadline, every digit in its
   first half already existed one visit earlier. Read it there and
   use the fixed residue of the affine update. *)
Lemma third_marks k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 lin3e41_tow.LvD (d4K k 0 0 0) /\ markedFrom (d4K k 0 0 0) (thirdValue k 0) y.
Proof.
 intros K X Y.
 pose proof (proj2 (third_room6 k (k-6) x y ltac:(lia) X Y)) as A.
 pose proof (age_floor (k-6)).
 pose proof (Nat.Div0.mul_div_le (y-9) 4). change (S (bound_age (k-6))<=(y-9)/4) in A.
 destruct y as [|t];[lia|]. pose proof (proj1 (proj2 Y)) as T.
 pose proof (proj2 (fund_regular k x (S t) t K X Y T) (Nat.lt_succ_diag_r t)) as F.
 pose proof (proj1 (proj1 F)) as D.
 split;[exact D|].
 apply (marked_later (d4K k 0 0 0) (thirdValue k 0) (S t) D (hres4_T k ltac:(lia))).
 intros j J. pose proof (Nat.Div0.mul_div_le (S t) 2).
 rewrite lin3e665_align.aged_mark by (exact D || lia).
 refine (lin3e665_align.next_digit _ _ _ _ _ (mZ_pos _) (hres4_T k ltac:(lia)) _).
 change ((passAt (lamT 2) (kapT k 2) (thirdValue k 0) t j mod mZ (k+9)=c4h k)%Z).
 rewrite (at_regular k x t j K X T),(age_regular k x t j K X T ltac:(lia)).
 apply fourth_regular;lia.
Qed.
End lin3e695_low.

Module lin3e670_full.
Import lin3e41_tow lin3e664_prefix lin3e530_ledger lin3e594_prefix lin3e544_head lin3e664_solid lin3e9_unit lin3e15_ucls lin3e573_order lin3e594_pass
 lin3e669_align lin3e316_wide.
Local Open Scope nat_scope.
Lemma full_price d r u m :
 viable d r -> m<=u ->
 (valueAt d r u m<=AP (dP d))%Z ->
 (forall i,i<=m -> (dlo d<=valueAt d r u i<=AP (dP d))%Z ->
    LandG (dcl d) (dP d) (Z.to_N (valueAt d r u i))) ->
 paidSteps d r u (S m) /\ intact d r (S u) (S m).
Proof.
 intros V H X Land. pose proof V as (D & A & B & R).
 assert (L:forall i,i<=m -> (dlo d<=valueAt d r u i<=AP (dP d))%Z).
 { intros i I. split;[exact (floor_value d r u i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r u i u m D B ltac:(lia) H (le_n _) I) X). }
 split.
 - intros i I. split;[|exact (Land i ltac:(lia) (L i ltac:(lia)))].
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (L i ltac:(lia)))).
 - unfold intact,solid,saved,ledger,tagged. replace (S u-1) with u by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   pose proof (proj2 (proj2 (wide_bounds _ A))).
   pose proof (L i ltac:(lia)). unfold valueAt in *. lia.
Qed.
End lin3e670_full.

Module lin3f61_toll.
Import lin3e27_geo lin3e39_inst lin3e550_first lin3e566_law lin3e653_start lin3e597_mass lin3e565_tail lin3e565_seed.
Local Open Scope Z_scope.
Local Opaque lamT kapT thirdBase horizonX.
Lemma third_start k : (6<=k)%nat ->
 vL (lamT 2) (kapT k 2) (thirdValue k 0)=thirdBase k.
Proof.
 intro K. pose proof (computed_second k K) as X.
 pose proof (proj1 (proj2 (second_before_root k _ ltac:(lia) X))) as B.
 pose proof (third_tail (horizonX k) ltac:(lia)) as T. unfold thirdDate in T.
 assert (J:(0<thirdLength (horizonX k))%nat) by lia.
 rewrite <-(formula_regular k _ 0 ltac:(lia) X J),(mass_regular k _ 0 ltac:(lia) X J).
 unfold thirdPrice. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
End lin3f61_toll.

Module lin3ex5_tie.
Import Znumtheory.
Local Open Scope Z_scope.
Lemma pow2_div a b : 0<=b<=a -> (2^b | 2^a).
Proof. intro H. exists (2^(a-b)). rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma small_multiple v e : 0<=v -> (2^v | e) -> Z.abs e<2^v -> e=0.
Proof.
 intros V [c ->] H. rewrite Z.abs_mul,(Z.abs_eq (2^v)) in H by lia.
 destruct (Z.eq_dec c 0) as [->|N];[ring|]. nia.
Qed.
Lemma rel1021 : rel_prime 1021 2.
Proof. apply Zgcd_1_rel_prime. reflexivity. Qed.
End lin3ex5_tie.

Module lin3i49_final.
Import lin3e437_six lin3e554_source lin3e572_real lin3e597_fund lin3e653_start lin3e566_law.
Local Open Scope nat_scope.
Local Opaque initialUpper horizonX.
Lemma third_base k : 6<=k -> lin3e572_depth.base (lin3e572_real.thirdData k 0)=thirdValue k 0.
Proof.
 intro K. change (lin3e572_step.nextBase (secondD k) (initialUpper k)=thirdValue k 0).
 exact (lin3e597_fund.start_regular k (horizonX k) ltac:(lia) (lin3e653_start.computed_second k K)).
Qed.
End lin3i49_final.
