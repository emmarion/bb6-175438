(* 8 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require Import e17_to_f74_low e184_to_e227_upper e229_to_e302_slope e229_to_e549_four e252_to_e391_range e290_to_e549_weight
 e305_to_e311_small e305_to_e568_ratio e30_to_e40_chk e38_to_e579_speed e39_to_e365_tight e39_to_w08_pow e491_to_e706_join e516_to_e715_compare
 e522_to_e566_weight e547_to_h17_limit e565_to_exv_law e585_to_e684_depth e83_to_e89_tokj e92_to_e509_factor.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e598_floor.
Import lin3e27_geo lin3e302_slope lin3e39_inst lin3e39_sz lin3e40_w4 lin3e41_fin lin3e38_lvl lin3e42_fast lin3e20_zone lin3e305_poly lin3e305_room
 lin3e311_factor lin3e566_weight.
Local Opaque lin3e302_pure.factor lamNext lamT kapT row_scale.
Lemma charge_bound l x p k :
 2<=l -> 0<=p -> 24*p+32<=x -> k<=l*x ->
 spread l*((l-1)*(18*p+166+64*x)+10*k) <= 2^20*x^3*l^3*lamNext l^2*l^3.
Proof.
 intros L P X K. pose proof (spread_size l L) as [U V].
 assert (D:(l-1)*(18*p+166+64*x)+10*k<=90*l*x) by nia.
 eapply Z.le_trans with (32*l^3*(90*l*x)).
 - eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[exact U|exact D]|].
   apply Z.mul_le_mono_nonneg_r;[nia|exact V].
 - replace (32*l^3*(90*l*x)) with (2880*x*l^3*1*l) by ring.
   pose proof (lamNext_ge l L).
   assert (T:x<=x^3) by (replace x with (x^1) at 1 by ring;apply Z.pow_le_mono_r;lia).
   assert (G:l<=l^3) by (replace l with (l^1) at 1 by ring;apply Z.pow_le_mono_r;lia).
   apply Z.mul_le_mono_nonneg;[nia| |lia|exact G].
   apply Z.mul_le_mono_nonneg;[nia| |lia|nia].
   apply Z.mul_le_mono_nonneg;(clear - L P T X;lia).
Qed.
Local Transparent row_scale.
Lemma child_floor k i V :
 (3<=k)%nat -> kapT k i<=row_scale k i -> 0<V ->
 let P:=PL k (S i) in
 vL (lamT (S i)) (kapT k (S i)) (9*Z.of_nat (Pnx P)+111)<=childWeight P (lamT i) V.
Proof.
 intros K A B P. pose proof (lamT_ge i) as L.
 pose proof (regA_PL k (S i) K) as R. fold P in R.
 pose proof (wide_size P (proj1 R)) as H.
 pose proof (cost_all P R) as C.
 unfold row_scale in A. fold P in A.
 unfold childWeight,vL. rewrite Z.add_comm,kapT_S,lamT_S,kapLv_form. fold P.
 fold (spread (lamT i)).
 replace (9*Z.of_nat (Pnx P)+111-4-CONL P) with
    (18*Z.of_nat P+166+64*4^Z.of_nat P) by (unfold Pnx;lia).
 eapply Z.le_trans;[exact (charge_bound (lamT i) (4^Z.of_nat P) (Z.of_nat P) (kapT k i) L ltac:(lia) ltac:(lia) A)|].
 apply Z.mul_le_mono_nonneg.
 - pose proof (lamNext_ge _ L). repeat apply Z.mul_nonneg_nonneg;try (apply Z.pow_nonneg);(clear - H0 L;lia).
 - exact (factor_floor P _ L).
 - apply Z.pow_nonneg;lia.
 - assert (U:1<=muL (lamT i)) by (unfold muL;lia).
   rewrite (Z.mul_comm (muL _) _),<-Z.mul_assoc.
   apply (Z.le_trans _ (lamT i^3*1));[lia|].
   apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|nia].
Qed.
End lin3e598_floor.

Module lin3e598_scale.
Import lin3e27_geo lin3e302_rise lin3e257_exit lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e305_room lin3e305_transfer lin3e305_rate lin3e566_weight.
Local Opaque lin3e302_pure.factor lamNext lamT kapT row_scale.
Lemma child_upward P l V : 2<=l ->
 upward P l 2 (lamNext l*l^5*V)=childWeight P l V.
Proof.
 intro L. unfold upward,childWeight.
 change (Z.of_nat (2-1)) with 1. change (Z.of_nat 2) with 2.
 apply exact_quotient.
 - pose proof (lamNext_ge l L). nia.
 - ring.
Qed.
Lemma tower_coefficient i :
 lamNext (lamT i)*lamT i^5<=2^(342*depth_unit i).
Proof.
 pose proof (multiplier_size i) as A. pose proof (multiplier_size (S i)) as B.
 rewrite depth_step in B. change (4*lamNext (lamT i)<=2^(38*(4*depth_unit i))) in B.
 pose proof (lamT_ge i) as C. pose proof (lamNext_ge _ C).
 replace (342*depth_unit i) with (38*(4*depth_unit i)+38*depth_unit i*5) by ring.
 pose proof (depth_pos i).
 rewrite Z.pow_add_r,(Z.pow_mul_r 2 (38*depth_unit i) 5) by lia.
 apply Z.mul_le_mono_nonneg;try lia;try (apply Z.pow_nonneg;lia);apply Z.pow_le_mono_l;lia.
Qed.
Lemma child_scale k i E V :
 0<=V -> 0<=E ->
 2^(E+471*depth_unit i+4)*V<=row_scale k i ->
 2^E*childWeight (PL k (S i)) (lamT i) V<=row_scale k (S i).
Proof.
 intros B F D. pose proof (lamT_ge i) as L. pose proof (lamNext_ge _ L).
 rewrite <-child_upward by exact L. pose proof (depth_pos i).
 refine (transfer_step k i 2 _ (E+129*depth_unit i+4) E ltac:(lia) _ F ltac:(lia) _).
 - apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact B].
 - rewrite Z.mul_assoc. eapply Z.le_trans;[|exact D].
   apply Z.mul_le_mono_nonneg_r;[exact B|].
   replace (E+471*depth_unit i+4) with ((E+129*depth_unit i+4)+342*depth_unit i) by ring.
   rewrite (Z.pow_add_r 2 (E+129*depth_unit i+4) (342*depth_unit i)) by lia. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact (tower_coefficient i)].
Qed.
End lin3e598_scale.

Module lin3e598_upper.
Import lin3e27_geo lin3e302_positive lin3e302_rise lin3e40_w4 lin3e305_room lin3e305_transfer lin3e305_rate lin3e566_weight lin3e223_place
 lin3e547_product lin3e547_unit lin3e549_second lin3e549_curve lin3e549_normal lin3e550_early lin3e83_law lin3e92_crossz lin3e566_law lin3e586_orbit
 lin3e598_scale.
Local Opaque lin3e302_pure.factor lamNext lin3e39_inst.lamT lin3e39_inst.kapT row_scale basePrice startMass lin3e39_inst.lam3 thirdBase.
Lemma child_positive P l V : 2<=l -> 0<V -> 0<childWeight P l V.
Proof.
 intros L B. unfold childWeight. apply Z.mul_pos_pos;[apply factor_pos;lia|].
 apply Z.mul_pos_pos;[unfold muL;lia|]. apply Z.mul_pos_pos;[apply Z.pow_pos_nonneg;lia|exact B].
Qed.
Lemma start_budget k : (6<=k)%nat -> 30060+2*Z.of_nat k<=pK k.
Proof.
 intro K. rewrite pK_l. pose proof (uK_l k ltac:(lia)) as Y. unfold uK in Y.
 assert (A:90200+6*Z.of_nat k<=23*4^Z.of_nat k).
 { clear Y. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
 lia.
Qed.
Lemma base_budget k : (6<=k)%nat -> 2^29428*basePrice k<=row_scale k 1.
Proof.
 intro K. pose proof (start_budget k K).
 pose proof (proj1 (proj2 (proj2 (initial_ratio k ltac:(lia))))) as B.
 pose proof (transfer_step k 0 4 (lam2^8*startMass k) 29565 29428
   ltac:(lia) ltac:(unfold lam2;lia) ltac:(lia) ltac:(change (depth_unit 0) with 1;lia)
   (seed_scale k 29565 ltac:(lia) ltac:(lia) ltac:(lia))) as A.
 pose proof (regular_transfer k 0) as D.
 change (upward (upperP k) lam2 4 (lam2^8*startMass k)=1*basePrice k) in D.
 rewrite Z.mul_1_l in D. rewrite <-D. exact A.
Qed.
Local Transparent thirdBase.
Lemma third_positive k : (6<=k)%nat -> 0<thirdBase k.
Proof. intro K. unfold thirdBase. exact (child_positive _ _ _ (lamT_ge 1) (base_positive k ltac:(lia))). Qed.
Theorem account_budget k : (6<=k)%nat ->
 2^20000*totalR (firstAccount k)<=row_scale k 3.
Proof.
 intro K. pose proof (third_positive k K) as B.
 refine (child_scale k 2 20000 (thirdBase k) (Z.lt_le_incl _ _ B) ltac:(lia) _).
 pose proof (base_positive k ltac:(lia)) as V.
 exact (child_scale k 1 27540 (basePrice k) (Z.lt_le_incl _ _ V) ltac:(lia) (base_budget k K)).
Qed.
End lin3e598_upper.

Module lin3e598_band.
Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e305_rate lin3e311_small lin3e311_kappa lin3e550_scale lin3e566_law lin3e586_orbit
 lin3e302_test lin3e555_order lin3e586_gain lin3e588_cost lin3e598_floor lin3e598_upper.
Local Opaque lin3e302_pure.factor lamNext lamT kapT lin3e305_room.row_scale lin3e549_second.basePrice lin3e547_product.startMass lam3
 lin3e566_weight.childWeight thirdBase.
Lemma fit_initial l T V :
 2<=l -> fits_weight l T V 4 8 -> gainAt l 8 4*V<T.
Proof.
 intros L H. unfold fits_weight in H. unfold gainAt.
 change (muL l^4*l^4*V<T).
 assert (Q:0<l^4) by (apply Z.pow_pos_nonneg;lia).
 apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ Q)).
 replace (l^4*(muL l^4*l^4*V)) with (muL l^4*(l^8*V)) by ring. exact H.
Qed.
Theorem nine_prices k :
 (6<=k)%nat -> sectionCost (firstAccount k) 9.
Proof.
 intro K. split.
 - exact (child_floor k 2 (thirdBase k) ltac:(lia)
     (next_constant k 1 ltac:(lia) (next_constant k 0 ltac:(lia) (root_constant k ltac:(lia))))
     (third_positive k K)).
 - pose proof (child_positive (PL k 3) (lamT 2) (thirdBase k) (lamT_ge 2) (third_positive k K)) as B.
   pose proof (multiplier_size 3) as W. change (4*lamT 3<=2^2432) in W.
   pose proof (lamT_ge 3) as G.
   exact (fit_initial _ _ _ G (price_small k 3 4 8 (totalR (firstAccount k)) 20000 2432
      ltac:(lia) (Z.lt_le_incl _ _ B) ltac:(lia) ltac:(lia) ltac:(lia) (account_budget k K))).
Qed.
Theorem nine_block k : (6<=k)%nat -> fitsAccount (firstAccount k) 0.
Proof.
 intro K. pose proof (nine_prices k K) as [L U]. split;[exact L|].
 rewrite <-(gain_terminal _ 0). exact U.
Qed.
End lin3e598_band.

Module lin3e616_budget.
Import lin3e27_geo lin3e302_rise lin3e305_room lin3e305_transfer lin3e305_rate lin3e223_place lin3e547_product lin3e547_unit lin3e549_second
 lin3e549_curve lin3e549_normal lin3e550_early lin3e83_law lin3e92_crossz lin3e566_law lin3e586_orbit lin3e598_scale lin3e598_upper.
Local Opaque lin3e302_pure.factor lamNext lin3e39_inst.lamT lin3e39_inst.kapT row_scale basePrice startMass lin3e39_inst.lam3 thirdBase.
Lemma first_space k : (7<=k)%nat -> 70060+2*Z.of_nat k<=pK k.
Proof.
 intro K. rewrite pK_l. pose proof (uK_l k ltac:(lia)) as Y. unfold uK in Y.
 assert (A:210200+6*Z.of_nat k<=23*4^Z.of_nat k).
 { clear Y. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
 lia.
Qed.
Lemma base_space k : (7<=k)%nat -> 2^69428*basePrice k<=row_scale k 1.
Proof.
 intro K. pose proof (first_space k K).
 pose proof (proj1 (proj2 (proj2 (initial_ratio k ltac:(lia))))) as B.
 pose proof (transfer_step k 0 4 (lam2^8*startMass k) 69565 69428
   ltac:(lia) ltac:(unfold lam2;lia) ltac:(lia) ltac:(change (depth_unit 0) with 1;lia)
   (seed_scale k 69565 ltac:(lia) ltac:(lia) ltac:(lia))) as A.
 pose proof (regular_transfer k 0) as D.
 change (upward (upperP k) lam2 4 (lam2^8*startMass k)=1*basePrice k) in D.
 rewrite Z.mul_1_l in D. rewrite <-D. exact A.
Qed.
Theorem more_budget k : (7<=k)%nat ->
 2^60000*totalR (firstAccount k)<=row_scale k 3.
Proof.
 intro K. pose proof (third_positive k (PeanoNat.Nat.lt_le_incl _ _ K)) as B.
 refine (child_scale k 2 60000 (thirdBase k) (Z.lt_le_incl _ _ B) ltac:(lia) _).
 pose proof (base_positive k ltac:(lia)) as V.
 exact (child_scale k 1 67540 (basePrice k) (Z.lt_le_incl _ _ V) ltac:(lia) (base_space k K)).
Qed.
End lin3e616_budget.

Module lin3e616_price.
Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e305_rate lin3e311_small lin3e311_kappa lin3e550_scale lin3e566_law lin3e586_orbit
 lin3e302_test lin3e555_order lin3e588_cost lin3e598_floor lin3e598_upper lin3e616_budget.
Local Opaque lin3e302_pure.factor lamNext lamT kapT lin3e305_room.row_scale lin3e549_second.basePrice lin3e547_product.startMass lam3
 lin3e566_weight.childWeight thirdBase.
Lemma fit_more l T V :
 2<=l -> fits_weight l T V 6 12 -> gainAt l 12 6*V<T.
Proof.
 intros L H. unfold fits_weight in H. unfold gainAt.
 change (muL l^6*l^6*V<T).
 assert (Q:0<l^6) by (apply Z.pow_pos_nonneg;lia).
 apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ Q)).
 replace (l^6*(muL l^6*l^6*V)) with (muL l^6*(l^12*V)) by ring. exact H.
Qed.
Theorem parent_prices k :
 (7<=k)%nat -> sectionCost (firstAccount k) 13.
Proof.
 intro K. split.
 - exact (child_floor k 2 (thirdBase k) ltac:(lia)
     (next_constant k 1 ltac:(lia) (next_constant k 0 ltac:(lia) (root_constant k ltac:(lia))))
     (third_positive k (PeanoNat.Nat.lt_le_incl _ _ K))).
 - pose proof (child_positive (PL k 3) (lamT 2) (thirdBase k) (lamT_ge 2) (third_positive k (PeanoNat.Nat.lt_le_incl _ _ K))) as B.
   pose proof (multiplier_size 3) as W. change (4*lamT 3<=2^2432) in W.
   pose proof (lamT_ge 3) as G.
   exact (fit_more _ _ _ G (price_small k 3 6 12 (totalR (firstAccount k)) 60000 2432
      ltac:(lia) (Z.lt_le_incl _ _ B) ltac:(lia) ltac:(lia) ltac:(lia) (more_budget k K))).
Qed.
End lin3e616_price.

Module lin3e616_child.
Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e41_fin lin3e38_lvl lin3e304_many lin3e305_room lin3e305_rate lin3e311_small lin3e311_kappa
 lin3e550_scale lin3e586_orbit lin3e598_scale lin3e302_test lin3e555_order lin3e588_cost lin3e598_floor lin3e598_upper lin3e616_budget.
Local Opaque lin3e302_pure.factor lamNext lamT kapT row_scale lin3e549_second.basePrice lin3e547_product.startMass lam3 lin3e566_weight.childWeight
 lin3e566_law.thirdBase.
Lemma account_positive k : (6<=k)%nat -> 0<totalR (firstAccount k).
Proof.
 intro K. exact (child_positive (PL k 3) (lamT 2) _ (lamT_ge 2) (third_positive k K)).
Qed.
Lemma child_budget k : (7<=k)%nat ->
 2^29852*totalR (accountAt k 1)<=row_scale k 4.
Proof.
 intro K. exact (child_scale k 3 29852 (totalR (firstAccount k))
    (Z.lt_le_incl _ _ (account_positive k (PeanoNat.Nat.lt_le_incl _ _ K))) ltac:(lia) (more_budget k K)).
Qed.
Lemma zero_gain l T V : fits_weight l T V 0 0 -> gainAt l 0 0*V<T.
Proof.
 unfold fits_weight,gainAt. change (1*(1*V)<1*T -> 1*1*V<T). lia.
Qed.
Lemma child_fields k :
 accountAt k 1=accountOf (PL k 5) (lamT 4) (kapT k 4) (totalR (accountAt k 1)).
Proof. rewrite (lamT_S 3),(kapT_S k 3). reflexivity. Qed.
Lemma unquad l b : 2<=l -> 4*l<=b -> l<=b.
Proof. lia. Qed.
Lemma next_positive k : (6<=k)%nat -> 0<totalR (accountAt k 1).
Proof. intro K. exact (child_positive (PL k 4) (lamT 3) _ (lamT_ge 3) (account_positive k K)). Qed.
Lemma zero_fit k i V E b :
 (6<=k)%nat -> 0<V -> 0<=b -> 4*lamT i<=2^b -> 4<=E ->
 2^E*V<=row_scale k i ->
 gainAt (lamT i) 0 0*V<threshold k i.
Proof.
 intros K B L W H U.
 exact (zero_gain _ _ _ (price_small k i 0 0 V E b ltac:(lia) (Z.lt_le_incl _ _ B)
   L (unquad _ _ (lamT_ge i) W) ltac:(change (4+2*0+b*0<=E);lia) U)).
Qed.
Lemma single_price k i V :
 vL (lamT i) (kapT k i) (9*Z.of_nat (PL k (S i))+111)<=V ->
 gainAt (lamT i) 0 0*V<threshold k i ->
 sectionCost (accountOf (PL k (S i)) (lamT i) (kapT k i) V) 1.
Proof. intros H T. exact (conj H T). Qed.
Lemma child_cap k : (7<=k)%nat ->
 gainAt (lamT 4) 0 0*totalR (accountAt k 1)<threshold k 4.
Proof.
 intro K.
 pose proof (multiplier_size 4) as W. change (4*lamT 4<=2^9728) in W.
   assert (L:0<=9728) by (clear;lia). assert (H:4<=29852) by (clear;lia).
   pose proof (zero_fit k 4 (totalR (accountAt k 1)) 29852 9728 (PeanoNat.Nat.lt_le_incl _ _ K) (next_positive k (PeanoNat.Nat.lt_le_incl _ _ K))
     L W H (child_budget k K)) as Fit.
   exact Fit.
Qed.
Theorem child_prices k : (7<=k)%nat -> sectionCost (accountAt k 1) 1.
Proof.
 intro K. pose proof (account_positive k (PeanoNat.Nat.lt_le_incl _ _ K)) as B. rewrite child_fields. apply (single_price k 4 _).
 - exact (child_floor k 3 (totalR (firstAccount k)) ltac:(lia)
     (next_constant k 2 ltac:(lia) (next_constant k 1 ltac:(lia)
       (next_constant k 0 ltac:(lia) (root_constant k ltac:(lia))))) B).
 - exact (child_cap k K).
Qed.
End lin3e616_child.

Module lin3e622_money.
Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e38_lvl lin3e304_many lin3e305_room lin3e305_rate lin3e311_small lin3e586_orbit lin3e302_test
 lin3e555_order lin3e588_cost lin3e616_budget lin3e616_price lin3e616_child.
Local Opaque lin3e302_pure.factor lamNext lamT kapT row_scale lin3e549_second.basePrice lin3e547_product.startMass lam3 lin3e566_weight.childWeight
 lin3e566_law.thirdBase.
Lemma fit_three l T V :
 2<=l -> fits_weight l T V 10 20 -> gainAt l 20 10*V<T.
Proof.
 intros L H. unfold fits_weight in H. unfold gainAt.
 change (muL l^10*l^10*V<T).
 assert (Q:0<l^10) by (apply Z.pow_pos_nonneg;lia).
 apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ Q)).
 replace (l^10*(muL l^10*l^10*V)) with (muL l^10*(l^20*V)) by ring. exact H.
Qed.
Theorem three_parent k : (7<=k)%nat -> sectionCost (firstAccount k) 21.
Proof.
 intro K. split;[exact (proj1 (parent_prices k K))|].
 pose proof (multiplier_size 3) as W. change (4*lamT 3<=2^2432) in W.
 pose proof (lamT_ge 3) as G.
 exact (fit_three _ _ _ G (price_small k 3 10 20 (totalR (firstAccount k)) 60000 2432
   ltac:(lia) (Z.lt_le_incl _ _ (account_positive k (PeanoNat.Nat.lt_le_incl _ _ K))) ltac:(lia) ltac:(lia) ltac:(lia) (more_budget k K))).
Qed.
Lemma fit_two l T V :
 2<=l -> fits_weight l T V 1 2 -> gainAt l 2 1*V<T.
Proof.
 intros L H. unfold fits_weight in H. unfold gainAt.
 change (muL l^1*l^1*V<T).
 assert (Q:0<l^1) by (apply Z.pow_pos_nonneg;lia).
 apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ Q)).
 replace (l^1*(muL l^1*l^1*V)) with (muL l^1*(l^2*V)) by ring. exact H.
Qed.
Lemma fit_account k i V :
 sectionCost (accountOf (PL k (S i)) (lamT i) (kapT k i) V) 1 ->
 gainAt (lamT i) 2 1*V<threshold k i ->
 sectionCost (accountOf (PL k (S i)) (lamT i) (kapT k i) V) 3.
Proof. intros H T. exact (conj (proj1 H) T). Qed.
Lemma fit_cap k i V b E :
 (6<=k)%nat -> 0<V -> 0<=b -> 4*lamT i<=2^b -> 6+2*b<=E ->
 2^E*V<=row_scale k i ->
 gainAt (lamT i) 2 1*V<threshold k i.
Proof.
 intros K B L W H U. pose proof (lamT_ge i) as G.
 exact (fit_two _ _ _ G (price_small k i 1 2 V E b ltac:(lia) (Z.lt_le_incl _ _ B)
   L (unquad _ _ G W) ltac:(change (4+2*1+b*2<=E);lia) U)).
Qed.
Theorem three_child k : (7<=k)%nat -> sectionCost (accountAt k 1) 3.
Proof.
 intro K. pose proof (child_prices k K) as C.
 rewrite child_fields in C |- *. refine (fit_account k 4 (totalR (accountAt k 1)) C _).
 pose proof (multiplier_size 4) as W. change (4*lamT 4<=2^9728) in W.
 exact (fit_cap k 4 _ 9728 29852 (PeanoNat.Nat.lt_le_incl _ _ K) (next_positive k (PeanoNat.Nat.lt_le_incl _ _ K))
   ltac:(clear;lia) W ltac:(clear;lia) (child_budget k K)).
Qed.
End lin3e622_money.
