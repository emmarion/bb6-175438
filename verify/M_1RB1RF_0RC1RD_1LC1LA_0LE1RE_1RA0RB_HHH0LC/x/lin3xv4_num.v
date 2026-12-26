From L3 Require lin3e11_dom lin3e20_zone lin3e27_geo lin3e302_slope lin3e305_poly lin3e305_room lin3e305_transfer lin3e309_factors lin3e38_lvl lin3e39_inst lin3e39_sz lin3e40_l3 lin3e40_w4 lin3e41_tow lin3e42_fast lin3e437_six lin3e554_source lin3e555_order lin3e566_law lin3e570_row lin3e573_order lin3e596_price lin3e653_start lin3e659_bound lin3e774_residue lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3i23_rows lin3i43_cut lin3w07_sharp lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3w48_c_w17_two lin3w48_pow lin3w48_c_w18_two lin3w48_c_w17_two lin3w48_c_w36_test lin3w36_third lin3w48_fast lin3w48_c_w12_level lin3w11_rows lin3e41_fin lin3e565_tail lin3w54_wfast lin3e653_find.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e573_order lin3e659_bound.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e555_order.
Local Open Scope nat_scope.
Local Opaque lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e42_fast lin3e39_sz lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e40_l3 lin3e437_six lin3e554_source lin3e42_fast lin3e653_start lin3e570_row.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e11_dom lin3e20_zone lin3e27_geo.
From L3 Require Import lin3e39_inst lin3e786_switch lin3e83_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e659_bound.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone.
From L3 Require Import lin3e786_switch lin3e786_test.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e659_bound lin3e566_law lin3e40_w4 lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice lin3e227_upper.tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e555_order lin3e573_order lin3e38_lvl lin3e40_w4 lin3e305_room lin3e305_transfer lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3w48_pow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation underN := lin3w48_c_w17_two.underN.
Local Opaque lamT lin3e549_second.basePrice base_power thirdBase KU KL unitR cR lin3e227_upper.tollL Z.pow.
Local Opaque kapLv.
Local Opaque kapT.
From L3 Require lin3xk6_cap lin3xe2_test.
Local Transparent rowPrice.
Local Transparent cR base_power.
From L3 Require Import lin3w48_c_w18_two lin3w48_c_w12_level lin3w48_fast lin3e565_tail lin3e41_fin.
From Coq Require Import Bool.
From L3 Require lin3xk6_cap lin3ya0_width.
From L3 Require Import lin3ya0_z_w48_pow lin3ya0_z_w48_c_w11_tests lin3ya0_z_w48_c_w12_level lin3ya0_z_w48_fast.
(* lin3xv4_num (stage lin3xv4): RATIO TESTS ON THE PRICE OF ANY ROW j, the ratio a variable (X = 4^(size of the row)).
   geT k j U I X a b : b price >= a X   (floor; the loss is 2^-20 relative);   leT k j U I X a b : b price <= a X.   geE / leE: the same on the row's entry (lin3w48_fast.direct), equal for all arguments.
   The number width is a class argument (lin3ya0_width.Width; soundness asks nothing of it).
   They replace one constant per file (over3T 5/16, over20T 1/4, cap4T 4, cap5T 5.5): the row index, the level and the ratio are arguments. *)
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Tactic Notation "entry" reference(E) reference(T) := unfold E,gUe,gDe,direct,entOf;cbn [eMU eLU eMD eLD eKU eKL eTD eTU];rewrite lz,leZ_eq;unfold T,topD,topU,gU,gD;reflexivity.
Definition geT (k j:nat) (U I X a b:Z) : bool := (0<=?X) && leS (mulU (2^20*a+b,0) (topU j X)) (mulD (2^20*b,0) (mulD (gD j U I) (kL k j))).
Definition leT (k j:nat) (U I X a b:Z) : bool := (0<=?X) && leS (mulU (b,0) (mulU (gU j U I) (kU k j))) (mulD (a,0) (topD j X)).
Definition geE (e:ent) (U I X a b:Z) : bool := (0<=?X) &&& leZ (mulU (2^20*a+b,0) (eTU e)) (mulD (2^20*b,0) (mulD (gDe e U I) (eKL e))).
Definition leE (e:ent) (U I X a b:Z) : bool := (0<=?X) &&& leZ (mulU (b,0) (mulU (gUe e U I) (eKU e))) (mulD (a,0) (eTD e)).
Lemma ge_e k j U I X a b : geE (direct k X j) U I X a b=geT k j U I X a b. Proof. entry geE geT. Qed.
Lemma le_e k j U I X a b : leE (direct k X j) U I X a b=leT k j U I X a b. Proof. entry leE leT. Qed.
Lemma ge_alg a b l x X kp : 2<=l -> 0<=X -> 0<=a -> 0<b -> 2^20*kp<=l*X -> (2^20*a+b)*(l*X)<=2^20*b*((l-1)*x+kp) -> a*X<=b*x.
Proof.
 intros L X0 A B K H. assert (K2:b*(2^20*kp)<=b*(l*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (G:2^20*(a*(l*X))<=2^20*(b*((l-1)*x))) by lia. apply Z.mul_le_mono_pos_l in G;[|lia].
 assert (M:(l-1)*(a*X)<=(l-1)*(b*x)). { assert (0<=a*X) by (apply Z.mul_nonneg_nonneg;assumption). lia. }
 apply Z.mul_le_mono_pos_l in M;lia.
Qed.
Theorem ge_ok k j d r u i U I X a b : (7<=k)%nat -> isRow k j d r -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> 0<=a -> 0<b -> geT k j U I X a b=true -> a*4^Z.of_nat (dP d)<=b*valueAt d r u i.
Proof.
 intros K R EX EU EI L A0 B0 T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0.
 assert (N:0<=lamT (S j)*cR j*base_power k).
 { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
 assert (H:(2^20*a+b)*(lamT (S j)*cR j*base_power k)<=2^20*b*(gainAt (lamT (S j)) u i*KL k j)).
 { exact (leS_bounds _ _ _ _ (mulU_ok (2^20*a+b) _ _ _ ltac:(lia) N (eq_ind _ (fun v=>UB v (2^20*a+b,0)) (lit_ub (2^20*a+b) 0 ltac:(lia) ltac:(lia)) _ (Z.mul_1_r _)) (topU_ok k j X X0 EX))
   (mulD_ok (2^20*b) _ _ _ (eq_ind _ (fun v=>LB v (2^20*b,0)) (lit_lb (2^20*b) 0 ltac:(lia) ltac:(lia)) _ (Z.mul_1_r _)) (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K))) T). }
 destruct R as (D & El & Ek & Ep & Em). pose proof (lamT_ge (S j)) as Lm.
 pose proof (proj1 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B.
 pose proof (gain_nn _ u i Lm) as G.
 assert (M:(2^20*a+b)*(lamT (S j)*4^Z.of_nat (PL k (S (S j))))<=2^20*b*(gainAt (lamT (S j)) u i*massR k j)).
 { rewrite (size_unit k j).
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G B) as A.
   pose proof (Z.mul_le_mono_nonneg_r _ _ _ (unitR_nn k j) H) as C.
   refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_l _ _ (2^20*b) ltac:(lia) A)).
   refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) (Z.le_trans _ _ _ C (Z.eq_le_incl _ _ _)));ring. }
 pose proof (lin3i43_cut.mass_at d r u i D L) as V. rewrite Em,El,Ek in V. rewrite <-V in M. unfold vL in M. rewrite Ep.
 pose proof (lin3xk6_cap.kap_tiny k j K) as Kc.
 exact (ge_alg _ _ _ _ _ _ Lm (Z.pow_nonneg 4 _ ltac:(lia)) A0 B0 Kc M).
Qed.
Theorem le_ok k j d r u i U I X a b : (7<=k)%nat -> isRow k j d r -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> 0<=a -> 0<b -> leT k j U I X a b=true -> b*valueAt d r u i<=a*4^Z.of_nat (dP d).
Proof.
 intros K (D & El & Ek & Ep & Em) EX EU EI L A0 B0 T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (gain_nn (lamT (S j)) u i (lamT_ge (S j))) as G0.
 assert (N:b*(gainAt (lamT (S j)) u i*KU k j)<=a*topN k j).
 { exact (leS_bounds _ _ _ _ (mulU_ok b _ _ _ ltac:(lia) (Z.mul_nonneg_nonneg _ _ G0 K0) (eq_ind _ (fun v=>UB v (b,0)) (lit_ub b 0 ltac:(lia) ltac:(lia)) _ (Z.mul_1_r _))
   (mulU_ok _ _ _ _ G0 K0 (gU_ok j u i U I L EU EI) (kU_ok k j K)))
   (mulD_ok _ _ _ _ (eq_ind _ (fun v=>LB v (a,0)) (lit_lb a 0 ltac:(lia) ltac:(lia)) _ (Z.mul_1_r _)) (topD_ok k j X X0 EX)) T). }
 pose proof (mass_up k j _ b a K ltac:(lia) G0 N) as M.
 pose proof (lin3i43_cut.mass_at d r u i D L) as V. rewrite Em,El,Ek in V. rewrite <-V in M. unfold vL in M. rewrite Ep.
 pose proof (kap_all k (S j) ltac:(lia)) as Kp. pose proof (lamT_ge (S j)) as Lm.
 revert M Kp Lm. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j)))) (lamT (S j)) (kapT k (S j)). clear - B0. intros x Y l kp M Kp Lm.
 assert (Kb:0<=b*kp) by (apply Z.mul_nonneg_nonneg;lia).
 assert (A:(l-1)*(b*x)<=(l-1)*(a*Y)) by lia. apply Z.mul_le_mono_pos_l in A;lia.
Qed.
End WidthS.
