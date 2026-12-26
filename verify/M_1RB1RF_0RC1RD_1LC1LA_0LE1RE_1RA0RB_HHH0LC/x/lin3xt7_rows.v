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
(* lin3xt7_rows (worker STRIPS): the floor of the unpaid-row test.
   READ (lin3w36_test.thirdOdd_ok, lin3xe2_test.odd_rowS): the floor "price >= X/4" is used ONLY to place the row's date (the row is over its
   limit dM = (X-12P-16)/4 at the tested date); the law itself (thirdOdd, the odd-row step) has no floor.  So the machine's edge is the limit dM,
   which every cut row passes by construction (lin3xs7_true.row_tie_or_over).  The old floors 5/16 (oddF, oddRowE, Odd2 / Odd3) and 257/1024
   (lin3xe2_test) were the proof's: 5/16 leaves the strip 1/4..5/16 X (MAP: 10 levels to 3000; 282's row two at U-1), 257/1024 a strip of 0.0056 bit.
   Here, with lin3xk6_cap.kap_tiny (2^20 kap <= l X), the floor is (2^18+1)/2^20 (strip 5.5e-6 bit), row index a variable.
   A floor of exactly 1/4 needs kap exactly (closed form: lin3exv_rows.kap_unit) and the row mass exactly (a fixed bracket, mass_bracket):
   that is an exact big-integer comparison, not a width question. *)
Definition over20N k j u i : Prop := (2^18+1)*(lamT (S j)*cR j*base_power k)<=2^20*(gainAt (lamT (S j)) u i*KL k j).
Lemma over20_alg l x X kp : 2<=l -> 0<=X -> 2^20*kp<=l*X -> (2^18+1)*(l*X)<=2^20*((l-1)*x+kp) -> X<=4*x.
Proof. intros L X0 K H. assert (A:(l-1)*X<=(l-1)*(4*x)) by nia. apply Z.mul_le_mono_pos_l in A;lia. Qed.
Theorem row_over20 k j d r u i : (7<=k)%nat -> isRow k j d r -> (i<=u)%nat -> over20N k j u i -> 4^Z.of_nat (dP d)<=4*valueAt d r u i.
Proof.
 intros K (D & El & Ek & Ep & Em) I H. pose proof (lamT_ge (S j)) as L.
 pose proof (proj1 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B.
 pose proof (gain_nn _ u i L) as G.
 assert (M:(2^18+1)*(lamT (S j)*4^Z.of_nat (PL k (S (S j))))<=2^20*(gainAt (lamT (S j)) u i*massR k j)).
 { rewrite (size_unit k j). unfold over20N in H.
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G B) as A.
   pose proof (Z.mul_le_mono_nonneg_r _ _ _ (unitR_nn k j) H) as C.
   refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_l _ _ (2^20) ltac:(lia) A)).
   refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) (Z.le_trans _ _ _ C (Z.eq_le_incl _ _ _)));ring. }
 pose proof (lin3i43_cut.mass_at d r u i D I) as V. rewrite Em,El,Ek in V. rewrite <-V in M. unfold vL in M. rewrite Ep.
 pose proof (lin3xk6_cap.kap_tiny k j K) as Kc.
 exact (over20_alg _ _ _ _ L (Z.pow_nonneg 4 _ ltac:(lia)) Kc M).
Qed.
Definition over20T (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (2^18+1,0) (topU j X)) (mulD (2^20,0) (mulD (gD j U I) (kL k j))).
Theorem over20_test k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> over20T k j U I X=true -> over20N k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold over20N.
 assert (N:0<=lamT (S j)*cR j*base_power k).
 { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
 apply (leS_bounds _ _ _ _ (mulU_ok (2^18+1) _ _ _ ltac:(lia) N (lit_ub (2^18+1) 0 ltac:(lia) ltac:(lia)) (topU_ok k j X X0 EX))
   (mulD_ok (2^20) _ _ _ (lit_lb (2^20) 0 ltac:(lia) ltac:(lia)) (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K))) T).
Qed.
(* the old floors imply the new one (as propositions) *)
Lemma over3_20 k j u i : lin3w48_c_w18_two.over3N k j u i -> over20N k j u i.
Proof.
 unfold lin3w48_c_w18_two.over3N,over20N. intro H.
 assert (0<=lamT (S j)*cR j*base_power k) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]). lia.
Qed.
Lemma over4_20 k j u i : lin3xe2_test.over4N k j u i -> over20N k j u i.
Proof.
 unfold lin3xe2_test.over4N,over20N. intro H.
 assert (0<=lamT (S j)*cR j*base_power k) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]). lia.
Qed.
(* the date: safe at u-1 and over at u places the cut at u, for the machine's row (any index) *)
Theorem over_limit k j d r u i : (7<=k)%nat -> isRow k j d r -> (i<=u)%nat -> over20N k j u i -> valueAt d r u i>(4^Z.of_nat (dP d)-(12*Z.of_nat (dP d)+16))/4.
Proof.
 intros K R I H. pose proof (row_over20 k j d r u i K R I H) as A. pose proof (Nat2Z.is_nonneg (dP d)) as P0.
 pose proof (Z.mul_div_le (4^Z.of_nat (dP d)-(12*Z.of_nat (dP d)+16)) 4 ltac:(lia)) as Dv. lia.
Qed.
