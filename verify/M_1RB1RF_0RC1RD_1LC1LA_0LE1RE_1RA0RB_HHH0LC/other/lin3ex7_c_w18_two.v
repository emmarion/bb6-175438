From L3 Require lin3e11_dom lin3e20_zone lin3e27_geo lin3e302_slope lin3e305_poly lin3e305_room lin3e305_transfer lin3e309_factors lin3e38_lvl lin3e39_inst lin3e39_sz lin3e40_l3 lin3e40_w4 lin3e41_tow lin3e42_fast lin3e437_six lin3e554_source lin3e555_order lin3e566_law lin3e570_row lin3e573_order lin3e596_price lin3e653_start lin3e659_bound lin3e774_residue lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex7_c_w11_tests lin3ex7_c_w17_two lin3ex7_pow lin3i23_rows lin3i43_cut lin3w07_sharp lin3w11_mass lin3w11_rows.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e573_order lin3e659_bound.
Import ListNotations.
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
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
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
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e659_bound lin3e566_law lin3e40_w4 lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice lin3e227_upper.tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e555_order lin3e573_order lin3e38_lvl lin3e40_w4 lin3e305_room lin3e305_transfer lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3ex7_c_w11_tests.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
From L3 Require Import lin3ex7_pow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation underN := lin3ex7_c_w17_two.underN.
Local Opaque lamT lin3e549_second.basePrice base_power thirdBase KU KL unitR cR lin3e227_upper.tollL Z.pow.
Lemma tiny_alg l x p kp : 2<=l -> 4<=x -> 0<=p -> 0<=kp<=l*x ->
 1024*(lin3e302_slope.spread l*((l-1)*(64*x-18*p-17)+10*kp))<=lamNext l*(2^16*x^4).
Proof.
 intros L X P K. pose proof (lin3e305_poly.spread_size l L) as [U V].
 assert (D:(l-1)*(64*x-18*p-17)+10*kp<=74*l*x) by nia.
 assert (A:lin3e302_slope.spread l*((l-1)*(64*x-18*p-17)+10*kp)<=32*l^3*(74*l*x)).
 { eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[exact U|exact D]|].
   apply Z.mul_le_mono_nonneg_r;[nia|exact V]. }
 apply (Z.le_trans _ (l^4*(2424832*x))).
 - replace (l^4*(2424832*x)) with (1024*(32*l^3*(74*l*x))) by ring. lia.
 - apply Z.mul_le_mono_nonneg.
   + apply Z.pow_nonneg;lia.
   + unfold lamNext. replace (l^4) with ((l*l)^2) by ring. apply Z.pow_le_mono_l;unfold muL;nia.
   + lia.
   + change (2^16) with 65536. replace (x^4) with (x*(x*(x*x))) by ring.
     assert (B:16<=x*x) by nia. assert (C:64<=x*(x*x)) by nia. nia.
Qed.
Local Opaque kapLv.
Theorem kap_tiny k i : (6<=k)%nat -> 1024*kapT k (S i)<=row_scale k (S i).
Proof.
 intro K. pose proof (lin3i23_rows.all_constant k i K) as H. unfold row_scale in *.
 change (1024*kapLv (lamT i) (kapT k i) (PL k (S i))<=lamNext (lamT i)*4^Z.of_nat (Pnx (PL k (S i)))).
 rewrite lin3e305_transfer.quartic_size.
 pose proof (kapLv_form (lamT i) (kapT k i) (PL k (S i)) 0) as B.
 rewrite Z.mul_0_r,Z.add_0_r in B. rewrite B.
 pose proof (cost_all _ (regA_PL k (S i) ltac:(lia))) as T.
 replace (0-4-CONL (PL k (S i))) with (64*4^Z.of_nat (PL k (S i))-18*Z.of_nat (PL k (S i))-17) by lia.
 pose proof (proj1 (regPL k (S i) ltac:(lia))) as Sz.
 assert (X4:4<=4^Z.of_nat (PL k (S i))) by (rewrite <-(Z.pow_1_r 4) at 1;apply Z.pow_le_mono_r;lia).
 apply tiny_alg;[apply lamT_ge|exact X4|apply Nat2Z.is_nonneg|exact (conj (kap_all k i ltac:(lia)) H)].
Qed.
Local Opaque kapT.
Definition over3N k j u i : Prop := 5*(lamT (S j)*cR j*base_power k)<=16*(gainAt (lamT (S j)) u i*KL k j).
Lemma over3_alg l x X kp : 2<=l -> 0<=X -> 1024*kp<=l*X -> 5*(l*X)<=16*((l-1)*x+kp) -> X<=4*x.
Proof. intros L X0 K H. assert (A:(l-1)*X<=(l-1)*(4*x)) by nia. apply Z.mul_le_mono_pos_l in A;lia. Qed.
Theorem row_over3 k j d r u i : (7<=k)%nat -> isRow k j d r -> (i<=u)%nat -> over3N k j u i -> 4^Z.of_nat (dP d)<=4*valueAt d r u i.
Proof.
 intros K (D & El & Ek & Ep & Em) I H. pose proof (lamT_ge (S j)) as L.
 pose proof (proj1 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B.
 pose proof (gain_nn _ u i L) as G.
 assert (M:5*(lamT (S j)*4^Z.of_nat (PL k (S (S j))))<=16*(gainAt (lamT (S j)) u i*massR k j)).
 { rewrite (size_unit k j). unfold over3N in H.
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G B) as A.
   pose proof (Z.mul_le_mono_nonneg_r _ _ _ (unitR_nn k j) H) as C.
   refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_l _ _ 16 ltac:(lia) A)).
   refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) (Z.le_trans _ _ _ C (Z.eq_le_incl _ _ _)));ring. }
 pose proof (lin3i43_cut.mass_at d r u i D I) as V. rewrite Em,El,Ek in V. rewrite <-V in M. unfold vL in M. rewrite Ep.
 pose proof (kap_tiny k j ltac:(lia)) as Kc.
 change (row_scale k (S j)) with (lamT (S j)*4^Z.of_nat (PL k (S (S j)))) in Kc.
 exact (over3_alg _ _ _ _ L (Z.pow_nonneg 4 _ ltac:(lia)) Kc M).
Qed.
Local Transparent rowPrice.
Theorem second_low3 k h : (7<=k)%nat -> safeN k 0 h -> over3N k 0 (S h) (S h/2) -> underN k 0 (S h) (S h/2) ->
 let d:=secondD k in let r:=initialUpper k in
 horizonX k=S h /\ lin3e786_switch.secondToll k=false /\ rowPrice d r (S h)<=AP (dP d) /\ wideMarker d r (S h)=(S h/2)%nat /\
 ((S h mod 2=1)%nat \/ (S h mod 4=2)%nat -> lin3e786_test.secondOK k=true).
Proof.
 intros K A Ov Un d r. pose proof (row_second k K) as R.
 pose proof (row_over3 k 0 _ _ (S h) (S h/2) K R (half_le _) Ov) as T.
 destruct (lin3ex7_c_w17_two.row_under k 0 _ _ (S h) (S h/2) K R (half_le _) Un) as (T3 & Ta & Tt).
 change (valueAt (secondD k) (initialUpper k) (S h) (S h/2)) with (rowPrice (secondD k) (initialUpper k) (S h)) in T,T3,Tt.
 pose proof (computed_second k K) as E. pose proof (proj1 (E h) (second_safe k h K A)) as G.
 assert (U:~(S h<horizonX k)%nat).
 { intro J. pose proof (proj2 (E (S h)) J) as Ac.
   assert (W:rowPrice (secondD k) (initialUpper k) (S h)<=M3K k).
   { unfold rowPrice. rewrite scale3_here,offset3_here. exact (proj2 (lin3e596_price.regular_prices k (S h) (S h/2) ltac:(lia)) Ac). }
   unfold M3K in W. change (dP (secondD k)) with (PL k 2) in T.
   pose proof (Nat2Z.is_nonneg (PL k 2)) as P0.
   pose proof (Z.mul_div_le (4^Z.of_nat (PL k 2)-(12*Z.of_nat (PL k 2)+16)) 4 ltac:(lia)) as Dv.
   revert W T P0 Dv. generalize (rowPrice (secondD k) (initialUpper k) (S h)) ((4^Z.of_nat (PL k 2)-(12*Z.of_nat (PL k 2)+16))/4) (4^Z.of_nat (PL k 2)) (Z.of_nat (PL k 2)).
   clear. intros. lia. }
 assert (J:horizonX k=S h) by lia. split;[exact J|].
 assert (T0:lin3e786_switch.secondToll k=false).
 { unfold lin3e786_switch.secondToll. cbv zeta. rewrite J. apply Z.leb_gt. exact Tt. }
 split;[exact T0|]. split;[exact Ta|]. split.
 - destruct R as (D & El & Ek & _ & Em). apply (lin3ex7_c_w17_two.wide_full _ _ _ D);[|exact Ta].
   unfold lin3e573_order.capital. unfold d,r. rewrite Em. exact (Z.lt_le_incl _ _ (massR_pos k 0 ltac:(lia))).
 - unfold lin3e786_test.secondOK. cbv zeta. rewrite T0,J. cbn [orb]. intros [M2|M4].
   + rewrite M2. reflexivity.
   + rewrite M4. rewrite Nat.eqb_refl. unfold lin3e774_residue.scale. rewrite (proj2 (Z.leb_le _ _) T3). rewrite Bool.orb_true_r. reflexivity.
Qed.
Definition over3T (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (5,0) (topU j X)) (mulD (16,0) (mulD (gD j U I) (kL k j))).
Local Transparent cR base_power.
Theorem over3_test k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> over3T k j U I X=true -> over3N k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold over3N.
 assert (N:0<=lamT (S j)*cR j*base_power k).
 { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
 apply (leS_bounds _ _ _ _ (mulU_ok 5 _ _ _ ltac:(lia) N (lit_ub 5 0 ltac:(lia) ltac:(lia)) (topU_ok k j X X0 EX))
   (mulD_ok 16 _ _ _ (lit_lb 16 0 ltac:(lia) ltac:(lia)) (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K))) T).
Qed.
End WidthS.
