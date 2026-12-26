From L3 Require lin3e11_dom lin3e227_upper lin3e27_geo lin3e305_room lin3e309_factors lin3e318_ratio lin3e38_lvl lin3e39_inst lin3e40_l3 lin3e40_w4 lin3e41_tow lin3e437_six lin3e554_source lin3e555_order lin3e566_law lin3e570_row lin3e573_order lin3e596_price lin3e653_find lin3e653_start lin3e659_bound lin3e772_index lin3e774_residue lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex7_c_w11_tests lin3ex7_pow lin3h78_wide lin3i23_rows lin3i43_cut lin3w07_sharp lin3w11_mass lin3w11_rows.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e38_lvl lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound.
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
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e40_l3 lin3e437_six lin3e554_source lin3e653_start lin3e570_row.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e11_dom lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_upper lin3e786_switch lin3e83_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e659_bound lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e659_bound lin3e566_law lin3e40_w4 lin3e653_find lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e318_ratio lin3e555_order lin3e573_order lin3e653_find lin3e38_lvl lin3e40_w4 lin3e305_room lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3ex7_c_w11_tests.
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
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque lamT kapT lin3e549_second.basePrice base_power thirdBase KU KL unitR cR tollL Z.pow.
Definition overN k j u i : Prop := 2*(lamT (S j)*cR j*base_power k)<=gainAt (lamT (S j)) u i*KL k j.
Definition underN k j u i : Prop := 61440*(gainAt (lamT (S j)) u i*KU k j)<=360360*topN k j.
Theorem row_over k j d r u i : (7<=k)%nat -> isRow k j d r -> (i<=u)%nat -> overN k j u i -> 4^Z.of_nat (dP d)<=valueAt d r u i.
Proof.
 intros K (D & El & Ek & Ep & Em) I H. pose proof (lamT_ge (S j)) as L.
 pose proof (proj1 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B.
 pose proof (gain_nn _ u i L) as G.
 assert (M:2*(lamT (S j)*4^Z.of_nat (PL k (S (S j))))<=gainAt (lamT (S j)) u i*massR k j).
 { rewrite (size_unit k j). unfold overN in H.
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G B) as A.
   pose proof (Z.mul_le_mono_nonneg_r _ _ _ (unitR_nn k j) H) as C. refine (Z.le_trans _ _ _ _ A).
   replace (gainAt (lamT (S j)) u i*(KL k j*unitR k j)) with (gainAt (lamT (S j)) u i*KL k j*unitR k j) by ring.
   refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) C). ring. }
 pose proof (lin3i43_cut.mass_at d r u i D I) as V. rewrite Em,El,Ek in V. rewrite <-V in M. unfold vL in M. rewrite Ep.
 pose proof (lin3i23_rows.all_constant k (S j) ltac:(lia)) as Kc.
 change (row_scale k (S j)) with (lamT (S j)*4^Z.of_nat (PL k (S (S j)))) in Kc.
 pose proof (Z.pow_nonneg 4 (Z.of_nat (PL k (S (S j)))) ltac:(lia)) as X0.
 revert M Kc L X0. clear. generalize (lamT (S j)) (kapT k (S j)) (valueAt d r u i) (4^Z.of_nat (PL k (S (S j)))). intros l kp x X M Kc L X0.
 assert (A:(l-1)*X<=(l-1)*x) by lia. apply Z.mul_le_mono_pos_l in A;lia.
Qed.
Lemma under_alg l x X kp : 2<=l -> 0<=kp -> 61440*((l-1)*x+kp)<=360360*((l-1)*X) -> 61440*x<=360360*X.
Proof.
 intros L K E. assert (A:(l-1)*(61440*x)<=(l-1)*(360360*X)) by lia. apply Z.mul_le_mono_pos_l in A;lia.
Qed.
Theorem row_under k j d r u i : (7<=k)%nat -> isRow k j d r -> (i<=u)%nat -> underN k j u i ->
 15*chargeAt (dP d) (valueAt d r u i)<=352*4^Z.of_nat (dP d) /\ valueAt d r u i<=AP (dP d) /\ valueAt d r u i<tollL (dP d).
Proof.
 intros K (D & El & Ek & Ep & Em) I N. pose proof (lamT_ge (S j)) as L.
 pose proof (mass_up k j _ 61440 360360 K ltac:(lia) (gain_nn _ u i L) N) as M.
 pose proof (lin3i43_cut.mass_at d r u i D I) as V. rewrite Em,El,Ek in V. rewrite <-V in M. unfold vL in M.
 apply under_alg in M;[|exact L|exact (kap_all k (S j) ltac:(lia))]. rewrite Ep.
 pose proof (regPL k (S (S j)) ltac:(lia)) as Sz.
 pose proof (toll_ratio _ Sz) as TR. cbv zeta in TR. destruct TR as (_ & _ & Rr & _).
 pose proof (size_pow _ (size_ge k j K)) as Big. pose proof (Nat2Z.is_nonneg (PL k (S (S j)))) as P0.
 rewrite (lin3h78_wide.ap_form _ Sz) in Rr |- *. unfold lin3e772_index.chargeAt.
 revert M Rr Big P0. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j)))) (Z.of_nat (PL k (S (S j)))) (tollL (PL k (S (S j)))). clear. intros. lia.
Qed.
Local Transparent lin3e659_bound.wideMarker.
Theorem wide_full d r u : LvD d -> 0<=lin3e573_order.capital d r -> valueAt d r u (u/2)<=AP (dP d) -> wideMarker d r u=(u/2)%nat.
Proof.
 intros D B H. pose proof (half_le u) as U.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (Lw & [E|E] & _).
 - exact E.
 - exfalso. apply Z.leb_gt in E. fold (wideMarker d r u) in E,Lw.
   pose proof (lin3e573_order.mark_order d r u (wideMarker d r u) u (u/2) D B ltac:(lia) U (le_n _) Lw) as O. lia.
Qed.
Local Opaque lin3e659_bound.wideMarker.
Local Transparent rowPrice.
Theorem second_unpaid k h : (7<=k)%nat -> safeN k 0 h -> overN k 0 (S h) (S h/2) -> underN k 0 (S h) (S h/2) ->
 horizonX k=S h /\ lin3e786_switch.secondToll k=false /\ wideMarker (secondD k) (initialUpper k) (S h)=(S h/2)%nat /\
 ((S h mod 4=2)%nat -> lin3e786_test.secondOK k=true).
Proof.
 intros K A Ov Un. pose proof (row_second k K) as R.
 pose proof (row_over k 0 _ _ (S h) (S h/2) K R (half_le _) Ov) as T.
 destruct (row_under k 0 _ _ (S h) (S h/2) K R (half_le _) Un) as (T3 & Ta & Tt).
 change (valueAt (secondD k) (initialUpper k) (S h) (S h/2)) with (rowPrice (secondD k) (initialUpper k) (S h)) in T,T3,Tt.
 pose proof (computed_second k K) as E. pose proof (proj1 (E h) (second_safe k h K A)) as G.
 assert (U:~(S h<horizonX k)%nat).
 { intro J. pose proof (proj2 (E (S h)) J) as Ac.
   assert (W:rowPrice (secondD k) (initialUpper k) (S h)<=M3K k).
   { unfold rowPrice. rewrite scale3_here,offset3_here. exact (proj2 (lin3e596_price.regular_prices k (S h) (S h/2) ltac:(lia)) Ac). }
   unfold M3K in W. change (dP (secondD k)) with (PL k 2) in T.
   pose proof (size_pow _ (size_ge k 0 K)) as Big. pose proof (Nat2Z.is_nonneg (PL k 2)) as P0.
   pose proof (Z.mul_div_le (4^Z.of_nat (PL k 2)-(12*Z.of_nat (PL k 2)+16)) 4 ltac:(lia)) as Dv.
   revert W T Big P0 Dv. generalize (rowPrice (secondD k) (initialUpper k) (S h)) ((4^Z.of_nat (PL k 2)-(12*Z.of_nat (PL k 2)+16))/4) (4^Z.of_nat (PL k 2)) (Z.of_nat (PL k 2)).
   clear. intros. lia. }
 assert (J:horizonX k=S h) by lia. split;[exact J|].
 assert (T0:lin3e786_switch.secondToll k=false).
 { unfold lin3e786_switch.secondToll. cbv zeta. rewrite J. apply Z.leb_gt. exact Tt. }
 split;[exact T0|]. split.
 - destruct R as (D & El & Ek & _ & Em). apply (wide_full _ _ _ D);[|exact Ta].
   unfold lin3e573_order.capital. rewrite Em. exact (Z.lt_le_incl _ _ (massR_pos k 0 ltac:(lia))).
 - intro M4. unfold lin3e786_test.secondOK. cbv zeta. rewrite T0,J,M4. cbn [orb]. rewrite Nat.eqb_refl. unfold lin3e774_residue.scale.
   rewrite (proj2 (Z.leb_le _ _) T3). rewrite Bool.orb_true_r. reflexivity.
Qed.
Definition overT (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (2,0) (topU j X)) (mulD (gD j U I) (kL k j)).
Definition underT (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (61440,0) (mulU (gU j U I) (kU k j))) (mulD (360360,0) (topD j X)).
Local Transparent cR base_power.
Theorem over_test k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> overT k j U I X=true -> overN k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold overN.
 assert (N:0<=lamT (S j)*cR j*base_power k).
 { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
 apply (leS_bounds _ _ _ _ (mulU_ok 2 _ _ _ ltac:(lia) N (lit_ub 2 0 ltac:(lia) ltac:(lia)) (topU_ok k j X X0 EX))
   (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K)) T).
Qed.
Theorem under_test k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> underT k j U I X=true -> underN k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold underN.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0.
 apply (leS_bounds _ _ _ _ (mulU_ok 61440 _ _ _ ltac:(lia) (Z.mul_nonneg_nonneg _ _ (gain0 _ _ _) K0) (lit_ub 61440 0 ltac:(lia) ltac:(lia))
   (mulU_ok _ _ _ _ (gain0 _ _ _) K0 (gU_ok j u i U I L EU EI) (kU_ok k j K)))
   (mulD_ok _ _ _ _ (lit_lb 360360 0 ltac:(lia) ltac:(lia)) (topD_ok k j X X0 EX)) T).
Qed.
End WidthS.
