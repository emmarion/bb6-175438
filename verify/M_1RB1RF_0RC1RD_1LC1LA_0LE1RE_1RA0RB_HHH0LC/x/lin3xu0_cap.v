(* lin3xu0_cap (stage lin3xu0, ROWGEN): the price of any row at most 4 tops, as a test on its entry (lin3xi2_num.cap5T with 4 in place of 5.5).  Row three Carry needs it: above 4 tops the entry uses the two-row form bothThird. *)
From L3 Require lin3xi2_spent lin3w48_c_w17_two lin3w48_c_w18_two lin3w48_c_w12_level lin3w48_c_w17_rest lin3w48_fast lin3w12_guards lin3w12_rowg lin3i48_shape lin3i49_final lin3e572_real lin3e572_depth lin3f10_guard lin3f27_link lin3e11_dom lin3e227_upper lin3e27_geo lin3e305_room lin3e309_factors lin3e318_ratio lin3e38_lvl lin3e39_inst lin3e40_l3 lin3e40_w4 lin3e41_tow lin3e437_six lin3e554_source lin3e555_order lin3e566_law lin3e570_row lin3e573_order lin3e596_price lin3e653_find lin3e653_start lin3e659_bound lin3e772_index lin3e774_residue lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3h78_wide lin3i23_rows lin3i43_cut lin3w07_sharp lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3w48_pow.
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
From L3 Require Import lin3e318_ratio lin3e555_order lin3e573_order lin3e653_find lin3e38_lvl lin3e40_w4 lin3e305_room lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3w48_pow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque lamT kapT lin3e549_second.basePrice base_power thirdBase KU KL unitR cR tollL Z.pow.
From L3 Require Import lin3w48_fast.
Definition cap4E (e:ent) (U I X:Z) : bool := (0<=?X)%Z &&& leZ (mulU (2,0)%Z (mulU (gUe e U I) (eKU e))) (mulD (8,0)%Z (eTD e)).
Definition cap4T (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (2,0) (mulU (gU j U I) (kU k j))) (mulD (8,0) (topD j X)).
Local Tactic Notation "entry" reference(E) reference(T) := unfold E,gUe,gDe,direct,entOf;cbn [eMU eLU eMD eLD eKU eKL eTD eTU];rewrite lz,leZ_eq;unfold T,topD,topU,gU,gD;reflexivity.
Lemma cap4_e k j U I X : cap4E (direct k X j) U I X=cap4T k j U I X. Proof. entry cap4E cap4T. Qed.
Local Transparent cR base_power.
Theorem cap4_ok k j d r u i U I X : (7<=k)%nat -> isRow k j d r -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> cap4T k j U I X=true -> 2*valueAt d r u i<=8*4^Z.of_nat (dP d).
Proof.
 intros K (D & El & Ek & Ep & Em) EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (gain_nn (lamT (S j)) u i (lamT_ge (S j))) as G0.
 assert (N:2*(gainAt (lamT (S j)) u i*KU k j)<=8*topN k j).
 { apply (leS_bounds _ _ _ _ (mulU_ok 2 _ _ _ ltac:(lia) (Z.mul_nonneg_nonneg _ _ G0 K0) (lit_ub 2 0 ltac:(lia) ltac:(lia))
   (mulU_ok _ _ _ _ G0 K0 (gU_ok j u i U I L EU EI) (kU_ok k j K)))
   (mulD_ok _ _ _ _ (lit_lb 8 0 ltac:(lia) ltac:(lia)) (topD_ok k j X X0 EX)) T). }
 pose proof (mass_up k j _ 2 8 K ltac:(lia) G0 N) as M.
 pose proof (lin3i43_cut.mass_at d r u i D L) as V. rewrite Em,El,Ek in V. rewrite <-V in M. unfold vL in M. rewrite Ep.
 pose proof (kap_all k (S j) ltac:(lia)) as Kp. pose proof (lamT_ge (S j)) as Lm.
 revert M Kp Lm. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j)))) (lamT (S j)) (kapT k (S j)). clear. intros x Y l kp M Kp Lm.
 assert (A:(l-1)*(2*x)<=(l-1)*(8*Y)) by lia. apply Z.mul_le_mono_pos_l in A;lia.
Qed.
