From L3 Require lin3e227_upper lin3e27_geo lin3e302_pure lin3e304_many lin3e305_room lin3e309_factors lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e40_x lin3e41_tow lin3e549_gate lin3e555_order lin3e565_seed lin3e566_weight lin3e570_ready lin3e570_row lin3e573_order lin3e83_law lin3e9_unit lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h42_rect lin3h68_price lin3h70_third lin3h78_wide lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows lin3i40_toll lin3i43_cut lin3w07_sharp lin3w08_lean lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3w48_c_y01g_fast lin3w48_pow.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e549_gate lin3e39_inst lin3e302_pure lin3e27_geo lin3h17_e546_gate lin3h22_values lin3e227_upper.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four lin3h42_rect.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows lin3i40_toll.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation massG := lin3h32_line.massG.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation row_scale := lin3e305_room.row_scale.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
From L3 Require Import lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3w48_pow.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation base_power := lin3e309_factors.base_power.
Unset Lia Cache.
Unset Nia Cache.
Lemma line_two k : (7<=k)%nat -> 16336*BL k=massR k 0.
Proof. intro K. exact (lin3w08_lean.regular_line k K). Qed.
Lemma line_three k : (7<=k)%nat -> 16336*TBL k=massR k 1.
Proof. intro K. exact (eq_sym (lin3h70_third.third_scaleL true k ltac:(lia))). Qed.
Lemma mass_step k i W V : 16336*W=massR k i -> V=factor (PL k (S (S i))) (lamT (S i))*(cfL (lamT (S i)) 4 1*W) -> 16336*V=massR k (S i).
Proof.
 intros H ->. cbn [massR]. unfold lin3e566_weight.childWeight. rewrite <-H,cf41. generalize (factor (PL k (S (S i))) (lamT (S i))) (muL (lamT (S i))) (lamT (S i)^3).
 clear. intros. ring.
Qed.
Lemma line_mass k j : (7<=k)%nat -> 16336*WG k j=massR k (S (S j)).
Proof.
 intro K. induction j as [|j IH].
 - apply (mass_step k 1 (TBL k) _ (line_three k K)).
   change (WG k 0) with (factor (PL k 3) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))). rewrite unit_three. reflexivity.
 - apply (mass_step k (S (S j)) (WG k j) _ IH).
   change (WG k (S j)) with (factor (dP (rowG k j)) (dlam (rowG k j))*(cfL (dlam (rowG k j)) 4 1*WG k j)).
   rewrite (row_lam k lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j),(row_size k j). reflexivity.
Qed.
Definition capG (e k j u i:nat) : Prop := 4096*(gainAt (lamT (S j)) u i*KU k j)<=4095*2^Z.of_nat e*16336*topN k j.
Notation capL := (capG 3).
Notation capK := (capG 6).
Lemma cap_mass e k j d r u i W : (7<=k)%nat -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT k (S j) -> dP d=PL k (S (S j)) -> (i<=u)%nat ->
 vL (lamT (S j)) (kapT k (S j)) r=W -> 16336*W=massR k j -> capG e k j u i ->
 4096*((lamT (S j)-1)*valueAt d r u i+kapT k (S j))<=4095*(2^Z.of_nat e*((lamT (S j)-1)*4^Z.of_nat (dP d))).
Proof.
 intros K D El Ek Ep J Em E N. unfold capG in N. assert (E0:0<=2^Z.of_nat e) by (apply Z.pow_nonneg;lia).
 pose proof (mass_up k j (gainAt (lamT (S j)) u i) 4096 (4095*2^Z.of_nat e*16336) K ltac:(lia) (lin3w11_rows.gain_nn _ u i (lin3e40_w4.lamT_ge (S j))) N) as M.
 pose proof (lin3i43_cut.mass_at d r u i D J) as V. rewrite El,Ek,Em in V. rewrite <-E in M. rewrite Ep.
 change ((lamT (S j)-1)*valueAt d r u i+kapT k (S j)) with (vL (lamT (S j)) (kapT k (S j)) (valueAt d r u i)). rewrite V.
 revert M. generalize (gainAt (lamT (S j)) u i) ((lamT (S j)-1)*4^Z.of_nat (PL k (S (S j)))) (2^Z.of_nat e). clear. intros a b c M.
 replace (a*(16336*W)) with (16336*(a*W)) in M by ring. replace (4095*c*16336*b) with (16336*(4095*(c*b))) in M by ring. lia.
Qed.
Theorem cap_line k j d r u i W : (7<=k)%nat -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT k (S j) -> dP d=PL k (S (S j)) -> (i<=u)%nat ->
 vL (lamT (S j)) (kapT k (S j)) r=W -> 16336*W=massR k j -> capL k j u i -> valueAt d r u i<=APz (dP d).
Proof.
 intros K D El Ek Ep J Em E N. pose proof (cap_mass 3 k j d r u i W K D El Ek Ep J Em E N) as M. change (2^Z.of_nat 3) with 8 in M. rewrite Ep in *.
 rewrite (lin3h78_wide.ap_form _ (lin3e38_lvl.regPL k (S (S j)) ltac:(lia))).
 exact (zero_alg (lamT (S j)) _ _ (kapT k (S j)) _ (lin3e40_w4.lamT_ge (S j)) (lin3e305_room.kap_all k (S j) ltac:(lia)) (Nat2Z.is_nonneg _) (size_pow _ (size_ge k j K)) M).
Qed.
Theorem capk_line k j d r u i W : (7<=k)%nat -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT k (S j) -> dP d=PL k (S (S j)) -> (i<=u)%nat ->
 vL (lamT (S j)) (kapT k (S j)) r=W -> 16336*W=massR k j -> capK k j u i -> valueAt d r u i<=64*4^Z.of_nat (dP d).
Proof.
 intros K D El Ek Ep J Em E N. pose proof (cap_mass 6 k j d r u i W K D El Ek Ep J Em E N) as M. change (2^Z.of_nat 6) with 64 in M.
 pose proof (lin3e40_w4.lamT_ge (S j)) as L. pose proof (lin3e305_room.kap_all k (S j) ltac:(lia)) as K0.
 assert (X:0<=4^Z.of_nat (dP d)) by (apply Z.pow_nonneg;lia). revert M L K0 X.
 generalize (lamT (S j)) (kapT k (S j)) (valueAt d r u i) (4^Z.of_nat (dP d)). clear. intros l c x X M L K X0.
 assert (Y:0<=(l-1)*X) by (apply Z.mul_nonneg_nonneg;lia).
 apply (Z.mul_le_mono_pos_l _ _ (l-1) ltac:(lia)). replace ((l-1)*(64*X)) with (64*((l-1)*X)) by ring. lia.
Qed.
Definition capGZ (e:Z) (k j:nat) (U I X:Z) : bool := if 0<=?X then lin3w48_c_y01g_fast.leZ (mulU (1,12) (mulU (gU j U I) (kU k j))) (mulD (4095*16336,e) (topD j X)) else false.
Theorem cap_testL e ez k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> Z.of_nat e=ez -> capGZ ez k j U I X=true -> capG e k j u i.
Proof.
 intros K EX EU EI L Ez T. unfold capGZ in T. destruct (0<=?X) eqn:X0;[|discriminate T]. apply Z.leb_le in X0. rewrite lin3w48_c_y01g_fast.leZ_eq in T. unfold capG. subst ez.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (gain0 j u i) as G0.
 change 4096 with (2^12). replace (4095*2^Z.of_nat e*16336) with (4095*16336*2^Z.of_nat e) by ring.
 exact (leS_bounds _ _ _ _ (mulU_ok _ _ _ _ (p2n 12) (Z.mul_nonneg_nonneg _ _ G0 K0) (UB_two 12 ltac:(lia))
   (mulU_ok _ _ _ _ G0 K0 (gU_ok j u i U I L EU EI) (kU_ok k j K)))
   (mulD_ok _ _ _ _ (lit_lb (4095*16336) (Z.of_nat e) ltac:(lia) ltac:(lia)) (topD_ok k j X X0 EX)) T).
Qed.
