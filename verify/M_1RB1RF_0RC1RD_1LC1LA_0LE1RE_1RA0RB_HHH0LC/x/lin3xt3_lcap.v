(* lin3xt3_lcap (written by work/lin3xt3/gen_line.py): lin3xf4_cap with the edge 112 in place of 352 (price at most 1.855*4^P): below the window in which the class of the price matters *)
From L3 Require lin3xf4_cap.

From L3 Require lin3xb7_cap lin3e318_ratio lin3e772_index lin3w48_c_y01g_fast.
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

(* kk/16336 = mass of the row; 61440/114000 leaves room for the constant part *)
Definition lowG k j u i : Prop := 61440*(gainAt (lamT (S j)) u i*KU k j)<=114000*16336*topN k j.
Lemma low_alg l x X kp : 2<=l -> 0<=kp -> 61440*((l-1)*x+kp)<=114000*((l-1)*X) -> 61440*x<=114000*X.
Proof. intros L K E. assert (A:(l-1)*(61440*x)<=(l-1)*(114000*X)) by lia. apply Z.mul_le_mono_pos_l in A;lia. Qed.
Theorem low_line k j d r u i W : (7<=k)%nat -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT k (S j) -> dP d=PL k (S (S j)) -> (i<=u)%nat ->
 vL (lamT (S j)) (kapT k (S j)) r=W -> 16336*W=massR k j -> lowG k j u i ->
 15*lin3e772_index.chargeAt (dP d) (valueAt d r u i)<=112*4^Z.of_nat (dP d) /\ valueAt d r u i<=APz (dP d) /\ valueAt d r u i<tollL (dP d).
Proof.
 intros K D El Ek Ep J Em E N. unfold lowG in N. pose proof (lin3e40_w4.lamT_ge (S j)) as L.
 pose proof (mass_up k j _ 61440 (114000*16336) K ltac:(lia) (lin3w11_rows.gain_nn _ u i L) N) as M. rewrite <-E in M.
 pose proof (lin3i43_cut.mass_at d r u i D J) as V. rewrite El,Ek,Em in V.
 assert (M2:61440*vL (lamT (S j)) (kapT k (S j)) (valueAt d r u i)<=114000*((lamT (S j)-1)*4^Z.of_nat (PL k (S (S j))))).
 { rewrite V. revert M. generalize (gainAt (lamT (S j)) u i) ((lamT (S j)-1)*4^Z.of_nat (PL k (S (S j)))). clear. intros a b M.
   replace (a*(16336*W)) with (16336*(a*W)) in M by ring. lia. }
 unfold vL in M2. apply low_alg in M2;[|exact L|exact (lin3e305_room.kap_all k (S j) ltac:(lia))]. rewrite Ep.
 pose proof (lin3e38_lvl.regPL k (S (S j)) ltac:(lia)) as Sz.
 pose proof (lin3e318_ratio.toll_ratio _ Sz) as TR. cbv zeta in TR. destruct TR as (_ & _ & Rr & _).
 pose proof (size_pow _ (size_ge k j K)) as Big. pose proof (Nat2Z.is_nonneg (PL k (S (S j)))) as P0.
 rewrite (lin3h78_wide.ap_form _ Sz) in Rr |- *. unfold lin3e772_index.chargeAt.
 revert M2 Rr Big P0. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j)))) (Z.of_nat (PL k (S (S j)))) (tollL (PL k (S (S j)))). clear. intros. lia.
Qed.
Definition lowGZ (k j:nat) (U I X:Z) : bool := if 0<=?X then lin3w48_c_y01g_fast.leZ (mulU (61440,0) (mulU (gU j U I) (kU k j))) (mulD (114000*16336,0) (topD j X)) else false.
Theorem low_testL k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> lowGZ k j U I X=true -> lowG k j u i.
Proof.
 intros K EX EU EI L H. unfold lowGZ in H. destruct (0<=?X) eqn:X0;[|discriminate H]. apply Z.leb_le in X0. rewrite lin3w48_c_y01g_fast.leZ_eq in H. unfold lowG.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (gain0 j u i) as G0.
 apply (leS_bounds _ _ _ _ (mulU_ok 61440 _ _ _ ltac:(lia) (Z.mul_nonneg_nonneg _ _ G0 K0) (lit_ub 61440 0 ltac:(lia) ltac:(lia))
   (mulU_ok _ _ _ _ G0 K0 (gU_ok j u i U I L EU EI) (kU_ok k j K)))
   (mulD_ok _ _ _ _ (lit_lb (114000*16336) 0 ltac:(lia) ltac:(lia)) (topD_ok k j X X0 EX)) H).
Qed.
