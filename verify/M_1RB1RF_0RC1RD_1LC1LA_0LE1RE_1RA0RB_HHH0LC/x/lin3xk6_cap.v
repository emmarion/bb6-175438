(* lin3xk6_cap (written by work/lin3xk6/gen_two.py): the price band 8*4^P < price <= 9*4^P on the ordinary line, its meaning (band_line) and its boolean (bandZ) *)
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

(* kk/16336 = mass of the row; 61440/360360 leaves room for the constant part *)
From L3 Require lin3e39_sz lin3e20_zone lin3e305_poly lin3e305_transfer lin3e302_slope lin3e42_fast lin3w48_c_x12_line.
Lemma tiny_alg l x p k : 2<=l -> 2^24<=x -> 0<=p -> 18*p+17<=64*x -> 0<=k<=l*x ->
 2^20*(lin3e302_slope.spread l*((l-1)*(64*x-18*p-17)+10*k))<=lamNext l*(2^16*x^4).
Proof.
 intros L X P P2 K. pose proof (lin3e305_poly.spread_size l L) as [U V].
 assert (D0:0<=(l-1)*(64*x-18*p-17)+10*k) by nia.
 assert (D:(l-1)*(64*x-18*p-17)+10*k<=74*l*x) by nia.
 assert (L4:l^4<=lamNext l).
 { unfold lamNext. replace (l^4) with ((l*l)^2) by ring. apply Z.pow_le_mono_l;unfold muL;nia. }
 assert (A:lin3e302_slope.spread l*((l-1)*(64*x-18*p-17)+10*k)<=l^4*(2368*x)).
 { replace (l^4*(2368*x)) with (32*l^3*(74*l*x)) by ring. apply Z.mul_le_mono_nonneg;assumption. }
 assert (X3:2^24*x<=x^4).
 { replace (x^4) with (x*(x*(x*x))) by ring. assert (1<=x*x) by nia. assert (x<=x*(x*x)) by nia. assert (2^24<=x*(x*x)) by lia. nia. }
 assert (Xp:0<=x^4) by (apply Z.pow_nonneg;lia). assert (Lp:0<=l^4) by (apply Z.pow_nonneg;lia).
 assert (B:2^20*(2368*x)<=2^16*x^4) by lia.
 apply Z.le_trans with (l^4*(2^20*(2368*x))).
 - replace (l^4*(2^20*(2368*x))) with (2^20*(l^4*(2368*x))) by ring. lia.
 - apply Z.mul_le_mono_nonneg;lia.
Qed.
Theorem kap_tiny k i : (7<=k)%nat -> 2^20*kapT k (S i)<=lamT (S i)*4^Z.of_nat (PL k (S (S i))).
Proof.
 intro K. change (2^20*kapLv (lamT i) (kapT k i) (PL k (S i))<=lamNext (lamT i)*4^Z.of_nat (lin3e20_zone.Pnx (PL k (S i)))).
 rewrite lin3e305_transfer.quartic_size.
 pose proof (kapLv_form (lamT i) (kapT k i) (PL k (S i)) 0) as B. rewrite Z.mul_0_r,Z.add_0_r in B. rewrite B.
 pose proof (lin3e305_room.cost_all _ (lin3e42_fast.regA_PL k (S i) ltac:(lia))) as C.
 replace (0-4-lin3e39_sz.CONL (PL k (S i))) with (64*4^Z.of_nat (PL k (S i))-18*Z.of_nat (PL k (S i))-17) by lia.
 pose proof (size_pow (PL k (S i)) (proj1 (lin3e38_lvl.regPL k (S i) ltac:(lia)))) as Sz.
 pose proof (Nat2Z.is_nonneg (PL k (S i))) as P0. pose proof (proj1 (lin3e38_lvl.regPL k (S i) ltac:(lia))) as P9.
 apply tiny_alg;[apply lin3e40_w4.lamT_ge|change (2^24) with (65536*256);lia|exact P0|lia|].
 exact (conj (lin3e305_room.kap_all k i ltac:(lia)) (lin3i40_toll.kap_const k i ltac:(lia))).
Qed.
(* 8 X < price <= 9 X, in the mass units of the ordinary line; 4 parts in 2^20 of slack at the lower edge *)
Definition overG k j u i : Prop := (8*2^20+4)*16336*(lamT (S j)*cR j*base_power k)<=2^20*(gainAt (lamT (S j)) u i*KL k j).
Definition nineG k j u i : Prop := 1*(gainAt (lamT (S j)) u i*KU k j)<=9*16336*topN k j.
Lemma over_alg l x X kp : 2<=l -> 0<X -> 2^20*kp<=l*X -> (8*2^20+4)*(l*X)<=2^20*((l-1)*x+kp) -> 8*X<x.
Proof. intros L K E H. assert (A:(l-1)*(8*X)<(l-1)*x) by nia. apply Z.mul_lt_mono_pos_l in A;lia. Qed.
Lemma nine_alg l x X kp : 2<=l -> 0<=kp -> (l-1)*x+kp<=9*((l-1)*X) -> x<=9*X.
Proof. intros L K E. assert (A:(l-1)*x<=(l-1)*(9*X)) by lia. apply Z.mul_le_mono_pos_l in A;lia. Qed.
Theorem band_line k j d r u i W : (7<=k)%nat -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT k (S j) -> dP d=PL k (S (S j)) -> (i<=u)%nat ->
 vL (lamT (S j)) (kapT k (S j)) r=W -> 16336*W=massR k j -> overG k j u i -> nineG k j u i ->
 8*4^Z.of_nat (dP d)<valueAt d r u i<=9*4^Z.of_nat (dP d).
Proof.
 intros K D El Ek Ep J Em E O N. pose proof (lin3e40_w4.lamT_ge (S j)) as L. rewrite Ep.
 pose proof (lin3i43_cut.mass_at d r u i D J) as V. rewrite El,Ek,Em in V. unfold vL in V.
 assert (X0:0<4^Z.of_nat (PL k (S (S j)))) by (apply Z.pow_pos_nonneg;lia). split.
 - pose proof (proj1 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B. rewrite <-E in B.
   pose proof (lin3w11_rows.gain_nn _ u i (lin3e40_w4.lamT_ge (S j))) as G. unfold overG in O.
   apply (over_alg (lamT (S j)) _ _ (kapT k (S j)) L X0 (kap_tiny k j K)). rewrite V. rewrite (size_unit k j).
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G B) as A.
   pose proof (Z.mul_le_mono_nonneg_r _ _ _ (unitR_nn k j) O) as C.
   revert A C. generalize (gainAt (lamT (S j)) u i). generalize (KL k j) (unitR k j) (lamT (S j)) (cR j) (base_power k). clear. intros kl u l c w g A C.
   replace (g*(kl*u)) with (g*kl*u) in A by ring. replace (g*(16336*W)) with (16336*(g*W)) in A by ring.
   replace ((8*2^20+4)*16336*(l*c*w)*u) with (16336*((8*2^20+4)*(l*(c*u*w)))) in C by ring.
   replace (2^20*(g*kl)*u) with (2^20*(g*kl*u)) in C by ring. lia.
 - pose proof (mass_up k j _ 1 (9*16336) K ltac:(lia) (lin3w11_rows.gain_nn _ u i L) N) as M. rewrite <-E in M.
   apply (nine_alg (lamT (S j)) _ _ (kapT k (S j)) L (lin3e305_room.kap_all k (S j) ltac:(lia))). rewrite V. revert M.
   generalize (gainAt (lamT (S j)) u i) ((lamT (S j)-1)*4^Z.of_nat (PL k (S (S j)))). clear. intros a b M.
   replace (a*(16336*W)) with (16336*(a*W)) in M by ring. lia.
Qed.
Definition bandZ (k j:nat) (U I X:Z) : bool :=
 if 0<=?X then
  if lin3w48_c_y01g_fast.leZ (mulU ((8*2^20+4)*16336,0) (topU j X)) (mulD (1,20) (mulD (gD j U I) (kL k j)))
  then lin3w48_c_y01g_fast.leZ (mulU (1,0) (mulU (gU j U I) (kU k j))) (mulD (9*16336,0) (topD j X)) else false
 else false.
Theorem band_testL k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> bandZ k j U I X=true -> overG k j u i /\ nineG k j u i.
Proof.
 intros K EX EU EI L H. unfold bandZ in H. destruct (0<=?X) eqn:X0;[|discriminate H]. apply Z.leb_le in X0.
 match type of H with (if ?t then _ else _)=true => destruct t eqn:H1;[|discriminate H] end.
 rewrite lin3w48_c_y01g_fast.leZ_eq in H,H1.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (gain0 j u i) as G0. split.
 - unfold overG.
   assert (N:0<=lamT (S j)*cR j*base_power k).
   { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
   exact (leS_bounds _ _ _ _ (mulU_ok ((8*2^20+4)*16336) _ _ _ ltac:(vm_compute;discriminate) N (lit_ub ((8*2^20+4)*16336) 0 ltac:(vm_compute;discriminate) ltac:(lia)) (topU_ok k j X X0 EX))
    (mulD_ok _ _ _ _ (LB_two 20 ltac:(lia)) (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K))) H1).
 - unfold nineG.
   exact (leS_bounds _ _ _ _ (mulU_ok 1 _ _ _ ltac:(lia) (Z.mul_nonneg_nonneg _ _ G0 K0) (lit_ub 1 0 ltac:(lia) ltac:(lia))
    (mulU_ok _ _ _ _ G0 K0 (gU_ok j u i U I L EU EI) (kU_ok k j K)))
    (mulD_ok _ _ _ _ (lit_lb (9*16336) 0 ltac:(lia) ltac:(lia)) (topD_ok k j X X0 EX)) H).
Qed.
