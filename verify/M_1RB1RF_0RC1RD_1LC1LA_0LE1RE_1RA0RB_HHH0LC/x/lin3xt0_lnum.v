(* lin3xt0_lnum (stage lin3xt0): THE LINE'S TOLL TEST (32771/3072 tops in place of highL's 16), for the tall row of lin3xt0_line.
   tollLN k j u i -> tollL <= value at marker i, for a line row of mass massR k j / 16336 (lin3x12_line.high_line's setting); its integer test tollLT. *)
From L3 Require lin3w48_fast lin3w48_pow lin3w48_c_w11_tests lin3x12_line lin3w48_c_w24_two lin3w48_c_w18_two lin3e27_geo lin3e302_pure lin3e305_room lin3e309_factors lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e40_x lin3e41_tow lin3e555_order lin3e566_weight lin3e573_order lin3e83_law lin3e9_unit lin3h30_ladder lin3h32_line lin3h36_four lin3h68_price lin3h70_third lin3h78_wide lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows lin3i40_toll lin3i43_cut lin3w07_sharp lin3w08_lean lin3w08_pow lin3w11_mass lin3w11_rows lin3w11_tests.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e27_geo lin3e302_pure lin3e38_lvl lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows lin3i40_toll.
Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
From L3 Require Import lin3w11_mass lin3w11_rows lin3w11_tests lin3w08_pow.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation base_power := lin3e309_factors.base_power.
Unset Lia Cache.
Unset Nia Cache.
Definition tollLN k j u i : Prop := 16336*32771*(lamT (S j)*cR j*base_power k)<=3072*(gainAt (lamT (S j)) u i*KL k j).
Theorem toll_line k j d r u i W : (7<=k)%nat -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT k (S j) -> dP d=PL k (S (S j)) ->
 vL (lamT (S j)) (kapT k (S j)) r=W -> 16336*W=massR k j -> (i<=u)%nat -> tollLN k j u i -> lin3e227_upper.tollL (dP d)<=valueAt d r u i.
Proof.
 intros K D El Ek Ep Em E I H. pose proof (lin3e40_w4.lamT_ge (S j)) as L.
 pose proof (proj1 (mass_bracket k j ltac:(lia) (lin3w07_sharp.base_big k K))) as B. rewrite <-E in B.
 pose proof (lin3w11_rows.gain_nn _ u i L) as G.
 assert (M:32771*(lamT (S j)*4^Z.of_nat (PL k (S (S j))))<=3072*(gainAt (lamT (S j)) u i*W)).
 { rewrite (size_unit k j). unfold tollLN in H.
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ G B) as A.
   pose proof (Z.mul_le_mono_nonneg_r _ _ _ (unitR_nn k j) H) as C.
   revert A C. generalize (gainAt (lamT (S j)) u i). generalize (KL k j) (unitR k j) (lamT (S j)) (cR j) (base_power k). clear. intros kl u l c w g A C.
   replace (g*(kl*u)) with (g*kl*u) in A by ring. replace (g*(16336*W)) with (16336*(g*W)) in A by ring.
   replace (16336*32771*(l*c*w)*u) with (16336*(32771*(l*(c*u*w)))) in C by ring. replace (3072*(g*kl)*u) with (3072*(g*kl*u)) in C by ring. lia. }
 pose proof (lin3i43_cut.mass_at d r u i D I) as V. rewrite El,Ek,Em in V. rewrite <-V in M. unfold vL in M. rewrite Ep.
 pose proof (lin3w48_c_w18_two.kap_tiny k j ltac:(lia)) as Kc.
 change (lin3e305_room.row_scale k (S j)) with (lamT (S j)*4^Z.of_nat (PL k (S (S j)))) in Kc.
 pose proof (lin3w48_c_w24_two.toll_alg _ _ _ _ L (Z.pow_nonneg 4 _ ltac:(lia)) Kc M) as W0.
 pose proof (lin3h78_wide.toll_form _ (regPL k (S (S j)) ltac:(lia))) as T.
 pose proof (Nat2Z.is_nonneg (PL k (S (S j)))) as P0.
 revert W0 T P0. generalize (lin3e227_upper.tollL (PL k (S (S j)))) (valueAt d r u i) (4^Z.of_nat (PL k (S (S j)))) (Z.of_nat (PL k (S (S j)))). clear. intros. lia.
Qed.
Definition tollLT (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (16336*32771,0) (topU j X)) (mulD (3072,0) (mulD (gD j U I) (kL k j))).
Theorem toll_testL k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> tollLT k j U I X=true -> tollLN k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold tollLN.
 assert (N:0<=lamT (S j)*cR j*base_power k).
 { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
 exact (leS_bounds _ _ _ _ (mulU_ok (16336*32771) _ _ _ ltac:(lia) N (lit_ub (16336*32771) 0 ltac:(lia) ltac:(lia)) (topU_ok k j X X0 EX))
   (mulD_ok 3072 _ _ _ (lit_lb 3072 0 ltac:(lia) ltac:(lia)) (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K))) T).
Qed.
(* the same test in the lin3w48 float modules (those of the fast table entries), and its fast form *)
Module W48.
Import lin3w48_pow lin3w48_c_w11_tests.
Definition tollLT2 (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (16336*32771,0) (topU j X)) (mulD (3072,0) (mulD (gD j U I) (kL k j))).
Theorem toll_testL2 k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> tollLT2 k j U I X=true -> tollLN k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold tollLN.
 assert (N:0<=lamT (S j)*cR j*base_power k).
 { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
 exact (leS_bounds _ _ _ _ (mulU_ok (16336*32771) _ _ _ ltac:(lia) N (lit_ub (16336*32771) 0 ltac:(lia) ltac:(lia)) (topU_ok k j X X0 EX))
   (mulD_ok 3072 _ _ _ (lit_lb 3072 0 ltac:(lia) ltac:(lia)) (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K))) T).
Qed.
Definition tollLE (e:lin3w48_fast.ent) (U I X:Z) : bool := if (0<=?X) then lin3w48_fast.leZ (mulU (16336*32771,0) (lin3w48_fast.eTU e)) (mulD (3072,0) (mulD (lin3w48_fast.gDe e U I) (lin3w48_fast.eKL e))) else false.
Lemma toll_le k j U I X : tollLE (lin3w48_fast.direct k X j) U I X=tollLT2 k j U I X.
Proof.
 unfold tollLE,lin3w48_fast.gUe,lin3w48_fast.gDe,lin3w48_fast.direct,lin3w48_fast.entOf. cbn [lin3w48_fast.eMU lin3w48_fast.eLU lin3w48_fast.eMD lin3w48_fast.eLD lin3w48_fast.eKU lin3w48_fast.eKL lin3w48_fast.eTD lin3w48_fast.eTU].
 rewrite lin3w48_fast.lz,lin3w48_fast.leZ_eq. unfold tollLT2,topD,topU,gU,gD. reflexivity.
Qed.
End W48.
