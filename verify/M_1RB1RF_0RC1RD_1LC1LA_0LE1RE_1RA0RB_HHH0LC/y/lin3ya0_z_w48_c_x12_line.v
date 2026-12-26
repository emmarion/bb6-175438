(* lin3ya0_z_w48_c_x12_line: lin3w48_c_x12_line, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e27_geo lin3e309_factors lin3e39_inst lin3e555_order lin3e83_law lin3w07_sharp lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e27_geo.
From L3 Require Import lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_x12_line.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation base_power := lin3e309_factors.base_power.
Unset Lia Cache.
Unset Nia Cache.
Definition highLT (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (16336,4) (topU j X)) (mulD (gD j U I) (kL k j)).
Definition zeroLT (k j:nat) (U X:Z) : bool := (0<=?X) && leS (mulU (1,12) (mulU (zpU (lxU (S j)) U) (kU k j))) (mulD (4095*16336,3) (topD j X)).
Definition cornLT (k j:nat) (U I X:Z) : bool :=
 (0<=?X) && leS (mulU (1,39) (mulU (powU (lxU (S j)) 7) (mulU (gU (S j) U I) (mulU (mulU (mxU (lxU (S j))) (powU (lxU (S j)) 3)) (kU k j)))))
  (mulD (16336,0) (mulD (1,36+16*Z.of_nat j) (1,X))).
Theorem high_testL k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> highLT k j U I X=true -> highL k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold highL. change (16336*16) with (16336*2^4).
 assert (N:0<=lamT (S j)*cR j*base_power k).
 { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
 exact (leS_bounds _ _ _ _ (mulU_ok (16336*2^4) _ _ _ ltac:(vm_compute;discriminate) N (lit_ub 16336 4 ltac:(lia) ltac:(lia)) (topU_ok k j X X0 EX))
   (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K)) T).
Qed.
Theorem zero_testL k j u U X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> zeroLT k j U X=true -> zeroL k j u.
Proof.
 intros K EX EH T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold zeroL. assert (U0:0<=U) by lia. rewrite EH.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (pn (lamT (S j)) U (lam0 _)) as L0.
 change 4096 with (2^12). change (4095*8*16336) with (4095*16336*2^3).
 exact (leS_bounds _ _ _ _ (mulU_ok _ _ _ _ (p2n 12) (Z.mul_nonneg_nonneg _ _ L0 K0) (UB_two 12 ltac:(lia))
   (mulU_ok _ _ _ _ L0 K0 (zpU_ok _ _ _ (lam0 _) U0 (lxU_ok _)) (kU_ok k j K)))
   (mulD_ok _ _ _ _ (lit_lb (4095*16336) 3 ltac:(lia) ltac:(lia)) (topD_ok k j X X0 EX)) T).
Qed.
Theorem corn_testL k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> cornLT k j U I X=true -> cornL k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold cornL,cR. rewrite (base_at k X EX).
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (lam0 (S j)) as L0. pose proof (mu0 (S j)) as M0.
 assert (A3:0<=lamT (S j)^3) by exact (pn _ 3 L0). assert (A7:0<=lamT (S j)^7) by exact (pn _ 7 L0).
 assert (B1:0<=muL (lamT (S j))*lamT (S j)^3) by exact (Z.mul_nonneg_nonneg _ _ M0 A3).
 assert (B2:0<=muL (lamT (S j))*lamT (S j)^3*KU k j) by exact (Z.mul_nonneg_nonneg _ _ B1 K0).
 pose proof (gain0 (S j) u i) as G0. pose proof (Z.mul_nonneg_nonneg _ _ G0 B2) as B3.
 refine (leS_bounds _ _ _ _ (mulU_ok _ _ _ _ (p2n 39) (Z.mul_nonneg_nonneg _ _ A7 B3) (UB_two 39 ltac:(lia))
   (mulU_ok _ _ _ _ A7 B3 (powU_ok _ _ 7 L0 (lxU_ok _)) (mulU_ok _ _ _ _ G0 B2 (gU_ok (S j) u i U I L EU EI)
     (mulU_ok _ _ _ _ B1 K0 (mulU_ok _ _ _ _ M0 A3 (mxU_ok _ _ (lxU_ok _)) (powU_ok _ _ 3 L0 (lxU_ok _))) (kU_ok k j K)))))
   (mulD_ok 16336 _ _ _ _ (mulD_ok _ _ _ _ (LB_two _ _) (LB_two X X0))) T).
 - exact (lit_lb 16336 0 ltac:(lia) ltac:(lia)).
 - lia.
Qed.
End WidthS.
