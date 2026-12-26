(* lin3ya0_z_w48_c_x21_safe: lin3w48_c_x21_safe, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e39_inst lin3e555_order lin3e83_law lin3w07_sharp lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e39_inst.
From L3 Require Import lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_x21_safe.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Local Notation gainAt := lin3e555_order.gainAt.
Unset Lia Cache.
Unset Nia Cache.
Definition tightLT (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (5,0) (mulU (gU j U I) (kU k j))) (mulD (16336,0) (topD j X)).
Theorem tight_testL k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> tightLT k j U I X=true -> tightL k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold tightL.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (gain0 j u i) as G0.
 exact (leS_bounds _ _ _ _ (mulU_ok 5 _ _ _ ltac:(lia) (Z.mul_nonneg_nonneg _ _ G0 K0) (lit_ub 5 0 ltac:(lia) ltac:(lia))
   (mulU_ok _ _ _ _ G0 K0 (gU_ok j u i U I L EU EI) (kU_ok k j K)))
   (mulD_ok 16336 _ _ _ (lit_lb 16336 0 ltac:(lia) ltac:(lia)) (topD_ok k j X X0 EX)) T).
Qed.
End WidthS.
