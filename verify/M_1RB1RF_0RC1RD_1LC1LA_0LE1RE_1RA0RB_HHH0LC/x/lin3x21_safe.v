From L3 Require lin3e27_geo lin3e304_many lin3e305_room lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e549_gate lin3e555_order lin3e83_law lin3i40_rows lin3w07_sharp lin3w08_pow lin3w11_mass lin3w11_rows lin3w11_tests.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e549_gate lin3e39_inst lin3e27_geo lin3e38_lvl.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3i40_rows.
Local Open Scope Z_scope.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation PL := lin3e38_lvl.PL.
From L3 Require Import lin3w11_mass lin3w11_rows lin3w11_tests lin3w08_pow.
Unset Lia Cache.
Unset Nia Cache.
Lemma linear_small P : (8<=P)%nat -> 100*(12*Z.of_nat P+16)<=4^Z.of_nat P.
Proof.
 induction P as [|P IH];intro H;[lia|]. destruct (Nat.eq_dec P 7) as [->|N]; [vm_compute;discriminate|].
 specialize (IH ltac:(lia)). rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma threshold_sharp k i : (7<=k)%nat -> (lamT (S i)-1)*4^Z.of_nat (PL k (S (S i)))<5*lin3e304_many.threshold k (S i).
Proof.
 intro K. pose proof (linear_small (PL k (S (S i))) ltac:(pose proof (size_ge k i K);lia)) as Y.
 pose proof (lin3e305_room.kap_all k (S i) ltac:(lia)) as C. pose proof (lin3e40_w4.lamT_ge (S i)) as L.
 unfold lin3e304_many.threshold,vL.
 assert (P0:0<4^Z.of_nat (PL k (S (S i)))) by (apply Z.pow_pos_nonneg;lia).
 revert Y C L P0. generalize (4^Z.of_nat (PL k (S (S i)))) (12*Z.of_nat (PL k (S (S i)))+16) (kapT k (S i)) (lamT (S i)). clear.
 intros x y c l Y C L P0. assert (B:4*x<=5*(4*((x-y)/4+1))-1) by (pose proof (Z.div_mod (x-y) 4 ltac:(lia));pose proof (Z.mod_pos_bound (x-y) 4 ltac:(lia));lia).
 assert (B':x<5*((x-y)/4+1)) by lia. pose proof (proj1 (Z.mul_lt_mono_pos_l (l-1) _ _ ltac:(lia)) B'). lia.
Qed.
Definition tightL k j u i : Prop := 5*(gainAt (lamT (S j)) u i*KU k j)<=16336*topN k j.
Theorem tight_line k j u i W : (7<=k)%nat -> (i<=u)%nat -> 16336*W=massR k j -> tightL k j u i ->
 lin3e549_gate.priceTest (lamT (S j)) (lin3e304_many.threshold k (S j)) (lamT (S j)^Z.of_nat u*W) i.
Proof.
 intros K HI E N. pose proof (lin3e40_w4.lamT_ge (S j)) as L.
 apply lin3i40_rows.price_gain;[lia|exact HI|].
 pose proof (mass_up k j (gainAt (lamT (S j)) u i) 5 16336 K ltac:(lia) (lin3w11_rows.gain_nn _ u i L) N) as M. rewrite <-E in M.
 pose proof (threshold_sharp k j K) as T.
 revert M T. generalize ((lamT (S j)-1)*4^Z.of_nat (PL k (S (S j)))) (gainAt (lamT (S j)) u i) (lin3e304_many.threshold k (S j)). clear. intros p g t M T.
 replace (5*(g*(16336*W))) with (16336*(5*(g*W))) in M by ring. lia.
Qed.
Definition tightLT (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (5,0) (mulU (gU j U I) (kU k j))) (mulD (16336,0) (topD j X)).
Theorem tight_testL k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> tightLT k j U I X=true -> tightL k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold tightL.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (gain0 j u i) as G0.
 exact (leS_bounds _ _ _ _ (mulU_ok 5 _ _ _ ltac:(lia) (Z.mul_nonneg_nonneg _ _ G0 K0) (lit_ub 5 0 ltac:(lia) ltac:(lia))
   (mulU_ok _ _ _ _ G0 K0 (gU_ok j u i U I L EU EI) (kU_ok k j K)))
   (mulD_ok 16336 _ _ _ (lit_lb 16336 0 ltac:(lia) ltac:(lia)) (topD_ok k j X X0 EX)) T).
Qed.
