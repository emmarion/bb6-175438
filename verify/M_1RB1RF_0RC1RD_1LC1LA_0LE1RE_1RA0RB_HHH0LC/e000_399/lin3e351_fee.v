From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3e38_lvl lin3e245_fire lin3e236_deposit lin3e229_hit lin3e223_place lin3e9_inv lin3e348_mod lin3e252_value lin3e257_div lin3e39_inst lin3e190_merge lin3e239_cells lin3e245_test lin3e340_fee lin3e271_full lin3e237_value lin3e16_child lin3e40_l3 lin3e245_last.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition row_res ka := forall z, z mod mZ (ka+7)=c3h ka -> z mod 4=3.
Lemma third_one ka b c x :
 let P:=front3 ka in
 (3<=ka)%nat -> row_res ka -> bounded3 ka b -> bounded3 ka c -> bounded3 ka x ->
 token P x (train_cost P b c) mod 4=1.
Proof.
 intros P K M B C X.
 assert (R:RegA P) by exact (regA_PL ka 2 K).
 pose proof (priced3 ka b c K (proj1 (proj2 B)) (proj1 (proj2 C))) as U.
 change (Z.of_N (train_cost P b c)=hitCost P b c) in U.
 pose proof (fee_form _ _ _ x _ (proj1 R) U) as F.
 assert (A:Z.of_nat P mod 4=0) by (change (Z.of_nat (PL ka 2) mod 4=0);destruct (PL_mod4 ka 1);lia).
 pose proof (fee_mod _ _ _ _ _ _ _ _ A (charge_mod P R) (M _ (proj1 B)) (M _ (proj1 X)) F).
 lia.
Qed.
Lemma mass_one ka x g rho m s inc G :
 let P:=front3 ka in let q:=fourthSize ka in
 measured4 ka x g rho m s inc -> token P x g mod 4=1 ->
 Z.of_nat (mass (FO q t1) s (N.to_nat (inc+m)) (N.to_nat G)) mod 4=(Z.of_N G+1) mod 4.
Proof.
 intros P q M T.
 pose proof (proj1 (measured_data4 _ _ _ _ _ _ _ M)) as Y.
 destruct M as ((_ & _ & J & _) & _).
 change (15*psi (FO q tE) s=price3 P x g) in J.
 rewrite psiO_cells in J. unfold token in T.
 unfold deposit,bigToken in Y. fold P in Y.
 pose proof (proj2 (price_four P x g)).
 unfold mass. rewrite !Nat2Z.inj_add,odd_cells. lia.
Qed.
