From L3 Require lin3b1_jump lin3e16_child lin3e190_merge lin3e223_place lin3e229_facts lin3e229_hit lin3e229_test lin3e230_fire lin3e236_deposit lin3e236_measure lin3e237_value lin3e239_cells lin3e257_div lin3e271_full lin3e340_fee lin3e348_mod lin3e38_k2 lin3e38_lvl lin3e39_inst lin3e42_fast lin3e9_inv lin3r13_psi lin3t_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_inv lin3e16_child lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e223_place lin3e229_facts lin3e230_fire lin3e236_measure lin3e236_deposit lin3e229_hit lin3e229_test.
Import ListNotations.
From L3 Require Import lin3e42_fast.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e227_upper.tollL psi lin3e38_up.newLv lin3e224_cross.bigSix lin3e19_cert.debB lin3e19_cert.debc lin3e27_law.U16'.
From L3 Require Import lin3e348_mod lin3e257_div lin3e237_value lin3e38_lvl lin3e340_fee lin3e239_cells lin3e271_full lin3e16_child lin3e190_merge lin3e229_test lin3e229_hit lin3e39_inst.
Local Open Scope Z_scope.
Definition low_res ka := forall z, z mod mZ (ka+5)=c2K ka -> z mod 4=3.
Lemma low_one ka b c x :
 let P:=upperP ka in
 (3<=ka)%nat -> low_res ka -> boundedU ka b -> boundedU ka c -> boundedU ka x ->
 token P x (train_cost P b c) mod 4=1.
Proof.
 intros P K M B C X.
 assert (R:RegA P) by exact (regA_PL ka 1 K).
 pose proof (priced_gap ka b c K (proj1 (proj2 B)) (proj1 (proj2 C))) as U.
 change (Z.of_N (train_cost P b c)=hitCost P b c) in U.
 pose proof (fee_form _ _ _ x _ (proj1 R) U) as F.
 assert (A:Z.of_nat P mod 4=0) by (change (Z.of_nat (PL ka 1) mod 4=0);destruct (PL_mod4 ka 0);lia).
 pose proof (fee_mod _ _ _ _ _ _ _ _ A (charge_mod P R) (M _ (proj1 B)) (M _ (proj1 X)) F).
 lia.
Qed.
Lemma low_mass ka x g rho m s inc G :
 let P:=upperP ka in let q:=third ka in
 measured ka x g rho m s inc -> token P x g mod 4=1 ->
 Z.of_nat (mass (FO q t1) s (N.to_nat (inc+m)) (N.to_nat G)) mod 4=(Z.of_N G+1) mod 4.
Proof.
 intros P q M T.
 pose proof (proj1 (measured_data _ _ _ _ _ _ _ M)) as Y.
 destruct M as ((_ & _ & J & _) & _).
 change (15*psi (FO q tE) s=price3 P x g) in J.
 rewrite psiO_cells in J. unfold token in T.
 unfold deposit,bigToken in Y. fold P in Y.
 pose proof (proj2 (price_four P x g)).
 unfold mass. rewrite !Nat2Z.inj_add,odd_cells. lia.
Qed.
