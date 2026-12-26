From L3 Require Import lin3e27_merge lin3e214_end lin3e229_hit lin3e239_charge lin3e38_sz lin3e39_sz lin3e42_fast lin3e20_zone lin3e237_value lin3e257_div.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e239_cells lin3e276_enter.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3e16_child.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e9_unit lin3e190_merge lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque price3 p4.
Lemma exact_length P x g s m G :
 let q:=S (Pnx P) in let L:=mass (FO q t1) s (N.to_nat m) (N.to_nat G) in
 measured_child P x g s m ->
 15*Z.of_nat L=yield3 P x g-price3 P x g+15*(1+Z.of_N G).
Proof.
 intros q L (_ & Phi & U). pose proof (proj1 (exact_fees P x g)).
 rewrite psiO_cells in Phi. unfold L,mass,q. rewrite !Nat2Z.inj_add,lin3e239_cells.odd_cells. lia.
Qed.
Lemma incoming_size P x g : RegA P -> 4*x<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) ->
 (128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true-3-
 (128*4^Z.of_nat P*x+PEc (S P) (KR P) true)+(Z.of_N g-4)<=2048*p4 (P+P).
Proof.
 intros (R & _) X H. unfold hitValue in H. rewrite p4plus,p4_eq.
 pose proof (proj2 (charge_limits _ R)) as A.
 pose proof (A_big _ R) as B. pose proof (L_A _ R) as L.
 pose proof (n_A _ R) as D. pose proof (OGPE_R _ R) as E.
 set (a:=4^Z.of_nat P) in *.
 assert (M:1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (T:128*a*x<=32*(a*a)).
 { replace (128*a*x) with (32*a*(4*x)) by ring.
   rewrite (Z.mul_assoc 32 a a). apply Z.mul_le_mono_nonneg_l;lia. }
 rewrite Z.mul_add_distr_r,Z.mul_1_l. lia.
Qed.
