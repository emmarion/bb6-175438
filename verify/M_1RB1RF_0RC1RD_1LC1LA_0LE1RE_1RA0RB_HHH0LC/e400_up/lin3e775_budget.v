From L3 Require lin3e227_upper lin3e230_tight lin3e288_reserve lin3e35_cst lin3e35_hcr lin3e35_kap lin3e38_sz lin3e774_residue lin3e775_bill lin3e775_walk lin3e93_sweep lin3e9_inv lin3m2_ahalf lin3r13_psi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3m2_ahalf lin3r13_psi lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e775_bill lin3e774_residue lin3e775_walk lin3e230_tight lin3e35_cst lin3e35_kap lin3e35_hcr lin3e38_sz lin3e227_upper lin3e288_reserve lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma small_cost p q n T i m :
 (q+n=2*p)%nat -> bill q n T true (T+scale (S q)) i m ->
 shortCost q n T<=256*scale p*scale p+18*Z.of_nat p+40.
Proof.
 intros J (I & _ & V). fold (shortE q n T) in V. unfold shortCost. cbv zeta.
 replace (q+n+3)%nat with (S (q+n+2)) in * by lia.
 pose proof (pow4_L (S (q+n+2))) as L. fold (scale (S (S (q+n+2)))) in L.
 replace (S (S (q+n+2))) with (4+(p+p))%nat in L by lia.
 rewrite !scale_add in L. change (scale 4) with 256 in L.
 rewrite psiE_gen. pose proof (kapG_le 1 (q+n+2)). pose proof (proj1 (cOv_spec (S (q+n+2)))).
 unfold psi in V. nia.
Qed.
Lemma rich_budget p G a : RegSz p -> rich p G -> 0<=a ->
 256*scale p*scale p+18*Z.of_nat p+40+4100<=Z.of_N (hold p G a).
Proof.
 intros R H U. unfold rich in H. rewrite p4_eq in H. fold (scale p) in H.
 unfold hold,gz,tollL. rewrite (KR_R p R),(UoN_R p R),(KdC_R p R).
 pose proof (pow4_L p) as L. fold (scale (S p)) in L. rewrite scaleS in L.
 pose proof (LpN_lin p). pose proof (proj1 R).
 match goal with |- _<=Z.of_N (Z.to_N ?A) => pose proof (no_loss A) end.
 nia.
Qed.
