From L3 Require lin3e224_class lin3e227_relay lin3e27_geo lin3e38_lvl lin3e39_inst lin3e41_fin lin3e525_plan lin3e547_product lin3e549_normal lin3e553_scan lin3e554_source lin3e555_order lin3e566_law lin3e566_weight lin3e595_mass lin3e682_model lin3e83_law lin3e92_inv.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e41_fin lin3e83_law lin3e92_inv lin3e224_class lin3e227_relay lin3e525_plan lin3e547_product lin3e549_normal lin3e553_scan lin3e554_source lin3e555_order lin3e566_weight lin3e566_law lin3e595_mass.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque PL lin3e35_kap.PK lin3e35_kap.P0K Yq Bq magnify muL lamT kapT lin3e530_ledger.passAt lin3e302_pure.factor gainAt.
From L3 Require Import lin3e682_model lin3e595_mass.
Local Open Scope nat_scope.
Local Opaque initialUpper thirdValue lin3e584_plan.amount lin3e584_row.profile lin3e634_seed.next_input lin3e437_six.secondD lin3e653_find.limitAt lin3e653_find.lostAt.
Local Transparent lamT PL kapT gainAt initialUpper thirdValue.
Lemma capital_start k : 7<=k ->
 startMass k=(magnify k*(17*Yq k 20 5*(5*Bq k-1)))%Z.
Proof.
 intro K. unfold startMass. rewrite amount_at. unfold balanceAt.
 change (20+8*0) with 20. change (2+(3+2*0)) with 5.
 rewrite factor_balance,(vv_tok k ltac:(lia) 20 5 ltac:(lia) ltac:(unfold expOK;lia)).
 reflexivity.
Qed.
Lemma seed_cash k : 7<=k -> firstCash k=initialUpper k.
Proof.
 intro K. unfold firstCash. rewrite <-(capital_start k K).
 unfold initialUpper,upperAmount,regularPrice. rewrite Z.pow_0_r,Z.mul_1_l.
 reflexivity.
Qed.
Lemma regular_lift k i r : i<>4 ->
 liftCash k i r=childStart (PL k (S i)) (lamT i) (kapT k i) r.
Proof.
 intro H. unfold liftCash,phase. rewrite (proj2 (Nat.eqb_neq i 4) H).
 cbv zeta. unfold gainAt.
 change (Z.of_nat (5/2-1)) with 1%Z.
 change (Z.of_nat (5-1-(5/2-1))) with 3%Z.
 rewrite Z.pow_1_r. unfold childStart,childWeight. rewrite kapT_S.
 rewrite <- (Z.mul_assoc (muL _) (_^3) (vL _ _ _)). reflexivity.
Qed.
Lemma third_cash k : 7<=k -> liftCash k 1 (initialUpper k)=thirdValue k 0.
Proof.
 intro K. rewrite regular_lift by lia.
 pose proof (initial_mass k ltac:(lia)) as E.
 unfold regularPrice in E. rewrite Z.pow_0_r,Z.mul_1_l in E.
 unfold childStart,thirdValue,thirdPrice,thirdBase.
 rewrite Z.pow_0_r,Z.mul_1_l. rewrite <-lam3_T,<-(kap3K_T k),E.
 reflexivity.
Qed.
