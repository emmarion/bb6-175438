From L3 Require lin3e27_geo lin3e302_pure lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e42_fast lin3e555_order lin3e566_law lin3e584_plan lin3e584_row lin3e630_seed lin3e634_seed lin3e641_shift lin3e653_site lin3e682_cash lin3e682_model.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e42_fast lin3e302_pure lin3e555_order lin3e566_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque PL lin3e35_kap.PK lin3e35_kap.P0K lin3e83_law.Yq lin3e83_law.Bq lin3e224_class.magnify muL lamT kapT lin3e530_ledger.passAt factor gainAt.
From L3 Require Import lin3e682_model lin3e584_plan lin3e584_row lin3e634_seed lin3e641_shift lin3e653_site.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper thirdValue amount profile next_input lin3e437_six.secondD lin3e653_find.limitAt lin3e653_find.lostAt.
From L3 Require Import lin3e682_cash lin3e630_seed.
Local Open Scope nat_scope.
Local Transparent profile amount.
Lemma fourth_cash k : liftCash k 2 (thirdValue k 0)=amount k 0.
Proof. rewrite regular_lift by lia. reflexivity. Qed.
Lemma fifth_cash k : liftCash k 3 (amount k 0)=amount k 1.
Proof. rewrite regular_lift by lia. reflexivity. Qed.
Lemma phase_index z : phase (3+z)=stride z.
Proof.
 unfold phase,stride. destruct (Nat.eqb_spec (3+z) 4), (Nat.eqb_spec z 1);lia.
Qed.
Lemma lifted_cash k z r h :
 let d:=profile k z in
 7<=k -> h=stride z -> fourFund d r h -> fourFund d r (h+4) ->
 liftCash k (3+z) r=next_input d r h.
Proof.
 intros d K H F G.
 assert (B:h=3 \/ h=5) by (rewrite H;unfold stride;destruct (z =? 1);auto).
 pose proof (delivered_mass d r (profile k (S z)) h
   (regA_PL k (S (S (rowIndex z))) ltac:(lia)) (profile_next k z)
   ltac:(lia) ltac:(destruct B as [->| ->];reflexivity) F G) as E.
 unfold liftCash. rewrite phase_index,<-H. cbv zeta.
 change (vL (lamT (S (3+z))) (kapT k (S (3+z))) (next_input d r h)=
   factor (PL k (S (3+z))) (lamT (3+z)) *
    (gainAt (lamT (3+z)) (h-1) (h/2-1)*vL (lamT (3+z)) (kapT k (3+z)) r))%Z in E.
 rewrite <-E. unfold vL. rewrite Z.add_simpl_r,Z.mul_comm,Z.div_mul by (pose proof (lamT_ge (S (3+z)));lia).
 reflexivity.
Qed.
