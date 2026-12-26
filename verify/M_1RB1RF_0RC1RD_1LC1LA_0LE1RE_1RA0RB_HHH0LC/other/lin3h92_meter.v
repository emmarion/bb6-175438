From L3 Require lin3h05_origin.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e83_law lin3e137_cnt lin3e223_cycle lin3e308_gate lin3e308_test lin3e368_origin lin3e653_find.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque pK P0K cntA.
Definition measuredL k q := Yq k 17 4*lam2^Z.of_nat (q+2).
Definition chargeL k q := 160*1021*256*1021*measuredL k q.
Definition turnsOKL k q := chargeL k q <? 2^pK k.
Lemma meter_formulaL k q :
 lin3e308_gate.amount k (17+8*q) (2+2*q)=Yq k 17 4*lam2^Z.of_nat q.
Proof.
 unfold lin3e308_gate.amount,Yq. rewrite !p2_pow.
 replace (Z.of_nat (2+(2+2*q)-2)) with (2+2*Z.of_nat q) by lia.
 replace (4*Z.of_nat (17+8*q)-6-8*(2+2*Z.of_nat q)) with (46+16*Z.of_nat q) by lia.
 change (4*Z.of_nat 17-6-8*Z.of_nat (4-2)) with 46.
 change (Z.of_nat (4-2)) with 2. change lam2 with (1021^2*2^16).
 rewrite (Z.pow_mul_l (1021^2) (2^16)), !Z.pow_add_r by lia.
 rewrite (Z.pow_mul_r 1021 2),(Z.pow_mul_r 2 16) by lia. ring.
Qed.
Lemma gates_exactL k q :
 (7<=k)%nat -> (lin3h05_origin.first_dateO true k<=q+2)%nat ->
 (gates k (17+8*(q+2)) (2+2*(q+2)) <-> turnsOKL k q=true).
Proof.
 intros K L.
 rewrite (gates_test k _ _ ltac:(lia) (lin3h05_origin.current_rangeO true k _ L)).
 change (lin3h05_origin.indexO true (q+2)) with (17+8*(q+2))%nat.
 change (lin3h05_origin.countO true (q+2)) with (2+2*(q+2))%nat.
 unfold turnsOKL,chargeL,measuredL. rewrite Z.ltb_lt,meter_formulaL. reflexivity.
Qed.
Lemma charge_stepL k q : 0<Yq k 17 4 -> chargeL k (S q)=lam2*chargeL k q.
Proof.
 intros _. unfold chargeL,measuredL. replace (Z.of_nat (S q+2)) with (Z.succ (Z.of_nat (q+2))) by lia.
 rewrite Z.pow_succ_r by lia. ring.
Qed.
Lemma charge_posL k q : 0<Yq k 17 4 -> 0<chargeL k q.
Proof.
 intro Y. unfold chargeL,measuredL.
 assert (0<lam2^Z.of_nat (q+2)) by (apply Z.pow_pos_nonneg;unfold lam2;lia). nia.
Qed.
Lemma charge_monoL k i j : 0<Yq k 17 4 -> (i<=j)%nat -> chargeL k i<=chargeL k j.
Proof.
 intros Y L. induction L as [|j L IH];[lia|].
 rewrite charge_stepL by exact Y. pose proof (charge_posL k j Y). unfold lam2. nia.
Qed.
Local Opaque Z.pow Yq.
Local Transparent Z.pow Yq.
Local Transparent pK.
Lemma count_gen (o:bool) n Q : (8*Q+45<=kL (S n))%nat -> (2*lin3h05_origin.pairsO o (S Q)<=cntA (S n) o)%nat.
Proof.
 intro H. unfold lin3h05_origin.pairsO. Local Transparent cntA. unfold cntA. Local Opaque cntA.
 destruct o;cbn [origin];destruct (Nat.even (S n));lia.
Qed.
Local Opaque pK.
Local Transparent pK.
Definition lastTurnL k := lin3e653_find.boundary_at (turnsOKL k) (P0K k).
