From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e227_relay lin3e259_index lin3e27_geo lin3e38_k2 lin3e92_inv lin3e504_hist lin3e525_plan lin3e546_order lin3e546_gate lin3e550_scale lin3h14_line lin3h15_e504_hist lin3h15_e525_plan lin3h17_e546_gate.
Local Open Scope Z_scope.
Lemma due_line ka Q : @lin3h15_e504_hist.due true ka Q=balanceAt ka (17+8*Q) (2+2*Q).
Proof. rewrite (@lin3h15_e525_plan.amount_at true ka Q). reflexivity. Qed.
Lemma limit_aux (m Q:nat) (V0 V1 M:Z) :
 0<=V0 -> V0=16336*V1 ->
 muL lam2^Z.of_nat m*(lam2^Z.of_nat Q*V0)<=lam2^Z.of_nat m*M ->
 muL lam2^Z.of_nat m*(lam2^Z.of_nat Q*V1)<=lam2^Z.of_nat m*M.
Proof.
 intros P E H. subst V0.
 assert (L:1<=lam2) by (unfold lam2;lia).
 assert (U:0<=muL lam2) by (unfold muL;lia).
 pose proof (Z.pow_nonneg _ (Z.of_nat m) U) as A. pose proof (Z.pow_nonneg _ (Z.of_nat Q) (Z.le_trans 0 1 _ Z.le_0_1 L)) as B.
 revert H A B. generalize (lam2^Z.of_nat m*M). generalize (muL lam2^Z.of_nat m). generalize (lam2^Z.of_nat Q).
 clear - P. intros c b a H A B.
 assert (T:0<=(b*c)*V1) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;assumption|lia]).
 replace (b*(c*(16336*V1))) with (16336*((b*c)*V1)) in H by ring.
 replace (b*(c*V1)) with ((b*c)*V1) by ring. lia.
Qed.
Lemma seed_scale ka : (6<=ka)%nat ->
 vL lam2 (kap2K ka) (lin3e504_hist.due ka 0)=16336*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0).
Proof.
 intro K. rewrite (due_line ka 0),lin3e525_plan.amount_at.
 replace (20+8*0)%nat with (17+3)%nat by reflexivity. replace (3+2*0)%nat with (S 2) by reflexivity.
 replace (17+8*0)%nat with 17%nat by reflexivity. replace (2+2*0)%nat with 2%nat by reflexivity.
 apply shift_mass;[lia|unfold expOK;lia].
Qed.
Theorem origin_limit ka Q :
 (6<=ka)%nat -> lin3e546_gate.rootLimit ka Q -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof.
 intros K H.
 exact (limit_aux (markerAt 2 Q) Q _ _ _ (proj2 (lin3e546_order.due_floor ka 0 K)) (seed_scale ka K) H).
Qed.
Theorem origin_small ka Q : (6<=ka)%nat -> (Q<=811)%nat -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. intros K U. exact (origin_limit ka Q K (safe_small ka Q K U)). Qed.
