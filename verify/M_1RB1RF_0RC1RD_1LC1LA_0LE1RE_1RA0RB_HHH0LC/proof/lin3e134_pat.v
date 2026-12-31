From L3 Require Import e83_to_e105_model.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require lin3e134_tok lin3e94_reg.
Import lin3e134_tok.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cmp_lt K c s p : 0 < K * c -> 0 <= s -> 0 <= p -> (K * (c * 2 ^ s) < 2 ^ p <-> K * c < 2 ^ (p - s)).
Proof.
  intros Hc Hs Hp. assert (H2 : 0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
  destruct (Z.le_gt_cases s p) as [L|G].
  - replace (2 ^ p) with (2 ^ (p - s) * 2 ^ s) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    replace (K * (c * 2 ^ s)) with (K * c * 2 ^ s) by ring. symmetry. apply Z.mul_lt_mono_pos_r. exact H2.
  - rewrite (Z.pow_neg_r 2 (p - s)) by lia.
    assert (X : 2 ^ p < 2 ^ s) by (apply Z.pow_lt_mono_r; lia).
    assert (X2 : 1 * 2 ^ s <= K * c * 2 ^ s) by (apply Z.mul_le_mono_nonneg_r; lia). split; intro H; lia.
Qed.
Section S.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation p := (pK ka).
Notation A := (2 ^ pK ka).
Notation c := (cqK ka).
Definition xiZ (i j : nat) : Z := p + 6 - 4 * Z.of_nat i + 8 * Z.of_nat (j - 2).
Lemma cq_pos : 0 < c. Proof. unfold cqK, uK. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat ka) ltac:(lia) ltac:(lia)). lia. Qed.
Lemma Yq_cs i j : Yq ka i j = 1479 * (c * 1021 ^ Z.of_nat (j - 2) * 2 ^ expZ i j).
Proof. unfold Yq, expZ. rewrite p2_pow. ring. Qed.
Lemma c1021_pos a : 0 < c * 1021 ^ Z.of_nat a.
Proof. pose proof cq_pos. pose proof (Z.pow_pos_nonneg 1021 (Z.of_nat a) ltac:(lia) ltac:(lia)). nia. Qed.
(* Cancel the common power of two once for all three tests. *)
Lemma scaled_lt i j n q : 0 <= expZ i j -> 0<n -> 0<=q ->
  (n * Yq ka i j < 2^(p+q) <-> n*1479*c*1021^Z.of_nat (j-2) < 2^(xiZ i j+q)).
Proof.
  intros He Hn Hq. rewrite Yq_cs. pose proof (c1021_pos (j-2)) as Hc. pose proof (p_big ka Hk).
  rewrite Z.mul_assoc, (cmp_lt (n*1479) (c*1021^Z.of_nat (j-2)) _ (p+q)
    ltac:(apply Z.mul_pos_pos; lia) He ltac:(lia)).
  replace (p+q-expZ i j) with (xiZ i j+q) by (unfold xiZ,expZ;lia).
  rewrite !Z.mul_assoc. reflexivity.
Qed.
Lemma band_small i j : 0 <= expZ i j -> (160 * Yq ka i j < A <-> 236640 * c * 1021 ^ Z.of_nat (j - 2) < 2 ^ xiZ i j).
Proof. intro E. pose proof (scaled_lt i j 160 0 E ltac:(lia) ltac:(lia)) as H. rewrite !Z.add_0_r in H. exact H. Qed.
End S.
