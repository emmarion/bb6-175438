From L3 Require Import c4_to_e30_gen e26_to_e34_link e35_to_e702_origin e83_to_e105_model e89_to_e701_range.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import lin3e35_hcr lin3e26_step.
From Coq Require Import Znumtheory Zpow_facts.
Import lin3e33_lean lin3e92_inv.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma expOK_up i j d : expOK i j -> expOK (i + d) j.
Proof. unfold expOK. lia. Qed.
Lemma expOK_22 i j : expOK i j -> expOK (i + 2) (S j).
Proof. unfold expOK. lia. Qed.
Section A.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation cr := (crK ka).
Lemma remT_f i j : expOK i j -> 256 * remT ka i j + cr = remT ka (i + 2) j.
Proof.
  intros He. pose proof (vv_tok ka Hk i j He) as V1.
  pose proof (vv_tok ka Hk (i + 2) j (expOK_up i j 2 He)) as V2.
  rewrite (lin3e105_model.Yq_shift ka i j He) in V2. unfold vv in *. lia.
Qed.
Lemma remT_re i j : (2 <= j)%nat -> expOK i j -> reOf cr (remT ka i j) = remT ka (i + 2) (S j).
Proof.
  intros Hj He. symmetry. apply reOf_spec.
  rewrite (vv_tok ka Hk i j He), (vv_tok ka Hk (i + 2) (S j) (expOK_22 i j He)), (Yq_next ka Hk i j Hj He). ring.
Qed.
Lemma T4_C i n : (1 <= n)%nat -> expOK i (n + 1) -> T4 cr (remT ka i (n + 1)) = remT ka (i + 8) (n + 3).
Proof.
  intros Hn He. unfold T4.
  rewrite (remT_re i (n + 1) ltac:(lia) He).
  rewrite (remT_f (i + 2) (S (n + 1)) ltac:(unfold expOK in *; lia)).
  rewrite (remT_re (i + 2 + 2) (S (n + 1)) ltac:(lia) ltac:(unfold expOK in *; lia)).
  rewrite (remT_f (i + 2 + 2 + 2) (S (S (n + 1))) ltac:(unfold expOK in *; lia)).
  f_equal; lia.
Qed.
End A.
