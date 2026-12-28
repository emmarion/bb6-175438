From L3 Require Import b2_to_d1_level2.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma ofdig4_app A d : lin3e0_sim7.ofdig4 (A ++ [d]) = lin3e0_sim7.ofdig4 A + d * 4 ^ N.of_nat (length A).
Proof.
  induction A as [|a A IH]; cbn [app lin3e0_sim7.ofdig4 length]; [cbn; lia|].
  rewrite IH, Nat2N.inj_succ, N.pow_succ_r'. ring.
Qed.
Theorem Tv_ofdig4 w : Tv w = 4 * lin3e0_sim7.ofdig4 (rev (map tdg w)).
Proof.
  induction w as [|x v IH]; [reflexivity|]. cbn [Tv map rev]. rewrite ofdig4_app, IH.
  rewrite length_rev, length_map, pow4_S. ring.
Qed.
Definition rv {A} (l : list A) : list A := rev_append l [].
Lemma rv_eq {A} (l : list A) : rv l = rev l.
Proof. unfold rv. rewrite rev_append_rev, app_nil_r. reflexivity. Qed.
Definition TvF (w : list ps) : N := 4 * lin3e0_sim7.ofdig4 (rv (map tdg w)).
