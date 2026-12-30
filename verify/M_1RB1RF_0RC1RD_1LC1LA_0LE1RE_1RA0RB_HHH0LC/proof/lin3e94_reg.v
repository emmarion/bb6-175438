From L3 Require Import c4_to_e30_gen e26_to_e34_link e35_to_e702_origin e37_to_e127_toti e83_to_e105_model e89_to_e493_accept e89_to_e701_range.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e18_geo.
Import lin3e35_hcr lin3e83_law lin3e89_tokj lin3e89_climb lin3e92_crossz lin3e18_geo lin3e26_step.
From Coq Require Import Znumtheory Zpow_facts.
Import lin3e32_scal lin3e33_lean lin3e37_lean lin3e92_inv.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Notation rzT := lin3e92_inv.rzC.
Lemma expOK_anti i j j' : (j <= j')%nat -> expOK i j' -> expOK i j.
Proof. unfold expOK. lia. Qed.
Lemma expOK_up i j d : expOK i j -> expOK (i + d) j.
Proof. unfold expOK. lia. Qed.
Lemma expOK_22 i j : expOK i j -> expOK (i + 2) (S j).
Proof. unfold expOK. lia. Qed.
Lemma rzT_S ka i n : rzT ka i (S n) = rzT ka i n ++ [remT ka i (n + 2)].
Proof. unfold rzT. rewrite seq_S, map_app. cbn [map]. replace (2 + n)%nat with (n + 2)%nat by lia. reflexivity. Qed.
Lemma rzT_last ka i n : (1 <= n)%nat -> last (rzT ka i n) 0 = remT ka i (n + 1).
Proof.
  intro Hn. destruct n as [|n]; [lia|]. rewrite rzT_S, last_last. f_equal. lia.
Qed.
Lemma rzT_len ka i n : length (rzT ka i n) = n.
Proof. unfold rzT. rewrite length_map, length_seq. reflexivity. Qed.
Section A.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation cr := (crK ka).
Notation K := (KKv ka).
Lemma remT_f i j : (2 <= j)%nat -> expOK i j -> 256 * remT ka i j + cr = remT ka (i + 2) j.
Proof.
  intros Hj He. pose proof (vv_tok ka Hk i j Hj He) as V1.
  pose proof (vv_tok ka Hk (i + 2) j Hj (expOK_up i j 2 He)) as V2.
  rewrite (lin3e105_model.Yq_shift ka i j He) in V2. unfold vv in *. lia.
Qed.
Lemma remT_re i j : (2 <= j)%nat -> expOK i j -> reOf cr (remT ka i j) = remT ka (i + 2) (S j).
Proof.
  intros Hj He. symmetry. apply reOf_spec.
  rewrite (vv_tok ka Hk i j Hj He), (vv_tok ka Hk (i + 2) (S j) ltac:(lia) (expOK_22 i j He)), (Yq_next ka Hk i j Hj He). ring.
Qed.
Lemma rzT_f i n : (1 <= n)%nat -> expOK i (n + 1) -> map (raiseR cr) (rzT ka i n) = rzT ka (i + 2) n.
Proof.
  intros Hn He. unfold rzT. rewrite map_map. apply map_ext_in. intros j Hj. apply in_seq in Hj.
  apply remT_f; [lia|]. apply (expOK_anti i j (n + 1)); [lia|exact He].
Qed.
Lemma nx_grow i n : (1 <= n)%nat -> expOK i (n + 1) ->
  map (raiseR cr) (rzT ka i n) ++ [reOf cr (last (rzT ka i n) 0)] = rzT ka (i + 2) (n + 1).
Proof.
  intros Hn He. rewrite (rzT_f i n Hn He), (rzT_last ka i n Hn), (remT_re i (n + 1) ltac:(lia) He).
  replace (n + 1)%nat with (S n) by lia. rewrite rzT_S. do 3 f_equal. lia.
Qed.
Lemma T4_C i n : (1 <= n)%nat -> expOK i (n + 1) -> T4 cr (remT ka i (n + 1)) = remT ka (i + 8) (n + 3).
Proof.
  intros Hn He. unfold T4.
  rewrite (remT_re i (n + 1) ltac:(lia) He).
  rewrite (remT_f (i + 2) (S (n + 1)) ltac:(lia) ltac:(unfold expOK in *; lia)).
  rewrite (remT_re (i + 2 + 2) (S (n + 1)) ltac:(lia) ltac:(unfold expOK in *; lia)).
  rewrite (remT_f (i + 2 + 2 + 2) (S (S (n + 1))) ltac:(lia) ltac:(unfold expOK in *; lia)).
  f_equal; lia.
Qed.
End A.
