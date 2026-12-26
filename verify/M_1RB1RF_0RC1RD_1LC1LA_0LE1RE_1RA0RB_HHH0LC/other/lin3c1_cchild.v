From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_child.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Lemma divmod4_shift T e : ((T / 2 ^ e) mod 4 = N.land (N.shiftr T e) 3)%N.
Proof.
  rewrite N.shiftr_div_pow2. change 3%N with (N.ones 2). rewrite N.land_ones. reflexivity.
Qed.
Fixpoint borrowC2 (T e : N) (fuel : nat) : option nat :=
  match fuel with
  | O => None
  | S f => let d := N.land (N.shiftr T e) 3 in
           if (d =? 0)%N then option_map S (borrowC2 T (e + 2) f) else if (d =? 2)%N then Some O else None
  end.
Lemma borrowC2_eq fuel : forall T e, borrowC2 T e fuel = borrowC T (2 ^ e) fuel.
Proof.
  induction fuel as [|f IH]; intros T e; [reflexivity|]. cbn [borrowC2 borrowC].
  rewrite divmod4_shift. replace (4 * 2 ^ e)%N with (2 ^ (e + 2))%N
    by (rewrite N.pow_add_r; change (2 ^ 2)%N with 4%N; lia).
  rewrite IH. reflexivity.
Qed.
Definition patOK3 (T e : N) : bool :=
  let t := N.land (N.shiftr T e) 3 in
  if ((t =? 2) || (t =? 3))%N%bool then true
  else if (t <=? 1)%N then match borrowC2 T (e + 2) 64 with Some _ => true | None => false end
  else false.
Lemma patOK3_eq T e : patOK3 T e = patOK T (2 ^ e).
Proof.
  unfold patOK3, patOK. rewrite divmod4_shift.
  replace (4 * 2 ^ e)%N with (2 ^ (e + 2))%N by (rewrite N.pow_add_r; change (2 ^ 2)%N with 4%N; lia).
  rewrite borrowC2_eq. reflexivity.
Qed.
Lemma isP4_pow G Lj : isP4 G = Some Lj -> (3 * Lj + 1 = 2 ^ N.log2 (3 * Lj + 1))%N.
Proof.
  unfold isP4. intro H.
  destruct ((G =? 6 * (G / 6))%N && N.even (N.log2 (3 * (G / 6) + 1)) && (4 <=? N.log2 (3 * (G / 6) + 1))%N &&
            (3 * (G / 6) + 1 =? 2 ^ N.log2 (3 * (G / 6) + 1))%N)%bool eqn:E; [|discriminate].
  injection H as <-. apply andb_prop in E as [_ E]. apply N.eqb_eq in E. exact E.
Qed.
