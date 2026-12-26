From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3d1_cycle.
From Coq Require Import List Arith Lia NArith ZArith.
Import ListNotations.
Fixpoint flatR (RR : list run) : list Sym :=
  match RR with [] => [] | (b, k) :: R' => repeat b (N.to_nat k) ++ flatR R' end.
Fixpoint rlenN (RR : list run) : N := match RR with [] => 0%N | (_, k) :: R' => (k + rlenN R')%N end.
Lemma lpow_repeat (b : Sym) k : [b]^^k = repeat b k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat]. rewrite <- IH. reflexivity. Qed.
Lemma den_flat RR : forall r, den RR r = flatR RR *> r.
Proof.
  induction RR as [|[b k] RR IH]; intro r; [reflexivity|].
  cbn [den flatR]. rewrite IH, Str_app_assoc, lpow_repeat. reflexivity.
Qed.
Lemma flatR_len RR : N.of_nat (length (flatR RR)) = rlenN RR.
Proof.
  induction RR as [|[b k] RR IH]; [reflexivity|]. cbn [flatR rlenN].
  rewrite length_app, repeat_length, Nat2N.inj_add, IH, N2Nat.id. reflexivity.
Qed.
Lemma rlen_B : (rlenN RR0B + 484302324 + 48 = rlenN (RR0A ++ RRtr))%N.
Proof. vm_compute. reflexivity. Qed.
