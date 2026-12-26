From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d16_seeds lin3e23_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e56_k3 lin3e67_step lin3e70_step lin3e70_real lin3e71_step lin3e72_run.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition LCIE_prem : Prop := forall m l, S (lp l) = pk (S m) -> cstOK (lp l) (lc l) = true -> LCIE l = true.
Theorem stepE_one m0 l : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> LCIE l = true -> RealL (S m0) (nextE (S m0) l).
Proof.
  intros Hm He HR HI. pose proof HR as (HS & HN & HL & HNA).
  exact (stepE_realR m0 (WE m0) l HR (runE_all m0 l Hm He HN HL HNA) HI).
Qed.
Theorem stepE_all : LCIE_prem -> forall m0 l, (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> RealL (S m0) (nextE (S m0) l).
Proof.
  intros HP m0 l Hm He HR. pose proof HR as (HS & HN & HL & HNA).
  apply (stepE_one m0 l Hm He HR). destruct HN as (_ & _ & _ & HC). destruct HL as (Ep & _). exact (HP m0 l Ep HC).
Qed.
Fixpoint seqL (n : nat) : Lv :=
  match n with
  | O => lv3
  | S n' => if Nat.even n' then nextO (S (S n')) (seqL n') else nextE (S (S n')) (seqL n')
  end.
Theorem memo_seq : LCIE_prem -> forall n, RealL (S n) (seqL n).
Proof.
  intros HP n. induction n as [|n IH]; [exact real3|].
  cbn [seqL]. destruct (Nat.even n) eqn:Ev.
  - apply stepO_inv; [lia | rewrite Nat.odd_succ; exact Ev | exact IH].
  - assert (Hn : (1 <= n)%nat) by (destruct n; [discriminate | lia]).
    apply (stepE_all HP); [lia | | exact IH]. rewrite Nat.even_succ. unfold Nat.odd. rewrite Ev. reflexivity.
Qed.
