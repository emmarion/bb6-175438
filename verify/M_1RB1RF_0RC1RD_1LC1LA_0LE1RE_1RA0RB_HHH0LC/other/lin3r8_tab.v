From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3r2_halt lin3r6_eqb lin3r8_sym lin3r8_cont.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Lemma item8_eqb_true x y : item8_eqb x y = true -> x = y.
Proof.
  destruct x, y; cbn [item8_eqb]; try discriminate; intro H;
    repeat match goal with
           | H : _ && _ = true |- _ => apply andb_prop in H as [? ?]
           | H : sym_eqb _ _ = true |- _ => apply sym_eqb_true in H
           | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
           | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
           end; subst; reflexivity.
Qed.
Fixpoint items8_eqb (I J : list item8) : bool :=
  match I, J with
  | [], [] => true
  | x :: I', y :: J' => item8_eqb x y && items8_eqb I' J'
  | _, _ => false
  end.
Lemma items8_eqb_true I : forall J, items8_eqb I J = true -> I = J.
Proof.
  induction I as [|x I IH]; intros [|y J] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. rewrite (item8_eqb_true _ _ H1), (IH _ H2). reflexivity.
Qed.
Definition sc8_eqb (c d : sc8) : bool :=
  let '(q, L1, R1) := c in let '(q', L2, R2) := d in q_eqb q q' && items8_eqb L1 L2 && items8_eqb R1 R2.
Lemma sc8_eqb_true c d : sc8_eqb c d = true -> c = d.
Proof.
  destruct c as [[q L1] R1], d as [[q' L2] R2]. cbn [sc8_eqb]. intro H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  rewrite (q_eqb_true _ _ H1), (items8_eqb_true _ _ H2), (items8_eqb_true _ _ H3). reflexivity.
Qed.
Record cls := mkC { cW : nat; cW2 : nat; cN : nat; cT : sc8; cB : bnds8; cP : list phase8; cO : sc8; cK : N; cS : nat }.
Definition clsOK (x : cls) : bool :=
  match exec8_4 (cB x) (cP x) (cT x) with
  | Some (o, k) => sc8_eqb o (cO x) && N.eqb k (cK x)
  | None => false
  end.
Definition tabOK (tab : list cls) : bool := forallb clsOK tab.
Lemma clsOK_run x : clsOK x = true -> exec8_4 (cB x) (cP x) (cT x) = Some (cO x, cK x).
Proof.
  unfold clsOK. destruct (exec8_4 (cB x) (cP x) (cT x)) as [[o k]|]; [|discriminate].
  intro H. apply andb_prop in H as [H1 H2]. rewrite (sc8_eqb_true _ _ H1), (proj1 (N.eqb_eq _ _) H2). reflexivity.
Qed.
Theorem tab_sound tab x : tabOK tab = true -> In x tab -> forall e l r, wf8 (cB x) e ->
  exists t, (N.to_nat (cK x) <= t) /\ sem8 e (cT x) l r -[tm]->> t / sem8 e (cO x) l r /\
    forall i ci, i <= t -> sem8 e (cT x) l r -[tm]->> i / ci -> ~ Dpat ci.
Proof.
  intros Ht Hin e l r Hw. unfold tabOK in Ht. rewrite forallb_forall in Ht.
  exact (exec8_4_sound _ _ _ _ _ _ l r Hw (clsOK_run x (Ht x Hin))).
Qed.
