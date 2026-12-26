From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Definition s0N (P : nat) : N := (2 * LpN P - 2)%N.
Lemma s0N_eq P : s0N P = N.of_nat (2 * Lp P - 2).
Proof. unfold s0N. rewrite LpN_eq. pose proof (Lp_pos P). lia. Qed.
Lemma phiON_eq P s : phiON P (N.of_nat s) = phiO P s.
Proof. exact (f_equal fst (phiFN_eq (FO P tE) s)). Qed.
Definition wfold (K : list nat) (W : list rt) : list rt := fold_left (fun W t => wstep t W) K W.
Lemma tl0_app X W' : X <> [] -> tl0 (X ++ W') = tl0 X ++ W'.
Proof. destruct X as [|[] X]; [congruence| | |]; reflexivity. Qed.
Lemma wfold_app K : forall X W', X <> [] -> wfold K (X ++ W') = wfold K X ++ W'.
Proof.
  induction K as [|t K IH]; intros X W' HX; [reflexivity|]. cbn [wfold fold_left].
  change (fold_left (fun W t => wstep t W) K (wstep t (X ++ W'))) with (wfold K (wstep t (X ++ W'))).
  change (fold_left (fun W t => wstep t W) K (wstep t X)) with (wfold K (wstep t X)).
  unfold wstep. rewrite tl0_app by exact HX. rewrite app_comm_cons, app_assoc. apply IH.
  intro E. apply app_eq_nil in E as [_ E]. discriminate.
Qed.
Lemma forallb_le2 L : forallb (Nat.leb 2) L = true -> Forall (le 2) L.
Proof.
  intro H. apply Forall_forall. intros x Hx. apply (proj1 (forallb_forall _ _) H x) in Hx. apply Nat.leb_le. exact Hx.
Qed.
