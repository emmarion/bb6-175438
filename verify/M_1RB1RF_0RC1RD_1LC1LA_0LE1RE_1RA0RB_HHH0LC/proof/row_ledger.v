(* The markers on the tape of a row after each visit, as a list that every visit rewrites. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require mass_growth row_price_bounds row_ascent.

Import mass_growth row_price_bounds.
Local Open Scope Z_scope.
Section Scan.
Variables l k r:Z.
Definition inputAt Q := Nat.iter Q (scG l k) r.
(* The marker j at the date Q was scaled Q-j times and then returned j times. *)
Definition passAt Q j := Nat.iter j (reG l k) (Nat.iter (Q-j) (scG l k) r).
Definition ledger Q m := map (passAt (pred Q)) (seq 0 m).
Lemma marker_zero Q : passAt Q 0=inputAt Q.
Proof. unfold passAt. rewrite Nat.sub_0_r. reflexivity. Qed.
Lemma pass_mass Q j : vL l k (passAt Q j)=muL l^Z.of_nat j*(l^Z.of_nat (Q-j)*vL l k r).
Proof. unfold passAt. rewrite (iter_mass _ _ _ _ (vL_reG l k)),(iter_mass _ _ _ _ (vL_scG l k)). reflexivity. Qed.
Lemma same_marker q j : (j<=q)%nat -> passAt (S q) j=scG l k (passAt q j).
Proof.
 intro J. unfold passAt. rewrite Nat.sub_succ_l by exact J. symmetry.
 apply (Nat.iter_swap_gen _ _ (scG l k)). intro x. unfold scG,reG,muL. ring.
Qed.
Lemma advance_marker q j : (j<=q)%nat -> passAt (S q) (S j)=4*passAt (S q) j-3*passAt q j.
Proof. intro J. change (passAt (S q) (S j)) with (reG l k (passAt q j)). rewrite same_marker by exact J. unfold scG,reG,muL. ring. Qed.
End Scan.
