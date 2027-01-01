(* The residue modulo four of a register's reading, and a state known only up to that residue. *)
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require register_jump register_state.
Import register_jump register_state.
From Coq Require Import List Arith NArith ZArith Bool.
Local Open Scope nat_scope.
Definition rN (h : N) : nat := N.to_nat (h mod 4).
Lemma rN_of g r : rN g = r <-> (Z.of_N g mod 4 = Z.of_nat r)%Z.
Proof. unfold rN. split; intro E; [rewrite <- E, N_nat_Z, N2Z.inj_mod; reflexivity|]. apply Nat2Z.inj. rewrite N_nat_Z, N2Z.inj_mod. exact E. Qed.
Definition skel : Type := (kd * nat * nat * nat)%type.
Definition bokP (bp b : nat) : Prop := (bp < 4 /\ b = bp) \/ (bp = 4 /\ (b = 0 \/ b = 2)) \/ (bp = 5 /\ (b = 1 \/ b = 3)).
Definition fits (s : sst) (K : skel) : Prop :=
  let '(k, Hd, q, Iv) := s in let '(k', hl, q', bp) := K in k = k' /\ length Hd = hl /\ q = q' /\ bokP bp (bres Iv).
Definition flipH (hl : nat) : nat := if Nat.eqb hl 1 then 0 else 1.
Lemma bres_lt Iv : bres Iv < 4.
Proof. unfold bres. lia. Qed.
Lemma par_aux (Iv P : Z) (h : N) : bres Iv = 1 -> (P mod 4 = 0)%Z ->
  bokP (4 + rN h mod 2) (bres ((- Iv + 3 + P) / 2 - Z.of_N h)).
Proof.
  unfold bres, rN. intros H1 H2.
  assert (exists d, (- Iv = 4 * d + 1)%Z) as [d Ed] by (exists ((- Iv) / 4)%Z; lia).
  assert (exists e, (P = 4 * e)%Z) as [e Ee] by (exists (P / 4)%Z; lia).
  replace ((- Iv + 3 + P) / 2)%Z with (2 * d + 2 + 2 * e)%Z by (rewrite Ed, Ee; lia).
  assert (exists a r, (Z.of_N h = 4 * a + r /\ 0 <= r < 4)%Z /\ N.to_nat (h mod 4) = Z.to_nat r) as (a & r & [Ea Hr] & Er).
  { exists (Z.of_N h / 4)%Z, (Z.of_N h mod 4)%Z. split; (clear; lia). }
  rewrite Er, Ea.
  assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3)%Z as R by (clear - Hr; lia).
  destruct (Z.Even_or_Odd (2 * a - d - 1 - e)) as [[k Ek]|[k Ek]];
  match goal with |- bokP _ (Z.to_nat (?X mod 4)) => first [ replace X with (r + k * 4)%Z by (clear - Ek; (first [clear - Ek; lia | clear; lia | lia])) | replace X with (2 + r + k * 4)%Z by (clear - Ek; lia) ] end;
  rewrite Z_mod_plus_full; destruct R as [ -> | [ -> | [ -> | -> ] ] ]; vm_compute; (clear - Hr; lia).
Qed.
Lemma LpN_m4 p : (LpN p mod 4 = 1)%N.
Proof. destruct p as [|p]; [reflexivity|]. cbn [LpN]. lia. Qed.
