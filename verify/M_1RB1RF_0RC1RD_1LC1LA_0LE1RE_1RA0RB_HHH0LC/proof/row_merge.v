(* A register passes one marker, or merges at the last one. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require machine_rules price_register register_cost register_jump row_ascent row_gaps sweep_tape train_left visit_landing.
From L3 Require Import row_visit.
Import ListNotations.
Import visit_landing machine_rules sweep_tape register_jump register_cost price_register row_gaps row_visit row_ascent.
(* It lands on the marker, and the marker takes the gap of this price. *)
Lemma pass {P r g A} : (2 <= P)%nat -> Lands P r -> (6 * LpN P <= g)%N ->
  passesTo P r (trailR [g] A) [Z.to_N (KR P + 4 - 3 * r)] P (gz g + 4 * r - KR P) A.
Proof.
  intros HP L Big. apply passes_one. intros X l c B. destruct (meet (H := g) HP L Big B) as (C & M & Run).
  pose proof (contact_brings (P := P) (ls l (btoks [X])) A M) as D. pose proof (brings_two D). exists (C (ls l (btoks [X])) A). split; [exact Run|].
  replace (Z.to_N (KR P + 4 - 3 * r) + 2)%N with (Z.to_N (KR P + 6 - 3 * r)) by lia. exact D.
Qed.
(* THE WALK OVER A ROW. The markers hold the gaps of the old prices a, and the register comes with the new price b j to the marker j. Each price is four
   times the one before less three times the old price there. The register passes m markers if the old prices are at most AP, which leaves the gap of
   six words that a landing needs, and if the new prices land. No table, no window and no residue enters. *)
Definition walked P (a b : nat -> Z) j m := forall i, (j <= i < j + m)%nat -> (a i <= AP P /\ Lands P (b i) /\ b (S i) = 4 * b i - 3 * a i)%Z.
Theorem row_passes P a b A : (2 <= P)%nat -> forall m j, walked P a b j m ->
  passesTo P (b j) (trailR (gapsOf P (map a (seq j m))) A) (gapsOf P (map b (seq j m))) P (b (j + m)%nat) A.
Proof.
  intros HP. induction m as [|m IH]; intros j W; [rewrite Nat.add_0_r; apply passes_nil|]. destruct (W j ltac:(lia)) as (Y & L & E).
  assert (KR P = 3 * AP P + 6 * Z.of_N (LpN P) + 26)%Z by reflexivity. rewrite Nat.add_succ_r.
  pose proof (pass (g := Z.to_N (KR P + 4 - 3 * a j)) (A := trailR (gapsOf P (map a (seq (S j) m))) A) HP L ltac:(lia)) as Mark.
  replace (gz _ + 4 * b j - KR P)%Z with (b (S j)) in Mark by (unfold gz; lia). exact (passes_app Mark (IH (S j) (fun i I => W i ltac:(lia)))).
Qed.
(* The merge at the slot marker: the last price x becomes a word behind that marker. *)
Theorem overflow P x C g l Bs R : merges P x C -> (MRof P x<=Z.of_N g-4)%Z ->
 C (ls l (btoks Bs)) (train_left.train train_left.Long P (N.to_nat g) R) -[tm]->+
 walkS l Bs (middleFee P x+2) (WOv (PEof P) *> [S0]^^(N.to_nat (wordGap P g x)) *> R).
Proof.
 intros M H.
 destruct (leaves_walk _ _ _ _ g (wordGap P g x) M) as (Tok & Run).
 { unfold wordGap,MRof,fall_early.spill in *. lia. }
 pose proof (Run l Bs R) as Go. replace (Z.to_N _) with (middleFee P x+2)%N in Go by (unfold middleFee,mergeUnits in *;lia). exact Go.
Qed.
Theorem merge_turn P x g T : (forall X l R c, brings P x X l (trailR [(6*LpN P)%N] R) c -> exists C, c -[tm]->* C (ls l (btoks [X])) R /\ merges P x C) ->
  (MRof P x<=Z.of_N g-4)%Z ->
  turnsTo P x (trailR [(6*LpN P)%N] (tapeA P (Some g) T)) (trailR [middleFee P x] (tapeB P (Some (wordGap P g x)) T)).
Proof.
 intros M Room. apply turn_at. intros X l c C. destruct (M _ _ _ _ C) as (D & Go & Mg).
 exact (evstep_progress_trans _ _ _ _ Go (overflow P x _ g l [X] _ Mg Room)).
Qed.
