(* On the way back every label turns into a gap two cells shorter, and the token from the row above becomes the last gap. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require machine_rules price_register register_jump row_gaps word_cell_count child_behind_parent mass_growth.
From L3 Require Import row_visit register_size.
Import ListNotations.
Import machine_rules row_gaps price_register row_visit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
(* A turn of size P: the register arrives with the amount r and the token X in front of the tape A, and the head comes back to the left end. The token
   has become the first gap, and B stands behind it. This holds in front of every left tape. *)
Definition turnsTo P r A B := forall X l c, brings P r X l A c ->
  c -[tm]->+ ready l ([S0]^^(N.to_nat (X-2)) *> B).
(* A turn of the rows z that leaves everything beyond them as it is. *)
Definition goesUp P r z w := forall R, turnsTo P r (tapeZ P z R) (tapeZ P w R).
(* A walk that starts at the register leaves one gap. *)
Lemma turn_at P r A a R : (forall X l c, brings P r X l A c -> c -[tm]->+ walkS l [X] (a+2) R) -> turnsTo P r A (trailR [a] R).
Proof.
 intros H X l c C. exact (progress_evstep_trans _ _ _ _ (H X l c C) (walk_ready (gs:=[a]) l _ (brings_two C) eq_refl)).
Qed.
Theorem toll_turn P r T : 1<=P -> (0<=r-price_register.tollL P)%Z ->
  turnsTo P r T (trailR [(6*register_jump.LpN P)%N] (tapeA P (Some (Z.to_N (r-price_register.tollL P))) T)).
Proof. intros HP Hg. apply turn_at. intros X l c C. exact (toll_walk P r X l _ c HP Hg C). Qed.
(* A turn behind a passage is a turn in front of it. *)
Lemma passes_turn {P r A gs Q x B D} : passesTo P r A gs Q x B -> turnsTo Q x B D -> turnsTo P r A (trailR gs D).
Proof.
 intros Pass W X l c C. destruct (Pass _ _ _ C) as (Y & Bs & c1 & E & Go & C1).
 exact (evstep_progress_trans _ _ _ _ Go (progress_evstep_trans _ _ _ _ (W _ _ _ C1) (labels_ready _ _ _ _ l _ (brings_two C) E))).
Qed.
Local Open Scope Z_scope.
Definition lst : Type := (list Z * N * option N * option N)%type.
Definition MRof (P : nat) (M : Z) : Z :=
  mergeValue P M + word_cell_count.Tthr (PEof P) + 2.
(* The gaps of a merge, from its price x alone: the gap that its walk returns, and what the word leaves of the gap g behind it. *)
Definition middleFee P x := Z.to_N ((128*p4 P+1)*x+OGc P).
Definition wordGap P (g : N) x := Z.to_N (Z.of_N g-4-MRof P x).
(* A contact at the price a in a bare gap G holds a fee. The next merge, at the price b, saves a word in it. *)
Definition hold P G a := Z.to_N (gz G+4*a-KR P-price_register.tollL P).
Definition save P G a b := wordGap P (hold P G a) b.
(* The fee held in the gap that a merge has returned. *)
Definition train_cost P b c := hold P (middleFee P b) c.
Definition lvOf P (s : lst) : lev := let '(rs, Gx, oa, ob) := s in (gapsOf P rs ++ [Gx], oa, ob).
