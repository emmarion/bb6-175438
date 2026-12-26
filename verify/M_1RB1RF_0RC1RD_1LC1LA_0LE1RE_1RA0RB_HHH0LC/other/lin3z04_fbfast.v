From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s14_fb lin3b2_rle lin3b2_sim lin3b2_walk lin3b2_shift lin3s11_tape lin3s14_rmac2 lin3s11_frame.
From Coq Require Import List Arith NArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition shiftOKL (c : rcfg) : bool :=
  let '(q, LL, s, RR) := c in
  if rlen 2 RR then
  match first_block s RR with
  | Some (a, b, cc, R2) =>
    if cpStop s a b cc R2 then
    if ((64 <? a) || (64 <? cc))%N then false else
    match cells_of s a ++ cells_of b cc with
    | [] => true
    | u0 :: urest =>
      match strip (rle_cells (urest ++ wpow (cells_of s a ++ cells_of b cc) (count_pairs s a b cc R2))) RR with
      | Some R'' => hasNZ R''
      | None => rlen (length (rle_cells (urest ++ wpow (cells_of s a ++ cells_of b cc) (count_pairs s a b cc R2)))) RR
      end
    end
    else false
  | None => true
  end else false.
Lemma shiftOKL_ok c : shiftOKL c = true -> shiftOK c = true.
Proof.
  destruct c as [[[q LL] s] RR]. unfold shiftOKL, shiftOK. destruct (rlen 2 RR); [|discriminate].
  destruct (first_block s RR) as [[[[a b] cc] R2]|]; [|reflexivity]. destruct (cpStop s a b cc R2); [|discriminate].
  destruct (_ || _)%bool; [discriminate|]. exact (fun H => H).
Qed.
Definition fbC0L (c : rcfg) : option (rcfg * N) :=
  let '(_, _, _, RR) := c in
  if (rlen 2 RR && hasNZ RR)%bool then
    match walk_move c with
    | Some r => Some r
    | None => if is_wc c then macro c else
              match (if shiftOKL c then shift c else None) with Some r => Some r | None => macro c end
    end
  else None.
Theorem fbC0L_sound c c' k X : fbC0L c = Some (c', k) -> LB (denote (appR c X)) (denote (appR c' X)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold fbC0L.
  destruct (rlen 2 RR && hasNZ RR)%bool eqn:HR; [|discriminate]. apply andb_prop in HR as [HR1 HR2].
  assert (HM : macro (q, LL, s, RR) = Some (c', k) -> LB (denote (appR (q, LL, s, RR) X)) (denote (appR c' X)) k).
  { intro E. exists (N.to_nat k). split; [lia|]. apply macro_sound. cbn [appR].
    rewrite (macro_appR q LL s RR X HR2), E. reflexivity. }
  destruct (walk_move (q, LL, s, RR)) as [[c1 k1]|] eqn:EW.
  - intro H. injection H as <- <-. apply walk_move_sound. cbn [appR].
    rewrite (walk_move_appR q LL s RR X HR1), EW. reflexivity.
  - destruct (is_wc (q, LL, s, RR)); [exact HM|].
    destruct (shiftOKL (q, LL, s, RR)) eqn:HS; [|exact HM]. apply shiftOKL_ok in HS.
    destruct (shift (q, LL, s, RR)) as [[c1 k1]|] eqn:ES; [|exact HM].
    intro H. injection H as <- <-. exists (N.to_nat k1). split; [lia|]. apply shift_sound. cbn [appR].
    rewrite (shift_appR q LL s RR X HS), ES. reflexivity.
Qed.
Definition fbL : smac := fun sc => let '(c, Z) := sc in match fbC0L c with Some (c', k) => Some ((c', Z), k) | None => None end.
Theorem fbL_sound : SMSound fbL.
Proof.
  intros [c Z] [c' Z'] k. cbn [fbL]. destruct (fbC0L c) as [[c1 k1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <-. exact (fbC0L_sound _ _ _ _ E).
Qed.
