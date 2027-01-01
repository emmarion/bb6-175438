(* A register in front of the head as a record of counter, digits, ending and the tape on both sides, with the jump and the walk back on this record. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From L3 Require machine_rules register_round sweep_round sweep_tape tape_runs tape_walk.
Import sweep_round register_round tape_walk tape_runs machine_rules sweep_tape.
Fixpoint list_nat_eqb (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Nat.eqb x y && list_nat_eqb a' b'
  | _, _ => false
  end.
Lemma list_nat_eqb_eq a b : list_nat_eqb a b = true -> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. subst. f_equal. apply IH. exact H2.
Qed.
Fixpoint parse_go7 (RR : list run) (acc : list nat) {struct RR} : option (list nat * tailT * list run) :=
  match RR with
  | (S0, a) :: R1 =>
    match R1 with
    | (S1, j) :: R2 =>
      if (a <=? dmax)%N then
        let q := (j / 3)%N in let rm := (j mod 3)%N in
        if (q =? 0)%N then
          if (j =? 2)%N then
            (if (a =? 1)%N then Some (rev_append acc [], t011, R2)
             else if (a =? 2)%N then Some (rev_append acc [], t0011, R2) else None)
          else None
        else if (q <=? qmax)%N then
          let acc' := repeat 0%nat (N.to_nat q - 1)%nat ++ N.to_nat a :: acc in
          if (rm =? 0)%N then parse_go7 R2 acc'
          else if (rm =? 1)%N then Some (rev_append acc' [], t1, R2) else Some (rev_append acc' [], t11, R2)
        else None
      else Some (rev_append acc [], tE, RR)
    | _ => Some (rev_append acc [], tE, RR)
    end
  | _ => Some (rev_append acc [], tE, RR)
  end.
Definition parse7 (RR : list run) : option (list nat * tailT) :=
  match RR with
  | (S0, a) :: R1 => if (1 <=? a)%N then
                       match parse_go7 ((S0, a - 1)%N :: R1) [] with
                       | Some (Dg, T, _) => Some (Dg, T) | None => None end
                     else None
  | _ => None
  end.
(* One view of the exposed register for all moves, with or without packed
   continuations.  The cell word is a function of the digits. *)
Record lmv := mkv {
  vn : N; vL0 : list run; vDg : list nat; vT : tailT; vR : list run }.
Definition vX (v : lmv) := enc (vDg v).
Definition mklmv (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (regR (enc Dg) T) RR with
        | Some R' => Some (mkv n L0 Dg T R')
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Definition readV (v : lmv) (l r : side) :=
  cfgR (den (vL0 v) l) (N.to_nat (vn v)) (vX v) (tc (vT v) *> den (vR v) r).
Theorem mklmv_den c v l r : mklmv c = Some v -> denoteAt c l r = readV v l r.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [mklmv]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip _ RR) as [R'|] eqn:E3; [|discriminate].
  intro H. injection H as <-. apply strip_spec in E3. subst RR.
  unfold readV, denoteAt, vX. cbn [vn vL0 vDg vT vR].
  rewrite cfgR_eq, den_app, (left_split_spec _ _ _ E1), regR_den. reflexivity.
Qed.
(* Every register rule leaves both surroundings intact. The terminal
   version knows the right surroundings to be entirely blank. *)
Definition VSound (e : tapeEdge) (f : lmv -> option rcfg) : Prop :=
  forall v d, f v = Some d -> forall l r, readV v l (edgeTail e r) -[tm]->* denoteAt d l (edgeTail e r).
Ltac lmred := cbv beta iota zeta delta [vn vL0 vDg vT vR vX].
(* THE STACK. A register that has gone leaves a mark m on its left: two blocks, 2 and 2 + m. The head turns a mark into m blanks and a marker when it walks back. *)
Definition pushMark (l : side) (m : N) : side := ls l [2; 2 + N.to_nat m]%nat.
Fixpoint pileOn (l : side) (K : list N) : side := match K with [] => l | m :: K' => pushMark (pileOn l K') m end.
Fixpoint returned (K : list N) (r : side) : side := match K with [] => r | m :: K' => returned K' ([S0]^^(N.to_nat m) *> tape_walk.mk6 *> r) end.
(* The ground: the marks at the left end that stay for good. The last one meets the left edge. *)
Definition KA_head : list N := [580281972;539584116;537040500;536881524;536871588]%N.
Definition tB : N := 516174180%N.
Definition KA : list N := KA_head ++ [tB - 2]%N.
Definition pile (K : list N) : side := pileOn (pileOn 0inf KA) K.
Fixpoint stackN (K : list N) : list run :=
  match K with [] => [] | m :: K' => (S0, 1%N) :: (S1, 2%N) :: (S0, 1%N) :: (S1, (2 + m)%N) :: stackN K' end.
Lemma stackN_den K L r : den (stackN K ++ L) r = pileOn (den L r) K.
Proof. induction K as [|m K IH]; [reflexivity|]. cbn [stackN app den pileOn]. rewrite IH, N2Nat.inj_add. reflexivity. Qed.
Fixpoint retV (K : list N) (V : list run) : list run := match K with [] => V | m :: K' => retV K' (pushm S0 m (pushm S1 6 V)) end.
Lemma retV_image K : forall V r, den (retV K V) r = returned K (den V r).
Proof. induction K as [|m K IH]; intros V r; [reflexivity|]. cbn [retV returned]. rewrite IH, !pushm_den. reflexivity. Qed.
(* One block t contributes t - 2 zeros and three ones. *)
Lemma walk_block t l r : 2 <= t -> (C, (ls l [t], S1, S0 >> S0 >> r)) -[tm]->* (C, (l, S1, S0 >> S0 >> [S0]^^(t - 2) *> [S1;S1;S1] *> r)).
Proof.
  intro Ht. replace t with (2 + (t - 2))%nat at 1 by lia. eapply evstep_trans; [exact (st_holer l [] (2 + (t - 2)) [Tp] r)|].
  eapply evstep_trans; [exact (st_turn_end l [] (t - 2) r)|]. unfold CHr. rewrite rs_repP. cbn [rs rc].
  change ([S0;S1;S1;S1] *> [] *> r) with (S0 >> [S1;S1;S1] *> r). rewrite zeros_snoc. apply evstep_refl.
Qed.
Lemma walk_return X l r : 2 <= X -> (C, (ls l [2; X], S1, S0 >> S0 >> r)) -[tm]->* (C, (l, S1, S0 >> S0 >> [S0]^^(X - 2) *> tape_walk.mk6 *> r)).
Proof. intro H. exact (evstep_trans _ _ _ _ (walk_block 2 (ls l [X]) r (le_n _)) (walk_block X l ([S1;S1;S1] *> r) H)). Qed.
Lemma walk_pile K l : forall r, (C, (pileOn l K, S1, S0 >> S0 >> r)) -[tm]->* (C, (l, S1, S0 >> S0 >> returned K r)).
Proof.
  induction K as [|m K IH]; intro r; [apply evstep_refl|]. eapply evstep_trans; [exact (walk_return (2 + N.to_nat m) (pileOn l K) r ltac:(lia))|].
  replace (2 + N.to_nat m - 2) with (N.to_nat m) by lia. exact (IH _).
Qed.
