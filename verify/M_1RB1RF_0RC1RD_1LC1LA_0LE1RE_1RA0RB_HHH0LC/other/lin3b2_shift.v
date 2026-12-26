From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3b2_sim.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
Fixpoint lsim (fuel : nat) (q : Q) (Lw : list Sym) (s : Sym) (Rw : list Sym) : option (Q * list Sym * nat) :=
  match fuel with
  | O => None
  | S f =>
    match tm (q, s) with
    | None => None
    | Some (s', L, q') =>
        match Lw with
        | [] => None
        | h :: Lw' => match lsim f q' Lw' h (s' :: Rw) with
                      | Some (q2, Fw, k) => Some (q2, Fw, S k) | None => None end
        end
    | Some (s', R, q') =>
        match Rw with
        | [] => Some (q', s' :: Lw, 1%nat)
        | h :: Rw' => match lsim f q' (s' :: Lw) h Rw' with
                      | Some (q2, Fw, k) => Some (q2, Fw, S k) | None => None end
        end
    end
  end.
Lemma lsim_sound fuel : forall q Lw s Rw q' Fw k, lsim fuel q Lw s Rw = Some (q', Fw, k) ->
  forall (l r : side), (q, (Lw *> l, s, Rw *> r)) -[tm]->> k / (q', (Fw *> l, Streams.hd r, Streams.tl r)).
Proof.
  induction fuel as [|f IH]; intros q Lw s Rw q' Fw k H l r; cbn [lsim] in H; [discriminate|].
  destruct (tm (q, s)) as [[[s' []] q1]|] eqn:Ht; [| |discriminate].
  - destruct Lw as [|h Lw']; [discriminate|].
    destruct (lsim f q1 Lw' h (s' :: Rw)) as [[[q2 Fw2] k2]|] eqn:E; [|discriminate].
    injection H as <- <- <-.
    eapply multistep_S; [exact (step_left (l := (h :: Lw') *> l) (r := Rw *> r) Ht)|].
    exact (IH _ _ _ _ _ _ _ E l r).
  - destruct Rw as [|h Rw'].
    + injection H as <- <- <-.
      eapply multistep_S; [exact (step_right (l := Lw *> l) (r := r) Ht)|]. cbn.
      destruct r; apply multistep_0.
    + destruct (lsim f q1 (s' :: Lw) h Rw') as [[[q2 Fw2] k2]|] eqn:E; [|discriminate].
      injection H as <- <- <-.
      eapply multistep_S; [exact (step_right (l := Lw *> l) (r := (h :: Rw') *> r) Ht)|].
      exact (IH _ _ _ _ _ _ _ E l r).
Qed.
Lemma Str_app_hd_tl (x : Sym) (X : list Sym) (r : side) : (x :: X) *> r = x >> (X *> r).
Proof. reflexivity. Qed.
Definition period (q : Q) (p : list Sym) (u0 : Sym) (urest w : list Sym) (k : nat) : Prop :=
  forall l r, (q, (p *> l, u0, urest *> r)) -[tm]->> k / (q, ((p ++ w) *> l, Streams.hd r, Streams.tl r)).
Fixpoint wpow (w : list Sym) (j : nat) : list Sym := match j with O => [] | S j' => w ++ wpow w j' end.
Lemma wpow_snoc w j : wpow w j ++ w = w ++ wpow w j.
Proof. induction j as [|j IH]; cbn [wpow]; [rewrite app_nil_r; reflexivity|]. rewrite <- app_assoc, IH. reflexivity. Qed.
Lemma period_iter q p u0 urest w k : period q p u0 urest w k ->
  forall j l r, (q, (p *> l, u0, urest *> wpow (u0 :: urest) j *> r)) -[tm]->> (k * S j) /
                (q, ((p ++ wpow w (S j)) *> l, Streams.hd r, Streams.tl r)).
Proof.
  intros Hp j. induction j as [|j IH]; intros l r.
  - cbn [wpow app Str_app]. rewrite Nat.mul_1_r, app_nil_r. apply Hp.
  - pose proof (Hp l (wpow (u0 :: urest) (S j) *> r)) as H1.
    assert (EX : wpow (u0 :: urest) (S j) *> r = u0 >> (urest *> wpow (u0 :: urest) j *> r)).
    { cbn [wpow]. rewrite <- app_comm_cons, Str_app_hd_tl, Str_app_assoc. reflexivity. }
    rewrite EX in H1 at 2 3. cbn [Streams.hd Streams.tl] in H1. rewrite Str_app_assoc in H1.
    pose proof (IH (w *> l) r) as H2.
    replace ((p ++ wpow w (S j)) *> w *> l) with ((p ++ wpow w (S (S j))) *> l) in H2
      by (rewrite <- Str_app_assoc, <- app_assoc, wpow_snoc; reflexivity).
    replace (k * S (S j)) with (k + k * S j) by lia.
    eapply multistep_trans; [exact H1|exact H2].
Qed.
Fixpoint takeP (P : nat) (LL : list run) : list Sym * list run :=
  match P with
  | O => ([], LL)
  | S P' => let '(h, LL') := pop LL in let '(c, LL'') := takeP P' LL' in (h :: c, LL'')
  end.
Lemma takeP_spec P : forall LL, den LL 0inf = fst (takeP P LL) *> den (snd (takeP P LL)) 0inf.
Proof.
  induction P as [|P IH]; intro LL; [reflexivity|]. cbn [takeP].
  destruct (pop LL) as [h LL'] eqn:E. destruct (takeP P LL') as [c LL''] eqn:E2. cbn [fst snd].
  rewrite pop_den, E. cbn [fst snd Str_app]. f_equal. rewrite (IH LL'), E2. reflexivity.
Qed.
Fixpoint rep {A} (n : nat) (x : A) : list A := match n with O => [] | S n' => x :: rep n' x end.
Definition cells_of (b : Sym) (n : N) : list Sym := rep (N.to_nat n) b.
Fixpoint count_pairs (b1 : Sym) (n1 : N) (b2 : Sym) (n2 : N) (RR : list run) : nat :=
  match RR with
  | (x1, m1) :: R1 =>
    match R1 with
    | (x2, m2) :: R' =>
        if sym_eqb x1 b1 then if N.eqb m1 n1 then if sym_eqb x2 b2 then if N.eqb m2 n2
        then S (count_pairs b1 n1 b2 n2 R') else O else O else O else O
    | [] => O
    end
  | [] => O
  end.
Definition first_block (s : Sym) (RR : list run) : option (N * Sym * N * list run) :=
  match RR with
  | (b1, n1) :: R1 =>
      if sym_eqb b1 s then
        match R1 with (b2, n2) :: R2 => Some ((n1 + 1)%N, b2, n2, R2) | [] => None end
      else Some (1%N, b1, n1, R1)
  | [] => None
  end.
Definition Pwin : nat := 24.
Definition kmax : nat := 2000.
Definition shift (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  match first_block s RR with
  | Some (a, b, cc, R2) =>
    if sym_eqb b s then None else
    if (64 <? a)%N then None else if (64 <? cc)%N then None else
    let j := count_pairs s a b cc R2 in
    if (j <? 2)%nat then None else
    let U := cells_of s a ++ cells_of b cc in
    match U with
    | [] => None
    | u0 :: urest =>
      if negb (sym_eqb u0 s) then None else
      let '(p, L') := takeP Pwin LL in
      match lsim kmax q p u0 urest with
      | Some (q', Fw, k) =>
        if q_eqb q q' then
          if list_eq_dec eqb_sym (firstn Pwin Fw) p then
            let w := skipn Pwin Fw in
            match strip (rle_cells (urest ++ wpow U j)) RR with
            | Some R'' =>
                let hp := pop R'' in
                Some ((q, rle_cells (p ++ wpow w (S j)) ++ L', fst hp, snd hp), N.of_nat (k * S j))
            | None => None
            end
          else None
        else None
      | None => None
      end
    end
  | None => None
  end.
Theorem shift_sound c c' n : shift c = Some (c', n) -> denote c -[tm]->> N.to_nat n / denote c'.
Proof.
  destruct c as [[[q LL] s] RR]. unfold shift.
  destruct (first_block s RR) as [[[[a b] cc] R2]|]; [|discriminate].
  destruct (sym_eqb b s); [discriminate|].
  destruct (64 <? a)%N; [discriminate|]. destruct (64 <? cc)%N; [discriminate|].
  set (j := count_pairs s a b cc R2).
  destruct (j <? 2)%nat; [discriminate|].
  set (U := cells_of s a ++ cells_of b cc).
  destruct U as [|u0 urest] eqn:EU; [discriminate|].
  destruct (sym_eqb u0 s) eqn:Eu; cbn [negb]; [|discriminate]. apply sym_eqb_true in Eu.
  destruct (takeP Pwin LL) as [p L'] eqn:ET.
  destruct (lsim kmax q p u0 urest) as [[[q' Fw] k]|] eqn:EL; [|discriminate].
  destruct (q_eqb_spec q q') as [<-|]; [|discriminate].
  destruct (list_eq_dec eqb_sym (firstn Pwin Fw) p) as [HF|]; [|discriminate].
  destruct (strip (rle_cells (urest ++ wpow (u0 :: urest) j)) RR) as [R''|] eqn:ES; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply strip_spec in ES.
  assert (HP : period q p u0 urest (skipn Pwin Fw) k).
  { intros l r. pose proof (lsim_sound _ _ _ _ _ _ _ _ EL l r) as H1.
    rewrite <- (firstn_skipn Pwin Fw), HF in H1. exact H1. }
  pose proof (period_iter _ _ _ _ _ _ HP j (den L' 0inf) (den R'' 0inf)) as H2.
  rewrite !denote_eq.
  pose proof (takeP_spec Pwin LL) as HL. rewrite ET in HL. cbn [fst snd] in HL.
  rewrite HL, ES, den_app, rle_cells_den.
  rewrite den_app, rle_cells_den.
  rewrite Nat2N.id.
  rewrite (pop_den R'') in H2. cbn [Streams.hd Streams.tl] in H2.
  rewrite Str_app_assoc, (pop_den R''). subst s. exact H2.
Qed.
Definition is_wc (c : rcfg) : bool :=
  match c with
  | (C, (S1, Npos _) :: _, S1, _) => true
  | (C, (S0, Npos _) :: _, S0, _) => true
  | _ => false
  end.
