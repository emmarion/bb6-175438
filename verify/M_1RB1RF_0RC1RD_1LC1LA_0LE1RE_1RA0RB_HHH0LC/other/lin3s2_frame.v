From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3b2_sim lin3d1_sim6 lin3s2_level0.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
Record FEntry := mkF { fq : Q; fL : list run; fs : Sym; fR : list run; fcap : N; fout : rcfg }.
Definition FrameOK (e : FEntry) : Prop :=
  forall r, exists t, denoteF (fq e, fL e, fs e, fR e ++ [(S0, fcap e)]) r -[tm]->> t / denoteF (fout e) r.
Definition Q_eqb (a b : Q) : bool :=
  match a, b with A, A | B, B | C, C | D, D | E, E | F, F => true | _, _ => false end.
Lemma Q_eqb_eq a b : Q_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.
Definition frame_one (e : FEntry) (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  if Q_eqb q (fq e) && sym_eqb s (fs e) && runs_eqb LL (fL e) then
    match strip (fR e) RR with
    | Some ((S0, G) :: Rr) =>
      if (fcap e <=? G)%N then
        let '(q', L', s', R') := fout e in Some ((q', L', s', R' ++ pushm S0 (G - fcap e) Rr), 0%N)
      else None
    | _ => None
    end
  else None.
Lemma ntn_sub' a b : (a <= b)%N -> N.to_nat a + N.to_nat (b - a) = N.to_nat b.
Proof. intro H. lia. Qed.
Lemma frame_apply_gen (q : Q) (L0 Lc : list run) (s : Sym) (cap : N) (q' : Q) (L' : list run) (s' : Sym)
  (R' : list run) G Rr :
  (forall r, exists t, denoteF (q, L0, s, Lc ++ [(S0, cap)]) r -[tm]->> t / denoteF (q', L', s', R') r) ->
  (cap <= G)%N -> LB (denote (q, L0, s, Lc ++ (S0, G) :: Rr)) (denote (q', L', s', R' ++ pushm S0 (G - cap) Rr)) 0.
Proof.
  intros HF HG. destruct (HF ([S0]^^(N.to_nat (G - cap)) *> den Rr 0inf)) as (t & H).
  rewrite !denoteF_eq in H. rewrite !denote_eq. exists t. split; [apply Nat.le_0_l|].
  rewrite !den_app, pushm_den. rewrite den_app in H. cbn [den] in H |- *.
  rewrite app_lpow_add, ntn_sub' in H by exact HG. exact H.
Qed.
Lemma frame_one_sound e c c' k : FrameOK e -> frame_one e c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  intro HF. destruct c as [[[q LL] s] RR]. unfold frame_one.
  destruct (Q_eqb q (fq e) && sym_eqb s (fs e) && runs_eqb LL (fL e)) eqn:E1; [|discriminate].
  apply andb_prop in E1 as [E1 E3]. apply andb_prop in E1 as [E1 E2].
  apply Q_eqb_eq in E1. apply sym_eqb_true in E2. apply runs_eqb_eq in E3. subst q s LL.
  destruct (strip (fR e) RR) as [[|[[] G] Rr]|] eqn:ES; try discriminate.
  destruct (N.leb_spec (fcap e) G) as [HG|]; [|discriminate].
  unfold FrameOK in HF. destruct (fout e) as [[[q' L'] s'] R'] eqn:EO.
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply strip_spec in ES. subst RR.
  destruct e as [fq0 fL0 fs0 fR0 cap0 out0]. cbn in *. subst out0.
  exact (frame_apply_gen fq0 fL0 fR0 fs0 cap0 q' L' s' R' G Rr HF HG).
Qed.
Fixpoint try_frame (tbl : list FEntry) (c : rcfg) : option (rcfg * N) :=
  match tbl with
  | [] => None
  | e :: tbl' => match frame_one e c with Some r => Some r | None => try_frame tbl' c end
  end.
Theorem try_frame_sound tbl c c' k : Forall FrameOK tbl -> try_frame tbl c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  induction tbl as [|e tbl IH]; intros HT; [discriminate|]. inversion HT as [|e0 tbl0 He Ht]; subst.
  cbn [try_frame]. destruct (frame_one e c) as [[c1 k1]|] eqn:E.
  - intro H. apply Some_pair_inj in H. destruct H as [<- <-]. exact (frame_one_sound e c c1 k1 He E).
  - exact (IH Ht).
Qed.
Lemma FrameOK_sim6 e K : fst (sim6 K (fq e, fL e, fs e, fR e ++ [(S0, fcap e)])) = fout e -> FrameOK e.
Proof.
  intros H r. destruct (sim6 K (fq e, fL e, fs e, fR e ++ [(S0, fcap e)])) as [c' n] eqn:E.
  cbn [fst] in H. subst c'. destruct (sim6_sound K _ _ n E r) as (t & _ & Ht). exists t. exact Ht.
Qed.
