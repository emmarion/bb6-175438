From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3b2_sim lin3d1_sim6 lin3d1_level2 lin3d38_level0 lin3s2_level0.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
Definition AXcap : N := 2 ^ 100.
Definition AXloc : list run := preA ++ normM ((S0, gD + 4)%N :: rle_cells Dw).
Definition AXin : rcfg := (C, LL0, S1, AXloc ++ [(S0, AXcap)]).
Definition AXK : positive := 11970.
Definition AXout : rcfg := Eval vm_compute in fst (sim6 AXK AXin).
Lemma AXout_eq : fst (sim6 AXK AXin) = AXout.
Proof. vm_compute. reflexivity. Qed.
Theorem AX_frame r : exists t, denoteF AXin r -[tm]->> t / denoteF AXout r.
Proof.
  destruct (sim6 AXK AXin) as [c' n] eqn:E.
  pose proof AXout_eq as H. rewrite E in H. cbn [fst] in H. subst c'.
  destruct (sim6_sound AXK AXin AXout n E r) as (t & _ & Ht). exists t. exact Ht.
Qed.
Definition AXq := let '(q, _, _, _) := AXout in q.
Definition AXL := let '(_, l, _, _) := AXout in l.
Definition AXs := let '(_, _, s, _) := AXout in s.
Definition AXR := let '(_, _, _, r) := AXout in r.
Lemma AXout_split : AXout = (AXq, AXL, AXs, AXR).
Proof. reflexivity. Qed.
Lemma ntn_sub a b : (a <= b)%N -> N.to_nat a + N.to_nat (b - a) = N.to_nat b.
Proof. intro H. lia. Qed.
Definition try_AX (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    if runs_eqb LL LL0 then
    match strip AXloc RR with
    | Some ((S0, G) :: Rr) =>
      if (AXcap <=? G)%N then Some ((AXq, AXL, AXs, AXR ++ pushm S0 (G - AXcap) Rr), 0%N)
      else None
    | _ => None
    end
    else None
  | _ => None
  end.
Lemma AX_frame2 r : exists t, denoteF AXin r -[tm]->> t / denoteF (AXq, AXL, AXs, AXR) r.
Proof. rewrite <- AXout_split. apply AX_frame. Qed.
Lemma frame_apply (L0 Lc : list run) (cap : N) (q' : Q) (L' : list run) (s' : Sym) (R' : list run) G Rr :
  (forall r, exists t, denoteF (C, L0, S1, Lc ++ [(S0, cap)]) r -[tm]->> t / denoteF (q', L', s', R') r) ->
  (cap <= G)%N -> LB (denote (C, L0, S1, Lc ++ (S0, G) :: Rr)) (denote (q', L', s', R' ++ pushm S0 (G - cap) Rr)) 0.
Proof.
  intros HF HG. destruct (HF ([S0]^^(N.to_nat (G - cap)) *> den Rr 0inf)) as (t & H).
  rewrite !denoteF_eq in H. rewrite !denote_eq. exists t. split; [apply Nat.le_0_l|].
  rewrite !den_app, pushm_den. rewrite den_app in H. cbn [den] in H |- *.
  rewrite app_lpow_add, ntn_sub in H by exact HG. exact H.
Qed.
Lemma AX_run G Rr : (AXcap <= G)%N ->
  LB (denote (C, LL0, S1, AXloc ++ (S0, G) :: Rr)) (denote (AXq, AXL, AXs, AXR ++ pushm S0 (G - AXcap) Rr)) 0.
Proof. exact (frame_apply LL0 AXloc AXcap AXq AXL AXs AXR G Rr AX_frame2). Qed.
Theorem try_AX_sound c c' k : try_AX c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_AX]; try discriminate.
  destruct (runs_eqb LL LL0) eqn:EL; [|discriminate]. apply runs_eqb_eq in EL. subst LL.
  destruct (strip AXloc RR) as [[|[[] G] Rr]|] eqn:ES; try discriminate.
  destruct (N.leb_spec AXcap G) as [HG|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply strip_spec in ES. subst RR. exact (AX_run G Rr HG).
Qed.
