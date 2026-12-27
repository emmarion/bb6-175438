(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim d27_to_e65_tail e16_to_e16_chk e17_to_e19_step
 r13_to_r13_tlaw r13_to_s11_train s9_to_s10_phi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s11_chain.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s7_child lin3s8_bor lin3s8_chain lin3r13_train lin3s10_lm
 lin3s11_tape lin3s11_frame lin3s11_train.
Definition len4 (R : list run) : bool := match R with _ :: _ :: _ :: _ :: _ => true | _ => false end.
Lemma chF_app P f R inc f2 R2 X : len4 R = true -> chF P f R = Some (inc, f2, R2) -> chF P f (R ++ X) = Some (inc, f2, R2 ++ X).
Proof.
  destruct f as [[[[LP xm] rho] Dv] b]. unfold chF.
  destruct R as [|[[] G] [|[[] m] [|[[] h] [|r R']]]]; cbn [len4]; try discriminate.
  intros _. cbn [app]. destruct ((m =? 6)%N && (8 <? h)%N)%bool; [|discriminate].
  destruct (fastStep8 P rho Dv b G) as [[[k1 rho2] D2]|]; [|discriminate].
  intro H. injection H as <- <- <-. f_equal. f_equal. rewrite <- (pushn_app _ _ (r :: R') X) by congruence. reflexivity.
Qed.
Lemma chO_app F f R inc F2 s2 f2 R2 X : len4 R = true -> chO F f R = Some (inc, F2, s2, f2, R2) ->
  chO F f (R ++ X) = Some (inc, F2, s2, f2, R2 ++ X).
Proof.
  intro HL. destruct F as [P []|P []|P|P]; destruct f as [f0|]; cbn [chO]; try discriminate.
  - destruct (chF P f0 R) as [[[i3 f3] R3]|] eqn:E; [|discriminate].
    rewrite (chF_app _ _ _ _ _ _ X HL E). destruct f3 as [[[[a b] c] d] e]. intro H. injection H as <- <- <- <- <-. reflexivity.
  - destruct (chF P f0 R) as [[[i3 f3] R3]|] eqn:E; [|discriminate].
    rewrite (chF_app _ _ _ _ _ _ X HL E). destruct f3 as [[[[a b] c] d] e]. intro H. injection H as <- <- <- <- <-. reflexivity.
Qed.
Definition sst : Type := (fam * N * option fstate * N * list run * list titem * nat)%type.
Definition runR (l0 : side) (F : fam) (s n : N) (R : list run) (Z : list titem) :=
  cfgR l0 (N.to_nat n) (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den (R ++ matI Z) 0inf).
End lin3s11_chain.

Module lin3r17_abs.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s7_child lin3s8_absorb lin3r13_tlaw lin3r13_train
 lin3r14_win lin3r14_train lin3r14_mf lin3s10_lm lin3s10_core lin3s11_tape lin3s11_frame lin3s11_train lin3s11_chain.
Definition trainStepA (F : fam) (a : fstate) (p0 k : nat) : option (N * fam * N * fstate) :=
  let '(LP, xm, rho, Dv, b) := a in
  if (isAbsFam F && Nat.leb 2 (fsP F) && isDp b && trainChkN (fsP F) (3 * rho - Dv) Dv pDp (S p0) (S k))%bool then
    let '(rho', Dv') := regStateF (fsP F) rho Dv pDp (S p0) (S k) in
    let F' := famSn (S k) F in
    let LP' := lin3e0_fastphi.LpF (fsP F + S k) in
    Some ((gS2C (S p0) (S k) + Dv - Dv' - bD pDp)%N, F', (vOf F' xm LP' rho' - 1)%N, (LP', xm, rho', Dv', pDp))
  else None.
Lemma isDp_eq b : isDp b = true -> b = pDp.
Proof. destruct b; cbn; congruence. Qed.
Theorem trainStepA_abRun F s a p0 k h R'' inc F' s' a' : AInv F s a ->
  trainStepA F a p0 k = Some (inc, F', s', a') -> (4 <= h)%N ->
  (k <= p0)%nat /\
  abRun F s a (regRunsA (S p0) (S k) ++ (S0, h) :: R'') (S k) = Some (inc, F', s', a', pushn S0 (h - 4) R'', regGaps (S p0) (S k)).
Proof.
  destruct a as [[[[LP xm] rho] Dv] bb]. intros HA H Hh. unfold trainStepA in H.
  destruct (isAbsFam F && Nat.leb 2 (fsP F) && isDp bb && trainChkN (fsP F) (3 * rho - Dv) Dv pDp (S p0) (S k))%bool eqn:Ec;
    [|discriminate].
  apply andb_prop in Ec as [Ec Ek]. apply andb_prop in Ec as [Ec Eb]. apply andb_prop in Ec as [HF HP].
  apply Nat.leb_le in HP. apply isDp_eq in Eb. subst bb. rewrite trainChkN_eq in Ek.
  destruct HA as (P & HPT & _ & HL & _ & _ & HI).
  assert (EP : fsP F = P) by (destruct (famPT_spec _ _ HPT) as [->| ->]; reflexivity).
  rewrite EP in *.
  destruct (trainChk_sound _ _ _ _ _ _ HI Ek) as (Hm & kk & rho' & Dv' & Hr).
  destruct (regState_ok P rho Dv pDp (S p0) (S k) kk rho' Dv' HI ltac:(lia) ltac:(lia) Hr) as [ES Ekk].
  rewrite regStateF_eq, ES in H. injection H as <- <- <- <-.
  split; [lia|].
  assert (HF' : isAbsFam F = true) by exact HF.
  rewrite (abRun_reg (S k) (S p0) F s _ _ LP xm rho Dv h R'' kk rho' Dv' eq_refl eq_refl HF'
             ltac:(rewrite EP; lia) ltac:(lia) ltac:(rewrite EP; exact Hr) Hh).
  rewrite HL, iter4_LpN, lin3e0_fastphi.LpF_eq. cbn [bD] in Ekk. rewrite <- Ekk. reflexivity.
Qed.
Theorem trainStepA_items p0 M k Z : (k < M)%nat -> (k <= p0)%nat ->
  (4 <= 6 * LpN (p0 - k))%N /\
  (S0, (6 * LpN (S p0) - 4)%N) :: (S1, 6%N) :: matI (TReg p0 M :: Z) =
    regRunsA (S p0) (S k) ++ (S0, (6 * LpN (p0 - k))%N) :: ((S1, 6%N) :: regRuns (Nat.pred (p0 - k)) (M - k - 1) ++ matI Z) /\
  pushn S0 (6 * LpN (p0 - k) - 4) ((S1, 6%N) :: regRuns (Nat.pred (p0 - k)) (M - k - 1) ++ matI Z) =
    [(S0, (6 * LpN (p0 - k) - 4)%N); (S1, 6%N)] ++ matI (TReg (Nat.pred (p0 - k)) (M - k - 1) :: Z).
Proof.
  intros H1 H2. pose proof (LpN_pos' (p0 - k)) as Hl. split; [lia|]. split.
  - cbn [matI]. replace M with (k + (S (M - k - 1)))%nat at 1 by lia.
    rewrite regRuns_add, <- app_assoc, regRuns_C. cbn [regRunsA app regRuns].
    replace (Nat.pred (S p0)) with p0 by reflexivity. reflexivity.
  - unfold pushn. destruct (6 * LpN (p0 - k) - 4)%N eqn:E6; [lia|]. reflexivity.
Qed.
End lin3r17_abs.
