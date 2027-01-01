(* The word that a register leaves when it stops in a gap: its letters, its length, and the blanks that a register needs to wake it. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List ZArith Lia.
From L3 Require digit_pass fall_free register_cost train_left register_head.
From L3 Require Import register_size.


Module contact_child_words.
Export word_value.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Fixpoint absI (I : Z) (hs : list N) : Z := match hs with [] => I | h :: hs' => absI (4 * I + 4 - Z.of_N h) hs' end.
End contact_child_words.

Module frozen_word.
Import sweep_tape sweep_round register_round digit_pass register_jump word_block contact_child_words train_left register_head.
Export fall_free.
Import machine_rules.
Local Open Scope nat_scope.
(* What a register may have in front of the seven cells of a sleeping word when its head comes to them, and the digit that it makes of this:
   no blank, one blank, or its last digit l and two or three blanks. *)
Definition fronts : list (list sym * nat) :=
  [([], 0); ([S0], 1); ([S1;S1;S0;S0], 4); ([S1;S1;S0;S0;S0], 5); ([S0;S1;S1;S0;S0], 5); ([S0;S1;S1;S0;S0;S0], 6)].
Lemma contact7 P d l K Y r : In (P, d) fronts ->
  CBr l K [] (P *> [S1]^^7 *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls l (d + 2 :: K)) 2) [3] Y r.
Proof.
  intro H. eapply evstep_trans; [|apply st_T1r]. unfold CBr, base. cbn [ls rs rc]. generalize (ls l K) as L, (rs Y r) as R. intros L R.
  repeat (destruct H as [H|H]; [injection H as <- <-; cbn [Nat.add]; es' & L R|]). destruct H.
Qed.
(* One life of a woken object, from the contact until the head is back at its first cell. *)
Definition OneLife (Y : list rt) (far beh : side -> side) (N : nat) : Prop := forall l r,
  CBr (base l 2) [3] Y (far r) -[tm]->* CHr l [] [Tp] ([S0]^^N *> beh r).
(* The word that a stopped register leaves is a register. When it wakes, it takes one round, which costs it and its gap three cells.
   What it does from there on, in front of any object, is its life. *)
Theorem woken v T p e Y U G N (obj beh : side -> side) : let w := atRound p (2 + e) in let w1 := atRound p (3 + e) in
  T = tE \/ T = t1 -> e <= 1 -> 1 <= p -> (rin v [0] w, tin v T w) = (Tp :: T1 :: Y, U) -> 3 + letters w1 <= G + letters w ->
  (forall G', G' + 3 + letters w1 = G + letters w ->
    forall l r, cfgR l 2 (rin v [0] w1) (tc (tin v T w1) *> [S0]^^G' *> obj r) -[tm]->* CHr l [] [Tp] ([S0]^^N *> beh r)) ->
  OneLife Y (fun r => tc U *> [S0]^^G *> obj r) beh N.
Proof.
  intros w w1 HT He Hp E Le Life l r. pose proof (Lp_ge5 p Hp) as L5. destruct (blk_round p (Lp p - (2 + e)) ltac:(lia)) as [R C]. fold w in R, C.
  replace (Lp p - (2 + e) - 1) with (Lp p - (3 + e)) in R by lia. fold w1 in R.
  pose proof (digit_pass.bridgeR (ending v T) [0] w ltac:(repeat constructor) (ending_ok v T w HT (blk_ne _ _ Hp))) as B.
  pose proof (proj1 (itw_law 1 w)) as W. cbn [itw readW cc] in W. rewrite C, R in W.
  destruct (ew_blk p (Lp p - (2 + e)) ltac:(lia)) as [_ V]. destruct (ew_blk p (Lp p - (3 + e)) ltac:(lia)) as [_ V1]. fold w in V. fold w1 in V1.
  unfold cyo, rw in *. destruct (rnd w) as [[w2 c1] o]. cbn [fst snd] in *. subst w2 c1. cbn [addLast] in B. unfold roundR in B.
  rewrite (rin_reg v T), (tin_reg v T [2; 0]) in E.
  assert (X : exists Z, regD (ending v T) [2; 0] w = (2 :: Z, snd (regD (ending v T) [2; 0] w))) by (destruct (ending v T); eexists; reflexivity).
  destruct X as (Z & X). rewrite X in E, B. cbn [fst snd] in E, B. injection E as <- <-.
  specialize (Life (G - (if o then 4 else 0)) ltac:(destruct o; lia)). rewrite (rin_reg v T), (tin_reg v T [2; 0]) in Life.
  replace G with ((if o then 4 else 0) + (G - (if o then 4 else 0))) by (destruct o; lia). rewrite zeros_add. exact (evstep_trans _ _ _ _ (sweep_sound [1] Z _ _ _ _ (base l 2) _ B) (Life l r)).
Qed.
(* A word at its last index dies like every fresh register. One that is opened a pair further on stands e = 1 index lower: it has spent a round
   already, and its first gap is three cells shorter. *)
Theorem first_life v T p e Y U N K g : let w := blk p (Lp p - (2 + e)) in T = tE \/ T = t1 -> e <= 1 -> 1 + e <= p -> (rin v [0] w, tin v T w) = (Tp :: T1 :: Y, U) ->
  N + rl (Tp :: T1 :: Y) + tlen U + 3 * e = 8 * Lp p + 4 * p + 3 + closing v T -> K + 3 * e = 6 * Lp p ->
  OneLife Y (fun r => tc U *> [S0]^^(N + g) *> r) (train (endW v T) p g) K.
Proof.
  intros w HT He Hp E HN HK. pose proof (reg_cells v T w (blk_ne p _ ltac:(lia))) as Cw. rewrite (blk_len p _ : length w = p) in Cw. injection E as EY EU. rewrite EY, EU in Cw.
  pose proof (word_bounds.cellsW_le (atRound p (3 + e))) as B1. rewrite blk_len in B1. pose proof (register_climb.Lp_ge p) as LP.
  apply (woken v T p e Y U (N + g) K (fun r => r) _ HT He ltac:(lia) (f_equal2 pair EY EU)); fold w; [lia|].
  intros G' EG l r. apply progress_evstep. destruct e as [|[|e]]; [| |lia].
  - change (3 + 0) with 3 in *. rewrite <- fresh_blk in *. replace K with (6 * Lp p) by lia. apply (dies v T p HT Hp). rewrite (toll_fresh p). lia.
  - destruct p as [|q]; [lia|]. assert (Hq : 1 <= q) by lia. destruct (fresh_word q Hq) as (_ & _ & L1 & _). pose proof (word_bounds.cellsW_le (wFresh q)) as B0. rewrite L1 in B0.
    assert (LS : Lp (S q) = 4 * Lp q + 1) by reflexivity. refine (drops v T q 1 G' K (fun r => r) (openTrain (endW v T) q g) HT Hq (le_n 1) HK ltac:(lia) _ l r).
    intros G2 E2 l0 r0. apply progress_evstep, (dies v T q HT Hq). rewrite (toll_fresh q). lia.
Qed.
Local Open Scope nat_scope.
Export fall_free.

Local Open Scope nat_scope.
Lemma result_digit l D i v : CHr (ls l ((i + 2) :: stk D)) [] [Tp] v -[tm]->* CHr l [] (enc (inc_head (D ++ [i]))) v.
Proof. rewrite <- stk_snoc. apply walk_digits. destruct D; discriminate. Qed.
(* A word wakes at any of these fronts, lives once, and the register has the digit d more. *)
Theorem life_wakes P d Y far beh N L D r : In (P, d) fronts -> OneLife Y far beh N ->
  CBr L (stk D) [] (P *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->* CHr L [] (enc (inc_head (D ++ [d]))) ([S0]^^N *> beh r).
Proof.
  intros H Life. eapply evstep_trans; [exact (contact7 P d L (stk D) Y _ H)|]. eapply evstep_trans; [apply Life|]. apply result_digit.
Qed.
Local Open Scope N_scope.
Definition fzr (p : nat) : list rt := tl (tl (regP [0%nat] (blkN p (LpN p - 2)))).
Definition fzB (p : nat) (r : side) : side := [S1]^^7 *> rs (T1 :: fzr p) r.
(* The frozen word of size p, in the form that computes *)
Definition fzD (p : nat) : list nat := (2 :: 0 :: dg (word_top.topWord 2 p) ++ [0])%nat.
Lemma fzr_eq p : (Tp :: T1 :: fzr p) = regP [0%nat] (blk p (Lp p - 2)).
Proof. rewrite <- (top_blk 2 p). reflexivity. Qed.
Lemma fzD_eq p : enc (fzD p) = Tp :: T1 :: fzr p.
Proof. unfold fzD. rewrite word_top.topWord_eq. reflexivity. Qed.
Definition fzcl (p : nat) : nat := rl (enc (fzD p)).
Lemma fzcl_eq p : fzcl p = rl (Tp :: T1 :: fzr p).
Proof. exact (f_equal rl (fzD_eq p)). Qed.
(* THE PRICE OF A WAKE. The blanks that the frozen word of size p uses when it wakes and leaves a train of size u, and the same where the word has its usual
   7 p + 11 cells. *)
Definition wakeNeed (u p : nat) : N := 8 * register_jump.LpN u + 4 * N.of_nat p + 12 - N.of_nat (fzcl p).
Definition usualNeed (u p : nat) : N := 8 * register_jump.LpN u + 1 - 3 * N.of_nat p.
Lemma usual_need u p : (fzcl p = 7 * p + 11)%nat -> wakeNeed u p = usualNeed u p.
Proof. intro W. unfold wakeNeed, usualNeed. lia. Qed.
Lemma wake_room u p : (p <= S u)%nat -> (N.to_nat (wakeNeed u p) + fzcl p = 8 * Lp u + 4 * p + 12)%nat.
Proof.
  intro H. unfold wakeNeed. rewrite fzcl_eq, fzr_eq, (rl_regP [0%nat] _ eq_refl), blk_len, LpN_eq. cbn [hc].
  pose proof (word_bounds.cellsW_le (blk p (Lp p - 2))) as C. rewrite blk_len in C. pose proof (register_climb.Lp_ge u). lia.
Qed.
Lemma usual_Z u p : (p <= S u)%nat -> (Z.of_N (usualNeed u p) = 8 * Z.of_N (register_jump.LpN u) + 1 - 3 * Z.of_nat p)%Z.
Proof. intro H. unfold usualNeed. pose proof (register_climb.Lp_ge u). rewrite LpN_eq. lia. Qed.
(* charge p u g : the gap g pays the wake of the word of size p, which leaves a train of size u *)
Definition charge (p u : nat) (g : N) : Prop := (1 <= u)%nat /\ (u < p -> 2 <= u)%nat /\ wakeNeed u p <= g.
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Local Open Scope N_scope.
Lemma six_LZ j : (Z.of_N (6 * register_jump.LpN j) = 8 * p4 j - 2)%Z.
Proof. pose proof (register_size.L_A j) as H. lia. Qed.
(* the value behind the train of a register of size p *)
Lemma absI_train p : forall I, let q := (p4 p)%Z in (15 * absI I (dtsN p) = 15 * (q * I) - 8 * (q * q) + 30 * q - 22)%Z.
Proof.
  induction p as [|p IH]; intro I; [change (p4 0)%Z with 1%Z; cbn [dtsN absI]; lia|].
  cbn [dtsN absI]. cbv zeta. rewrite IH, six_LZ, fourS. ring.
Qed.
End frozen_word.

Module frozen_first_round.
Import machine_rules sweep_tape sweep_round register_round digit_pass register_jump word_value word_block frozen_word.
Lemma c_base2 : forall l r, l <* <[1;1;0] {{B}}> [1;0] *> r -[tm]->* l <* <[1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Local Open Scope nat_scope.
Lemma base2 l K R r : CBr l (2 :: K) [] ([S1] *> rs (T1 :: R) r) -[tm]->* CBr (base (ls l K) 2) [3] R r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  exact (c_base2 (ls l K) ([S1;S1;S1] *> rs R r)).
Qed.
(* the cells that the register behind a frozen base spends on its first round *)
Definition hcost (p : nat) : nat := if snd (rnd (wFresh (p - 1))) then 4 else 0.
Lemma woken_round p : 2 <= p ->
  roundT (2 :: 0 :: dg (wFresh (p - 1)) ++ [0]) t1 = Some (2 :: 0 :: dg (blk (p - 1) (Lp (p - 1) - 4)) ++ [0], t1, hcost p).
Proof.
  intro Hp. pose proof (Lp_ge5 (p - 1) ltac:(lia)). destruct (rnd_blk (p - 1) (Lp (p - 1) - 3) ltac:(lia)) as [e R]. rewrite <- fresh_blk in R.
  pose proof (digit_pass.bridgeR (Some t1) [0] (wFresh (p - 1)) ltac:(repeat constructor) (or_intror eq_refl)) as B. rewrite R in B.
  unfold hcost. rewrite R. unfold predw in *. rewrite (proj2 (Nat.eqb_neq (Lp (p - 1) - 3) 0)) in * by lia. replace (Lp (p - 1) - 3 - 1) with (Lp (p - 1) - 4) in * by lia. exact B.
Qed.
Local Open Scope N_scope.
Definition fzcellsW (p : nat) : list Sym :=
  [S1;S1;S1;S1;S1;S1;S1] ++ flat (T1 :: tl (tl (enc (fzD p)))).
Lemma fzcellsW_eq p r : fzcellsW p *> r = fzB p r.
Proof.
  unfold fzcellsW, fzB, fzr. rewrite fzD_eq, rs_flat, Str_app_assoc. reflexivity.
Qed.
End frozen_first_round.

Module frozen_block.
Import register_round register_jump frozen_word.
Local Open Scope nat_scope.
(* The blanks behind a register of size p + 1 that has overflowed are a frozen word of size p. *)
Lemma wov_fzB p r : 1 <= p -> register_cost.WOv (S p) *> r = fzB p r.
Proof.
  intro Hp. unfold register_cost.WOv. rewrite Str_app_assoc, <- rs_flat. rewrite (child_collision.child_collision_stack.WP_split p Hp : blk (S p) (Lp (S p) - 1) = pA :: blk p (Lp p - 2)).
  unfold fzB, fzr. rewrite (top_blk 2 p : blkN p (LpN p - 2) = _). reflexivity.
Qed.
End frozen_block.

Module frozen_v_start.
Import sweep_tape register_round word_block register_head frozen_word.
Local Open Scope N_scope.
Lemma fzr_split p : (2 <= p)%nat -> exists Y, Tp :: T1 :: Y = regP [0%nat] (wFresh (p - 1)) /\ fzr p = T0 :: T1 :: Y.
Proof.
  intro Hp. destruct (next_open false sweep_round.tE (p - 1) ltac:(lia)) as (Y & U & A & E).
  replace (S (p - 1)) with p in E by lia. apply (f_equal fst) in A, E. cbn [rin fst] in A, E. rewrite <- fzr_eq in E.
  exists Y. exact (conj (eq_sym A) (f_equal (fun l => tl (tl l)) E)).
Qed.
End frozen_v_start.
