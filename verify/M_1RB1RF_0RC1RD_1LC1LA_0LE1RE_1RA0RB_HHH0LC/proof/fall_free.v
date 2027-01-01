(* A register in a wide gap runs out and loses a size, falls through all its sizes, and the head comes back and leaves a train of gaps. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List NArith ZArith Lia.
From L3 Require digit_pass price_register train_left start_train_cross child_collision.
From L3 Require Import register_size.

Import machine_rules sweep_tape sweep_round register_round digit_pass register_jump word_block word_value train_left register_view price_register register_head start_train_cross child_collision.child_collision_stack.
(* The fresh register of size 1, for the three endings *)
Lemma c_deathV : forall l r,
  l <* <[1;1;0;0] {{C}}> [1;0; 0;0;1;1;1;1;1;1;1;1;1;1;1] *> [0]^^36 *> r -[tm]->+
  l {{C}}> [1;0] *> [0]^^31 *> [1;1;1;1;1;1; 0;0;0;0;0;0;1;1;1; 0;1;1;1; 1;1;1] *> r.
Proof. intros l r. cbn [lpow]. es' & l r. Qed.
Local Open Scope nat_scope.
Definition ending (v : bool) (T : tailT) : option tailT := if v then None else Some T.
Lemma rin_reg v T Hd w : rin v Hd w = enc (fst (regD (ending v T) (2 :: Hd) w)).
Proof. destruct v; reflexivity. Qed.
Lemma tin_reg v T D w : tin v T w = snd (regD (ending v T) D w).
Proof. destruct v; reflexivity. Qed.
Lemma ending_ok v T (w : list ps) : T = tE \/ T = t1 -> w <> [] -> endingOK (ending v T) (length w).
Proof. intros HT N. destruct v; [destruct w; [congruence|cbn; lia]|exact HT]. Qed.
Lemma blk_ne P r : 1 <= P -> blk P r <> [].
Proof. intros H E. pose proof (blk_len P r) as L. rewrite E in L. cbn in L. lia. Qed.
(* One round of the register with the index r, while it does not run over *)
Lemma blk_round P r : 1 <= r < Lp P -> rw (blk P r) = blk P (r - 1) /\ cyo (blk P r) = false.
Proof.
  intro H. destruct (rnd_blk P r ltac:(lia)) as [e E]. unfold rw, cyo. rewrite E. unfold predw. rewrite (proj2 (Nat.eqb_neq r 0)) by lia. split; reflexivity.
Qed.
(* A REGISTER RUNS OUT. It reads down to the lowest word and turns once more: the top word stands on the tape, and the last head digit has become one too
   large. For this the gap holds the value of the register and the width 4^(P+1) of a bank, less the value of the top word. That is 2 P + 4 and the cells
   of the top word more than the value. *)
Theorem runs_out v T Hd w G g : T = tE \/ T = t1 -> w <> [] -> okG w -> hok Hd = true -> let P := length w in let H := match Hd with [] => [2] | _ => [2; 1] end in
  (Z.of_nat G = Eh Hd w + (Z.of_nat (length Hd) + 1) * p4 (S P) - Ew (WP P) + Z.of_nat g)%Z ->
  exists d, (Z.of_nat d + 1 + 4 * Z.of_nat (length Hd) = Eh Hd w + Z.of_nat (length Hd) * p4 (S P) + Z.of_N (cellsW w) + Z.of_nat (hc Hd) + 2 * Z.of_nat P + 4)%Z /\
  forall l n r, cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^G *> r) -[tm]->+
    cfgR l (d + n) (enc (fst (regD (ending v T) (addLast true H) (WP P)))) (tc (snd (regD (ending v T) (addLast true H) (WP P))) *> [S0]^^g *> r).
Proof.
  intros HT NE K O P H E. set (Hd' := match Hd with [] => [] | _ => [1] end).
  assert (F : hok Hd' = true /\ length Hd' = length Hd /\ hv Hd' = Z.of_nat (length Hd) /\ hc Hd' = 4 * length Hd /\ H = 2 :: Hd' /\ (hv Hd < hv Hd' \/ Hd = Hd')%Z)
    by (unfold H, Hd'; destruct (hok_cases Hd O) as [->|[->| ->]]; cbn; repeat split; first [left; reflexivity|right; reflexivity|reflexivity]).
  destruct F as (O' & LH & HV & HC & EH & Dn). clearbody H Hd'. subst H. assert (P1 : 1 <= P) by (unfold P; destruct w; [congruence|cbn; lia]). pose proof (Lp_pos P) as L.
  destruct (ew_blk P 0 L) as [K0 E0]. pose proof (blk_len P 0) as L0. destruct (rnd_blk P 0 L) as [e R0]. change (predw P 0) with (Lp P - 1) in R0. fold (WP P) in R0.
  assert (V : (Ew (WP P) = Ew (blk P 0%nat) + p4 (S P) - Z.of_nat (if e then 4 else 0))%Z).
  { pose proof (proj1 (itw_law 1 (blk P 0))) as V. cbn [itw readW cc] in V. unfold rw, cyo in V. rewrite R0, L0 in V. cbn [fst snd Nat.eqb] in V. lia. }
  destruct (jump_word v T Hd Hd' w (blk P 0) (N.of_nat G) (N.of_nat ((if e then 4 else 0) + g))) as (d & C & Run).
  { destruct v; [exact NE|exact HT]. }
  { exact NE. }
  { exact O. }
  { exact O'. }
  { exact LH. }
  { exact K. }
  { exact K0. }
  { exact L0. }
  { unfold Eh in *. rewrite HV, L0. fold P in E |- *. lia. }
  { destruct (ix_ok w K) as [B _]. pose proof (ix3 (blk P 0)) as I. rewrite L0 in I. destruct Dn as [Dn|Dn]; [right; left; exact Dn|right; right; split; [exact Dn|lia]]. }
  exists (3 + d). split.
  - unfold Eh in *. fold P in E |- *. lia.
  - intros l n r. specialize (Run l n r). rewrite !Nat2N.id, zeros_add in Run. eapply evstep_progress_trans; [exact Run|].
    pose proof (digit_pass.bridgeR (ending v T) Hd' (blk P 0) (hok_le _ O') ltac:(apply ending_ok; [exact HT|apply blk_ne; exact P1])) as B.
    rewrite R0 in B. cbn [Nat.eqb] in B. rewrite (rin_reg v T), (tin_reg v T (2 :: Hd')). exact (roundT_sound _ _ _ _ _ l (d + n) _ B).
Qed.
(* The word A V behind the head digits D is D, 1 and the register V, head digit 0, without its first digit. *)
Lemma open_word en V : V <> [] -> exists Y U, regD en [2; 0] V = (2 :: Y, U) /\ forall D, regD en D (pA :: V) = (D ++ 1 :: Y, U).
Proof.
  intro N. destruct (exists_last N) as (w & x & ->). destruct en as [T|]; cbn [regD fst snd].
  - do 2 eexists. split; [reflexivity|]. intro D. reflexivity.
  - unfold vtail. rewrite removelast_snoc, last_snoc. do 2 eexists. split; [reflexivity|].
    intro D. change (pA :: w ++ [x]) with ((pA :: w) ++ [x]). rewrite removelast_snoc, last_snoc. reflexivity.
Qed.
Lemma fresh_blk p : wFresh p = blk p (Lp p - 3).
Proof. exact (top_blk 3 p). Qed.
(* The word of a stopped register, size S q: behind its first pair stands the fresh register one size smaller. *)
Lemma next_open v T q : 1 <= q -> exists Y U, (rin v [0] (wFresh q), tin v T (wFresh q)) = (Tp :: T1 :: Y, U) /\
  (rin v [0] (blk (S q) (Lp (S q) - 2)), tin v T (blk (S q) (Lp (S q) - 2))) = (Tp :: T1 :: T0 :: T1 :: Y, U).
Proof.
  intro H. pose proof (Lp_ge5 q H). rewrite fresh_blk, (blk_front q pA (Lp q - 3)) by (unfold restOK; cbn [letterAt Lp]; lia).
  destruct (open_word (ending v T) (blk q (Lp q - 3)) (blk_ne _ _ H)) as (Y & U & A & B). exists (enc Y), U.
  rewrite !(rin_reg v T), !(tin_reg v T [2; 0]). rewrite A, (B [2; 0]). split; reflexivity.
Qed.
(* A REGISTER LOSES A SIZE. In front of a gap that holds its value and the price of the size it becomes the fresh word one size down,
   whatever its word, its head digit and its ending are. It leaves the count X. *)
Theorem lose_size v T p h w n G g X : T = tE \/ T = t1 -> 1 <= p -> h <= 1 -> okG w -> length w = S p ->
  (Z.of_nat G = Eh [h] w + p4 (S (S p)) + 2 * Z.of_nat p + 10 + Z.of_N (cellsW (wFresh p)) + Z.of_nat g)%Z ->
  (Z.of_nat X = Eh [h] w + p4 (S (S p)) + Z.of_N (cellsW w) + Z.of_nat h + 2 * Z.of_nat p + 10 + Z.of_nat n)%Z ->
  forall l r, cfgR l n (rin v [h] w) (tc (tin v T w) *> [S0]^^G *> r) -[tm]->+
    cfgR (ls l [2; X]) 2 (rin v [0] (wFresh p)) (tc (tin v T (wFresh p)) *> [S0]^^g *> r).
Proof.
  intros HT Hp Hh K L E EX l r. pose proof (Lp_ge5 p Hp) as L5. destruct (fresh_word p Hp) as (_ & _ & _ & EF).
  set (V := blk p (Lp p - 2)). destruct (blk_round p (Lp p - 2) ltac:(lia)) as [RV CV]. fold V in RV, CV. replace (Lp p - 2 - 1) with (Lp p - 3) in RV by lia. rewrite <- fresh_blk in RV.
  assert (LV : length V = p) by apply blk_len. assert (NV : V <> []) by (apply blk_ne; exact Hp).
  pose proof (proj1 (itw_law 1 V)) as W. cbn [itw readW cc] in W. rewrite RV, CV, LV in W. set (c := if snd (rnd V) then 4 else 0) in *.
  assert (ET : (Ew (WP (S p)) = 3 * p4 (S p) + Ew V)%Z) by (unfold WP; rewrite (WP_split p Hp); fold V; cbn [Ew edg]; rewrite LV, register_size.fourS; lia).
  destruct (runs_out v T [h] w G (c + g) HT ltac:(intros ->; discriminate L) K (proj2 (Nat.leb_le _ _) Hh)) as (d & D & Run).
  { cbn [length]. rewrite L, ET. rewrite (register_size.fourS (S p)) in E |- *. lia. }
  specialize (Run l n r). rewrite L in D, Run. cbn [length hc] in D. change (addLast true [2; 1]) with [2; 2] in Run.
  eapply progress_trans; [exact Run|]. set (en := ending v T) in *. rewrite zeros_add.
  assert (Full : roundR (regD en [2; 2] (WP (S p))) (regD en [1; 0] (WP (S p))) 0) by (destruct en; reflexivity).
  eapply progress_trans; [exact (roundT_sound _ _ _ _ _ l (d + n) _ Full)|].
  destruct (open_word en V NV) as (Y & U & EY & Op). specialize (Op [1; 0]). rewrite <- (WP_split p Hp : WP (S p) = pA :: V) in Op. rewrite Op.
  pose proof (digit_pass.bridgeR en [0] V ltac:(repeat constructor) ltac:(apply ending_ok; assumption)) as B.
  replace (rnd V) with (wFresh p, false, snd (rnd V)) in B by (rewrite <- RV, <- CV; unfold rw, cyo; destruct (rnd V) as [[? ?] ?]; reflexivity).
  cbn [addLast] in B. unfold roundR in B. rewrite EY in B. rewrite (rin_reg v T), (tin_reg v T [2; 0]). fold en. fold c in B.
  replace X with (3 + (3 + (d + n))) by lia. exact (shedT_sound l (3 + (d + n)) Y _ U _ c _ B).
Qed.
(* A LIFE IN CELLS. The register of size p that stands n rounds before its last word, and the cells of its letters *)
Notation atRound p n := (blk p (Lp p - n)).
Notation letters w := (N.to_nat (cellsW w)).
(* One size less, as a step: what the fresh register does in front of any object, the register does one size up. The head walks back over the lost size and leaves
   the gap 6 L(p) and a marker, and a gap three cells shorter when the register was opened a pair further on (d = 1). Gaps and letters keep their sum. *)
Corollary drops v T q d G X (obj beh : side -> side) : let p := S q in let w := atRound p (3 + d) in
  T = tE \/ T = t1 -> 1 <= q -> d <= 1 -> X + 3 * d = 6 * Lp p -> X + letters (wFresh q) <= G + letters w ->
  (forall G', G' + X + letters (wFresh q) = G + letters w ->
    forall l r, cfgR l 2 (rin v [0] (wFresh q)) (tc (tin v T (wFresh q)) *> [S0]^^G' *> obj r) -[tm]->* CHr l [] [Tp] (beh r)) ->
  forall l r, cfgR l 2 (rin v [0] w) (tc (tin v T w) *> [S0]^^G *> obj r) -[tm]->+ CHr l [] [Tp] ([S0]^^X *> [S1]^^6 *> beh r).
Proof.
  intros p w HT Hq Hd HX Le Life l r. pose proof (Lp_ge5 p ltac:(unfold p; lia)) as L5. destruct (ew_blk p (Lp p - (3 + d)) ltac:(lia)) as [K V]. fold w in K, V.
  pose proof (register_size.Lp_Z p) as Q0. set (G' := G + letters w - X - letters (wFresh q)). specialize (Life G' ltac:(unfold G'; lia)).
  eapply progress_evstep_trans; [refine (lose_size v T q 0 w 2 G G' (X + 2) HT Hq (Nat.le_0_l _) K (blk_len _ _) _ _ l _); unfold Eh; cbn [hv]; fold p; unfold G'; lia|]. eapply evstep_trans; [apply Life|].
  pose proof (walk_return (X + 2) l (beh r) ltac:(lia)) as R. rewrite Nat.add_sub in R. exact R.
Qed.
(* The price of a fresh register in cells *)
Lemma toll_fresh p : (tollL p = 8 * Z.of_nat (Lp p) - 2 * Z.of_nat p - 2 - Z.of_N (cellsW (wFresh p)))%Z.
Proof. unfold tollL, AP. rewrite LpN_eq. change (kapG 3 p) with (cellsW (wFresh p)). lia. Qed.
(* What a register leaves when it has shed all its levels: the word on its stack, and the cells that end its train. *)
Definition endW (v : bool) (T : tailT) : word := if v then Wide else match T with tE => Short | _ => Long end.
Definition closing (v : bool) T := if v then 5 else 9 + tlen T.
Lemma reg_cells v T w : w <> [] -> rl (rin v [0] w) + tlen (tin v T w) = 6 * length w + N.to_nat (cellsW w) + 2 + closing v T.
Proof.
  intro N. destruct v; cbn [rin tin closing]; [rewrite (rl_regV [0] w eq_refl N)|rewrite (rl_regP [0] w eq_refl)]; cbn [hc]; lia.
Qed.
Lemma c_deathP T : T = tE \/ T = t1 -> forall l r,
  cfgR l 2 (enc [2; 0; 0; 0; 0]) (tc T *> [S0]^^36 *> r) -[tm]->+ CHr l [] [Tp] (openTrain (endW false T) 1 0 r).
Proof.
  intros HT l r. destruct HT as [-> | ->]; unfold openTrain, train, cfgR, CHr, base; cbn [enc dt repeat app rs rc ls tc endW cells Dd Db dts trainR lpow Nat.mul Nat.add Lp Str_app]; es' & l r.
Qed.
(* A FRESH REGISTER DIES when its gap holds the toll of its size. The head walks back over the dropped sizes, and each leaves a gap and a marker. *)
Theorem dies v T q : T = tE \/ T = t1 -> 1 <= q -> forall l G g r, Z.of_nat G = (tollL q + Z.of_nat g)%Z ->
  cfgR l 2 (rin v [0] (wFresh q)) (tc (tin v T (wFresh q)) *> [S0]^^G *> r) -[tm]->+ CHr l [] [Tp] (openTrain (endW v T) q g r).
Proof.
  intros HT Hq. induction Hq as [|q Hq IH]; intros l G g r E.
  - change (tollL 1) with 36%Z in E. replace G with (36 + g) by lia. rewrite zeros_add. unfold openTrain. change g with (0 + g). rewrite train_zeros.
    destruct v; [exact (c_deathV l ([S0]^^g *> r))|exact (c_deathP T HT l ([S0]^^g *> r))].
  - destruct (fresh_word q Hq) as (_ & _ & L & _). pose proof (word_bounds.cellsW_le (wFresh q)) as C. rewrite L in C. pose proof (register_climb.Lp_ge q) as Q.
    rewrite (toll_fresh (S q)) in E. assert (LS : Lp (S q) = 4 * Lp q + 1) by reflexivity. rewrite (fresh_blk (S q)) in *.
    refine (drops v T q 0 G (6 * Lp (S q)) (fun r => r) (openTrain (endW v T) q g) HT Hq (le_0_n 1) (Nat.add_0_r _) ltac:(change (3 + 0) with 3; lia) _ l r).
    intros G' E' l0 r0. change (3 + 0) with 3 in E'. apply progress_evstep, IH. rewrite (toll_fresh q). lia.
Qed.
(* The walk back over the digits of the register that made the contact. *)
Theorem walk_digits l D v : D <> [] -> CHr (ls l (stk D)) [] [Tp] v -[tm]->* CHr l [] (enc (inc_head D)) v.
Proof.
  intro HD. pose proof (walk_back_end (rev D) l v) as E. rewrite sk_stk, rev_involutive in E. apply E. intro N. apply HD. rewrite <- (rev_involutive D), N. reflexivity.
Qed.
