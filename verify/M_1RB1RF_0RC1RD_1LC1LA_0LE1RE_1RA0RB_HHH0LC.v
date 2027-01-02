(** * BB(6) holdout #175438 never halts. The whole proof is in this file. *)
(** Proof directed by Eric Marion (https://github.com/emmarion) and written by AI: Claude (Anthropic), Astra (OpenAI) and Kimi (Moonshot AI). *)
(* The Turing machine 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC never halts on the blank tape. This is the theorem nonhalt at the end of the file;
   the last theorem says it once more for the machine as this text.

   HOW TO CHECK. Coq 8.20.1 and 17 files of BusyCoq: BB62.v Compute.v ES_v3.v Enumerate.v Eqb.v FastRev.v Flip.v HashTable.v Helper.v Individual.v
   Individual62.v LibTactics.v Permute.v Pigeonhole.v RWLAcc.v RWLAcc62.v TM.v. Put them in one folder with this file, compile them first, and then
     coqc -Q . BusyCoq M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.v
   It takes about 21 seconds and 1 GB of memory. At its end Coq prints "Closed under the global context" twice: the theorems rest on no axiom.

   The only missing entry of the table is state F reading 0. So it is enough to find configurations (a tape with the head and its state) without end, each
   reached from the one before in at least one step. Those configurations are the starts of the levels 2, 3, 4, ...; the blank tape itself counts as the start
   of level 2, because the machine reaches that start from it. In the code the count begins at zero: the number n or m of a level there means level n+2 here,
   and so does "level m" in a comment that speaks of such a number; the comments on the counter count so too, and their level zero is level 2. The number k or
   ka = m+2 is the level itself.

   - A REGISTER is the head in front of a word of digits. It walks right over blanks, and its value V falls as the blanks are used up (raw_register). With a
     gap of G blanks in front of it, its price V - G + 2 decides what happens. It takes the next object into its word and grows (raw_table), or its value runs
     out in the gap: then it freezes and leaves its word (frozen_word), or it falls through all its sizes and leaves a train of markers (fall_free).
   - A ROW is a list of numbers, each stored as the gap behind a marker. Every visit of a register rewrites them by one linear rule (row_visit), and every
     fourth visit sends a register on to the next row, which is about four times as large (row_turns). When a number gets too large, the row calls the next one
     no more.
   - A LEVEL is one life of a tower of rows. At its beginning a counter at the left end makes a stock of blocks (counter_levels). Two blocks make one visit of
     the first row, the trail (pair_turn), which drives the others; one induction over the rows brings all of them to their last visit (stack_tower).
     Then one large register comes back and reads everything on its right (root_return), and where it ends the next level begins (level_child_end).
   - THE START: an evaluated run leads from the blank tape to level 2 (start_run), and level_induction goes from each level to the next.

   Each name in brackets is the title of a piece below; a piece uses only what stands above it. *)

From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Helper.
From Coq Require String BinInt BinNat PreOmega Zify.

(** * 1. Registers *)
(* Most of the time the machine is a register: the head runs back and forth over a word of digits that walks right. One round, the value of the word, and the
   two ends: without a head digit it freezes, with one it falls through all its sizes and leaves a train of markers. *)

(** ** machine_rules: The machine as its text, and the first derived steps of its head. *)
Import Individual62 ES_v3 String List ListNotations BinInt PreOmega Zify.
(* THE MACHINE, read from its text. *)
Definition tm := Eval compute in (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Lemma c_hole : forall l r, l <* <[0] {{C}}> [1;0] *> r -[tm]->* l <* <[1;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_sw1 : forall l r, l {{B}}> [0;1;1;1] *> r -[tm]->* l <* <[1;1;1;0] {{B}}> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_turn : forall l r, l <* <[1;1;1;0] {{B}}> [0;0] *> r -[tm]->* l {{C}}> [1;0;0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_desc : forall l r, l <* <[1] {{C}}> [1;0] *> r -[tm]->* l {{C}}> [1;0;0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_merge : forall l r, l <* <[0;1;1;0] {{B}}> [0;0] *> r -[tm]->* l <* <[1;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
(* Settings for speed; no statement depends on them. Conversion unfolds these operations last, from here on. *)
Strategy 1000 [BinInt.Z.sub BinInt.Z.div BinInt.Z.of_nat BinInt.Z.to_nat BinInt.Z.mul BinNat.N.mul].
(* lia and nia translate to Z by zify, which is cut down here. It looks for the equations of division only when a division occurs. Of the hook in BusyCoq's
   Helper only the part on lists is kept, so lia no longer unfolds pow2. zify_std is the standard one. *)
Ltac Zify.zify ::= intros; cbv beta iota zeta in *; lazymatch goal with H:[] <> _ |- _ => apply Helper.length_gt0_if_not_nil in H | H:[] = _ -> False |- _ => apply Helper.length_gt0_if_not_nil in H | _ => idtac end; zify_elim_let; zify_op; (zify_iter_specs); zify_saturate;
 repeat match goal with H:?T -> ?Q, H':?T |- _ => specialize (H H') end; let d t := match t with context[Z.div] => idtac | context[Z.modulo] => idtac | context[Z.quot] => idtac | context[Z.rem] => idtac | context[Z.divide] => idtac end in tryif once (match goal with |- ?G => d G | H:?T |- _ => d T end) then Z.to_euclidean_division_equations else idtac; zify_post_hook.
Ltac zify_std := intros; Zify.zify_pre_hook; zify_elim_let; zify_op; (Zify.zify_iter_specs); zify_saturate; Zify.zify_to_euclidean_division_equations; Zify.zify_post_hook.

(** ** sweep_tape: How the tape on both sides of the head is written: the stack of numbers on the left, the word of a register on the right, and one step of a
   sweep. *)
Inductive rt := Tp | T0 | T1.
Definition rc (x : rt) : list Sym := match x with Tp => [0] | T0 => [1;1;1] | T1 => [0;1;1;1] end.
Fixpoint rs (R : list rt) (r : side) : side := match R with [] => r | x :: R' => rc x *> rs R' r end.
Fixpoint ls (l : side) (L : list nat) : side := match L with [] => l | t :: L' => ls l L' <* [1]^^t <* [0] end.
Definition base l0 n := l0 <* [1]^^n <* [0;0].
Lemma rs_app A B r : rs (A ++ B) r = rs A (rs B r).
Proof. induction A as [|x A IH]; cbn [app rs]; [reflexivity | rewrite IH; reflexivity]. Qed.
Lemma rs_repP m R r : rs (repeat Tp m ++ R) r = [0]^^m *> rs R r.
Proof. induction m as [|m IH]; cbn [repeat app rs rc lpow]; [reflexivity | rewrite IH; reflexivity]. Qed.
(* The head in state q walks left over m cells s in front of the word d and leaves cells o behind it: one cell after the other. *)
Lemma walk_over q s o d : (forall l r, l <* [s] {{q}}> d *> r -[tm]->* l {{q}}> d *> [o] *> r) ->
  forall m l r, l <* [s]^^m {{q}}> d *> r -[tm]->* l {{q}}> d *> [o]^^m *> r.
Proof.
  intros H m. induction m as [|m IH]; intros l r; [apply evstep_refl|]. eapply evstep_trans; [exact (H _ r)|].
  eapply evstep_trans; [exact (IH l _)|]. rewrite lpow_shift'. apply evstep_refl.
Qed.
Definition desc := walk_over C 1 0 [1;0] c_desc.

(** ** sweep_round: The moves of the head on a register: over a digit, a turn, a merge, the start of a round and the two tails that it only shifts. *)
Lemma c_turn1 : forall l r, l <* <[1;1;1;0] {{B}}> [1;0;0] *> r -[tm]->* l {{C}}> [1;0;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_merge1 : forall l r, l <* <[0;1;1;0] {{B}}> [1;0;0] *> r -[tm]->* l <* <[1;0] {{B}}> [0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Definition CBr l L R r := ls l L {{B}}> rs R r.
Definition CHr l L R r := ls l L {{C}}> [1;0] *> rs R r.
Definition cfgR l0 n X r := CHr (base l0 n) [] X r.
Inductive tailT := tE | t1 | t11 | t011 | t0011.
Definition tc (T : tailT) : list Sym :=
  match T with tE => [] | t1 => [1] | t11 => [1;1] | t011 => [0;1;1] | t0011 => [0;0;1;1] end.
Lemma st_T0r l L R r : CBr l L (T0 :: R) r -[tm]->* CBr l (2 :: L) R r.
Proof. unfold CBr. cbn [rs rc ls]. generalize (ls l L) (rs R r). intros a b. es' & a b. Qed.
Lemma st_T1r l L R r : CBr l L (T1 :: R) r -[tm]->* CBr l (3 :: L) R r.
Proof. unfold CBr. cbn [rs rc]. apply (c_sw1 (ls l L) (rs R r)). Qed.
(* The two moves at the end of a sweep, for every machine rule that reads i and leaves o: a digit of at least 3 turns the head, a digit 2 merges. *)
Lemma turn_by (i o : list Sym) : (forall l r, l <* <[1;1;1;0] {{B}}> i *> r -[tm]->* l {{C}}> [1;0;0;1;1;1] *> o *> r) ->
  forall l L m r, CBr l ((3 + m) :: L) [] (i *> r) -[tm]->* CHr l L (repeat Tp m ++ [T1]) (o *> r).
Proof.
  intros R l L m r. unfold CBr, CHr. rewrite rs_repP.
  eapply evstep_trans; [apply (R (ls l L <* [1]^^m) r)|apply (desc m (ls l L) ([0;1;1;1] *> o *> r))].
Qed.
Lemma merge_by (i o : list Sym) : (forall l r, l <* <[0;1;1;0] {{B}}> i *> r -[tm]->* l <* <[1;0] {{B}}> [0;1;1;1] *> o *> r) ->
  forall l L s r, CBr l (2 :: s :: L) [] (i *> r) -[tm]->* CBr l (3 :: S s :: L) [] (o *> r).
Proof.
  intros R l L s r. eapply evstep_trans; [apply (R (ls l L <* [1]^^s) r)|apply (c_sw1 (ls l L <* [1]^^s <* <[1;0]) (o *> r))].
Qed.
Definition st_turn_end := turn_by [0;0] [] c_turn.
Definition st_turn1 := turn_by [1;0;0] [1] c_turn1.
Definition st_merge_end := merge_by [0;0] [] c_merge.
Definition st_merge1 := merge_by [1;0;0] [1] c_merge1.
Lemma st_holer l L t R r : CHr l (t :: L) R r -[tm]->* CBr l (S t :: L) (Tp :: R) r.
Proof. unfold CHr, CBr. cbn [rs rc]. apply (c_hole (ls l L <* [1]^^t) (rs R r)). Qed.
Lemma st_gadgetr l0 n R r : cfgR l0 n (Tp :: T1 :: R) r -[tm]->+ CBr (base l0 (3 + n)) [3] R r.
Proof.
  unfold cfgR, CHr, CBr. cbn [rs rc ls]. change (base l0 (3 + n)) with (l0 <* [1]^^n <* <[1;1;1;0;0]). unfold base.
  generalize (l0 <* [1]^^n) (rs R r). intros a b. es' & a b.
Qed.
Lemma st_end11 l L r : CBr l L [] ([1;1;0;0;0;0] *> r) -[tm]->* CHr l L [Tp] ([0;1;1] *> r).
Proof. unfold CBr, CHr. cbn [rs rc]. generalize (ls l L). intro a. es' & a r. Qed.
Lemma st_end011 l L r : CBr l L [] ([0;1;1;0;0;0;0] *> r) -[tm]->* CHr l L [Tp] ([0;0;1;1] *> r).
Proof. unfold CBr, CHr. cbn [rs rc]. generalize (ls l L). intro a. es' & a r. Qed.

(** ** tape_walk: Tape written as runs and the walk of the head back over the stack. *)
Definition other (s : Sym) : Sym := match s with S0 => 1 | S1 => 0 end.
Lemma c_same s : forall l r, l <* [s] {{C}}> [s] *> r -[tm]->* l {{C}}> [s] *> [other s] *> r.
Proof. intros l r. destruct s; es' & l r. Qed.
(* In state C the head turns every cell on its left that is equal to the one it reads. *)
Definition wipe s := walk_over C s (other s) [s] (c_same s).
Lemma ls_append l (K1 K2 : list nat) : ls l (K1 ++ K2) = ls (ls l K2) K1.
Proof. induction K1 as [|t K1 IH]; [reflexivity|]. cbn [app ls]. rewrite IH. reflexivity. Qed.
Definition run := (Sym * N)%type.
Fixpoint den (LL : list run) (r : side) : side :=
  match LL with [] => r | (b, n) :: L' => [b]^^(N.to_nat n) *> den L' r end.
Definition rcfg := (Q * list run * Sym * list run)%type.
Lemma zeros_inf m : [0]^^m *> 0inf = 0inf.
Proof. apply lpow_all0. symmetry. apply const_unfold. Qed.
Definition denoteAt (c : rcfg) (l r : side) : Q * tape :=
  let '(q, LL, s, RR) := c in (q, (den LL l, s, den RR r)).
Definition pushm (b : Sym) (n : N) (LL : list run) : list run :=
  match n with
  | N0 => LL
  | _ =>
    match LL with
    | [] => [(b,n)]
    | (b', k) :: L' => if sym_eqb b b' then (b', (n + k)%N) :: L' else (b, n) :: LL
    end
  end.
Lemma pushm_den b n LL r : den (pushm b n LL) r = [b]^^(N.to_nat n) *> den LL r.
Proof.
  destruct n as [|p], LL as [|[b' k] L']; try reflexivity. cbn [pushm].
  destruct (sym_eqb_spec b b') as [<-|]; [|reflexivity].
  cbn [den]. rewrite N2Nat.inj_add, lpow_add, Str_app_assoc. reflexivity.
Qed.
(* The first cell. Where the runs stop nothing is known about the tape. *)
Definition popm (LL : list run) : option (Sym * list run) :=
  match LL with (b, Npos p) :: L' => Some (b, match Pos.pred_N p with N0 => L' | k => (b, k) :: L' end) | _ => None end.
Lemma popm_den LL b L' l : popm LL = Some (b, L') -> den LL l = b >> den L' l.
Proof.
  destruct LL as [|[a [|p]] LL]; try discriminate. intro H. injection H as <- <-. cbn [den].
  replace (N.to_nat (Npos p)) with (S (N.to_nat (Pos.pred_N p))) by lia. destruct (Pos.pred_N p); reflexivity.
Qed.
(* One step of the machine. Where the next cell is not known the tape stays as it is. *)
Definition one (c : rcfg) : rcfg :=
  let '(q, LL, s, RR) := c in
  match tm (q, s) with
  | None => c
  | Some (s', L, q') => match popm LL with Some (h, L') => (q', L', h, pushm s' 1 RR) | None => c end
  | Some (s', R, q') => match popm RR with Some (h, R') => (q', pushm s' 1 LL, h, R') | None => c end
  end.
Lemma one_ok c l r : denoteAt c l r -[tm]->* denoteAt (one c) l r.
Proof.
  destruct c as [[[q LL] s] RR]. cbn [one]. destruct (tm (q, s)) as [[[s' []] q']|] eqn:T; [| |apply evstep_refl].
  - destruct (popm LL) as [[h L']|] eqn:P; [|apply evstep_refl].
    cbn [denoteAt]. rewrite pushm_den, (popm_den _ _ _ l P). eapply evstep_step; [exact (step_left T)|apply evstep_refl].
  - destruct (popm RR) as [[h R']|] eqn:P; [|apply evstep_refl].
    cbn [denoteAt]. rewrite pushm_den, (popm_den _ _ _ r P). eapply evstep_step; [exact (step_right T)|apply evstep_refl].
Qed.
(* One step, or in state C one run of cells that are equal to the one the head reads. *)
Definition macro (c : rcfg) : rcfg :=
  match c with (C, (h, n) :: L', s, RR) => if sym_eqb h s then (C, L', s, pushm (other s) n RR) else one c | _ => one c end.
Lemma macro_ok c l r : denoteAt c l r -[tm]->* denoteAt (macro c) l r.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, LL as [|[h n] LL]; try apply one_ok. cbn [macro].
  destruct (sym_eqb_spec h s) as [->|]; [|apply one_ok]. cbn [denoteAt den]. rewrite pushm_den. apply wipe.
Qed.
Lemma Some_inj {X} (a b : X) : Some a = Some b -> a = b.
Proof. congruence. Qed.
Definition mk6 : list Sym := [1;1;1;1;1;1].
Lemma c_ovf_pp : forall l r, l <* <[0;0] {{C}}> [1;0;0;0;0] *> r -[tm]->+ l <* <[1] {{C}}> [1;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Theorem ovf_pp_wipe l n Y' r :
  cfgR l n (Tp :: Tp :: T1 :: Y') r -[tm]->+ CHr l [] [Tp] ([S0]^^n *> [1;1;1;1;1;1;1] *> rs Y' r).
Proof.
  unfold cfgR, CHr, base. cbn [ls rs rc].
  exact (progress_evstep_trans _ _ _ _ (c_ovf_pp ([1]^^n *> l) ([1;1;1] *> rs Y' r)) (desc (S n) l ([1;1;1;1;1;1;1] *> rs Y' r))).
Qed.

(** ** register_round: The digits and the letters of a register, and one round of them. *)
Local Open Scope nat_scope.
Definition dt (d : nat) : list rt := match d with 0 => [T0] | S k => repeat Tp k ++ [T1] end.
Fixpoint enc (D : list nat) : list rt := match D with [] => [] | d :: D' => dt d ++ enc D' end.
Lemma enc_app A B : enc (A ++ B) = enc A ++ enc B.
Proof. induction A as [|a A IH]; cbn; [reflexivity|]. rewrite IH, app_assoc. reflexivity. Qed.
Definition inc_head (D : list nat) : list nat := match D with [] => [] | d :: D' => S d :: D' end.
Inductive ps := pA | pB | pBp | pC | pD | pDp.
Lemma ps_eq_dec (x y : ps) : {x = y} + {x <> y}.
Proof. decide equality. Qed.
Definition pdig (x : ps) : list nat :=
  match x with pA => [1;0] | pB => [1;1] | pBp => [1;2] | pC => [0;0] | pD => [0;1] | pDp => [0;2] end.
Fixpoint dg (w : list ps) : list nat := match w with [] => [] | x :: w' => pdig x ++ dg w' end.
(* The cells of a register on the tape: the head digits Hd and the word X. *)
Definition regP (Hd : list nat) (X : list ps) : list rt := enc ((2 :: Hd) ++ dg X ++ [0]).
Definition pinc (x : ps) : ps := match x with pA => pB | pB => pBp | pC => pD | pD => pDp | y => y end.
Definition pre (x : ps) : ps := match x with pDp => pA | y => y end.
Definition cy (x : ps) : bool := match x with pDp => true | _ => false end.
Lemma dg_app u v : dg (u ++ v) = dg u ++ dg v.
Proof. induction u as [|x u IH]; cbn; [reflexivity|]. rewrite IH, app_assoc. reflexivity. Qed.
(* A ROUND ON LETTERS, from the last letter on: the word, a carry out of it, and whether the whole word was read. A mark B' stops the head. *)
Fixpoint rnd (w : list ps) : list ps * bool * bool :=
  match w with
  | [] => ([], true, true)
  | pBp :: v => (pC :: v, false, false)
  | x :: v => let '(v', c, e) := rnd v in ((if c then pinc (pre x) else pre x) :: v', cy x, e)
  end.
Lemma rnd_cons x w : x <> pBp -> rnd (x :: w) = let '(w', c, e) := rnd w in ((if c then pinc (pre x) else pre x) :: w', cy x, e).
Proof. intro H. destruct x; try congruence; reflexivity. Qed.
Lemma rnd_len w : length (fst (fst (rnd w))) = length w.
Proof. induction w as [|x w IH]; [reflexivity|]. destruct x; cbn [rnd]; try reflexivity; destruct (rnd w) as [[w' c] e]; cbn [fst length] in *; rewrite IH; reflexivity. Qed.
(* The round itself and its carry. *)
Definition rw (w : list ps) : list ps := fst (fst (rnd w)).
Definition cyo (w : list ps) : bool := snd (fst (rnd w)).
Lemma rw_cons x s : x <> pBp -> rw (x :: s) = (if cyo s then pinc (pre x) else pre x) :: rw s.
Proof. intro H. unfold rw, cyo. rewrite (rnd_cons x s H). destruct (rnd s) as [[? ?] ?]. reflexivity. Qed.
Lemma cyo_cons x s : x <> pBp -> cyo (x :: s) = cy x.
Proof. intro H. unfold cyo. rewrite (rnd_cons x s H). destruct (rnd s) as [[? ?] ?]. reflexivity. Qed.
Fixpoint Lp (p : nat) : nat := match p with O => 1 | S p' => 4 * Lp p' + 1 end.
(* The same number in N and in Z. Both are only written differently, so lia sees one number. *)
Notation LpN p := (N.of_nat (Lp p)).
Notation aL p := (Z.of_nat (Lp p)).
Lemma Lp_ge p : 4 * p + 1 <= Lp p.
Proof. induction p as [|p IH]; cbn [Lp]; lia. Qed.
Lemma Lp_S p : Lp (S p) = 4 * Lp p + 1.
Proof. reflexivity. Qed.
Lemma Lp_mono p q : p <= q -> Lp p <= Lp q.
Proof. induction 1 as [|q H IH]; [lia|]. rewrite Lp_S. lia. Qed.
Definition plo (x : ps) : nat := match x with pA | pC => 0 | pB | pD => 1 | _ => 2 end.
Definition phi_ (x : ps) : nat := match x with pA | pB | pBp => 1 | _ => 0 end.
Definition tailOf (lo : nat) : tailT := match lo with O => t11 | 1 => t011 | _ => t0011 end.
Definition vtail (w : list ps) : tailT := tailOf (plo (last w pA)).
Lemma pdig_hl x : pdig x = [phi_ x; plo x].
Proof. destruct x; reflexivity. Qed.
(* A register of the kind V has the low digit of its last letter in the tail; any other one ends with a digit 0 in front of the tail T.
   regD : the digits D and the word w behind them; tin : the tail. *)
Definition regD (v : bool) (D : list nat) (w : list ps) : list nat := D ++ if v then dg (removelast w) ++ [phi_ (last w pA)] else dg w ++ [0].
(* The initial digit d is 1 if the head is absent. Its bank is then zero.
   In both conventions the final carry changes d from 1 to 2. *)
Definition lead h d := match h with 0 => [S d] | _ => [2;d] end.
Definition tin (v : bool) (T : tailT) (w : list ps) : tailT := if v then vtail w else T.
Definition inOK (v : bool) (T : tailT) (w : list ps) : Prop := if v then w <> [] else T = tE \/ T = t1.

(** ** register_words: The words of a size, counted from the last one, and the letters of each of them. *)
Local Open Scope sym_scope.
Definition flat (X : list rt) : list Sym := flat_map rc X.
Lemma rs_flat X r : rs X r = flat X *> r.
Proof. induction X as [|x X IH]; cbn [rs flat flat_map]; [reflexivity|]. rewrite IH, Str_app_assoc. reflexivity. Qed.
Local Open Scope nat_scope.
(* THE WORDS OF A SIZE, counted from the last one. The last word has one more round behind it than the last word of the next lower size. Each round
   leads to the next word from the end. *)
Fixpoint WP (p : nat) : list ps := match p with O => [] | S q => rw (pDp :: WP q) end.
Lemma last_len p : length (WP p) = p.
Proof. induction p as [|p IH]; [reflexivity|]. exact (eq_trans (rnd_len (pDp :: WP p)) (f_equal S IH)). Qed.
(* The n-th word from the end *)
Definition topWord (p n : nat) : list ps := Nat.iter (n - 1) rw (WP p).
Lemma top_len p n : length (topWord p n) = p.
Proof. unfold topWord. induction (n - 1) as [|k IH]; [apply last_len|exact (eq_trans (rnd_len _) IH)]. Qed.
Lemma top_next p n : 1 <= n -> topWord p (S n) = rw (topWord p n).
Proof. destruct n as [|n]; [lia|]. intros _. unfold topWord. rewrite !Nat.sub_succ, !Nat.sub_0_r. reflexivity. Qed.
(* THE LETTERS OF THE n-TH WORD. It is a letter x in front of the m-th word of the next lower size. Each letter stands for a share of the places;
   l is the number of words of the lower size. Behind a mark there is only the last word, and behind pA every other one. *)
Definition share (l : Z) (x : ps) : Z :=
  match x with pA => -1 | pB => l - 1 | pBp => 2 * l - 1 | pC => 2 * l | pD => 3 * l | pDp => 4 * l end.
Definition mayStand (x : ps) (m : nat) : Prop := match x with pDp | pBp => m = 1 | pA => 2 <= m | _ => True end.
(* A register carries at its first word only, and the last word follows. *)
Definition turnsOver p := forall n, 1 <= n <= Lp p -> cyo (topWord p n) = (n =? Lp p) /\ rw (topWord p n) = topWord p (if n =? Lp p then 1 else S n).
Lemma letter_of p : turnsOver p -> forall n, 1 <= n <= Lp (S p) ->
  exists x m, topWord (S p) n = x :: topWord p m /\ 1 <= m <= Lp p /\ mayStand x m /\ Z.of_nat n = (share (aL p) x + Z.of_nat m)%Z.
Proof.
  intro T. pose proof (Lp_ge p) as G.
  assert (Step : forall x m, x <> pBp -> 1 <= m <= Lp p ->
    rw (x :: topWord p m) = (if m =? Lp p then pinc (pre x) else pre x) :: topWord p (if m =? Lp p then 1 else S m)).
  { intros x m N M. destruct (T m M) as [C R]. rewrite rw_cons, C, R by exact N. reflexivity. }
  induction n as [|n IH]; intro B; [lia|]. destruct n as [|n].
  - change (topWord (S p) 1) with (rw (pDp :: topWord p 1)). rewrite Step by (try discriminate; lia).
    destruct (Nat.eqb_spec 1 (Lp p)); eexists _, _; (split; [reflexivity|]); cbn [share pre pinc mayStand]; lia.
  - destruct (IH ltac:(lia)) as (x & m & E & M & A & N). rewrite top_next, E by lia. clear IH E. cbn [Lp] in B.
    destruct (ps_eq_dec x pBp) as [->|X]; [exists pC, m; split; [reflexivity|]; cbn [share mayStand] in *; lia|].
    rewrite Step by assumption. destruct (Nat.eqb_spec m (Lp p)), x; try congruence; cbn [share mayStand pre pinc] in *; try lia;
      eexists _, _; (split; [reflexivity|]); cbn [share mayStand]; lia.
Qed.
Lemma turns_over p : turnsOver p.
Proof.
  induction p as [|p IH]; intros n B; [replace n with 1 by (cbn in B; lia); split; reflexivity|].
  destruct (letter_of p IH n B) as (x & m & E & M & A & N). destruct (Nat.eqb_spec n (Lp (S p))) as [->|D].
  - cbn [Lp] in N, B. destruct x; cbn [share mayStand] in *; try lia. subst m. rewrite E, cyo_cons by discriminate. split; reflexivity.
  - split; [|symmetry; apply top_next; lia]. rewrite E. cbn [Lp] in D. destruct x; cbn [share mayStand] in *; first [reflexivity|rewrite cyo_cons by discriminate; reflexivity|lia].
Qed.
Lemma word_front p x m n : 1 <= m <= Lp p -> mayStand x m -> Z.of_nat n = (share (aL p) x + Z.of_nat m)%Z -> topWord (S p) n = x :: topWord p m.
Proof.
  intros M A N. destruct (letter_of p (turns_over p) n ltac:(destruct x; cbn [Lp share mayStand] in *; lia)) as (y & k & E & K & C & Q). rewrite E.
  assert (S : y = x /\ k = m) by (destruct x, y; cbn [share mayStand] in *; first [split; [reflexivity|lia]|exfalso; lia]). destruct S as [-> ->]. reflexivity.
Qed.
(* A word of the next size, n places from its end, is A and the word n+1 places from the end of this size. *)
Lemma top_front p n : 1 <= n < Lp p -> topWord (S p) n = pA :: topWord p (S n).
Proof. intro H. apply word_front; cbn [share mayStand]; lia. Qed.
Fixpoint dsum (D : list nat) : nat := match D with [] => 0 | d :: D' => d + dsum D' end.

(** ** register_size: The number of words of p letters as a power of four, and the word of a register one letter longer. *)
Local Open Scope sym_scope.
(* THE POWER OF FOUR that measures a size q. The name is sealed, so lia and cbn see one letter; p4_eq opens it. *)
Definition p4 (q : nat) : Z := (4 ^ Z.of_nat q)%Z.
Lemma p4_eq q : p4 q = (4 ^ Z.of_nat q)%Z. Proof. reflexivity. Qed.
#[global] Opaque p4.
Lemma fourS q : p4 (S q) = (4 * p4 q)%Z.
Proof. rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma four_pos q : (0 < p4 q)%Z.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg; lia. Qed.
Lemma p4plus p q : p4 (p + q)%nat = (p4 p * p4 q)%Z.
Proof. rewrite !p4_eq, Nat2Z.inj_add, Z.pow_add_r by lia. reflexivity. Qed.
Lemma compare_p4 p q : (p <= q)%nat -> (p4 p <= p4 q)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r; lia. Qed.
Lemma scale_p4 n p q : (n+p<=q)%nat -> (4^Z.of_nat n*p4 p<=p4 q)%Z.
Proof. intro H. rewrite <-p4_eq,<-p4plus. exact (compare_p4 _ _ H). Qed.
Lemma seven_sizes p q : (p+7<=q)%nat -> (16384*p4 p<=p4 q)%Z.
Proof. intro H. exact (scale_p4 7 p q ltac:(lia)). Qed.
Lemma p4_div p q : (p <= q)%nat -> exists t, p4 q = (t * p4 p)%Z.
Proof. intro H. exists (p4 (q - p)). rewrite <- p4plus. f_equal. lia. Qed.
Lemma p4_pred q : (1 <= q)%nat -> p4 q = (4 * p4 (q - 1))%Z.
Proof. intro H. rewrite <- fourS. f_equal. lia. Qed.
Lemma pow4_lin n : (3 * Z.of_nat n + 1 <= p4 n)%Z.
Proof. induction n as [|n IH]; [change (p4 0) with 1%Z; lia|]. rewrite fourS. lia. Qed.
(* THE LAW OF L: the number of words of p letters. *)
Lemma Lp_Z p : (3 * aL p = p4 (S p) - 1)%Z.
Proof. induction p as [|p IH]; [reflexivity|]. rewrite fourS. cbn [Lp]. lia. Qed.
Lemma L_A p : (3 * aL p = 4 * p4 p - 1)%Z.
Proof. rewrite <- fourS. apply Lp_Z. Qed.
(* The size as a number to count with: Lp itself counts in ones. *)
Lemma L_power p : aL p = ((4 * p4 p - 1) / 3)%Z.
Proof. pose proof (L_A p). lia. Qed.

(** ** word_block: The cells of a word, and the charge of the n-th word from the end. *)
Definition ccl (x : ps) : N := match x with pA => 1 | pB => 2 | pBp => 3 | pC => 0 | pD => 1 | pDp => 2 end.
Fixpoint cellsW (w : list ps) : N := match w with [] => 0 | x :: v => ccl x + cellsW v end.
Local Open Scope nat_scope.
Lemma dg_len' w : length (dg w) = 2 * length w.
Proof. induction w as [|x w IH]; [reflexivity|]. cbn [dg]. rewrite length_app, IH. destruct x; cbn; lia. Qed.
Lemma dsum_app A B : dsum (A ++ B) = dsum A + dsum B.
Proof. induction A as [|a A IH]; [reflexivity|]. cbn [app dsum]. rewrite IH. lia. Qed.
(* Each letter contributes its digit sum. *)
Lemma dg_sum w : dsum (dg w) = N.to_nat (cellsW w).
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [dg cellsW]. rewrite dsum_app, IH.
  destruct x; cbn [pdig dsum ccl]; lia.
Qed.
Local Open Scope N_scope.
(* The c-th word from the end sets the price of its entire register.
   Prepending an A raises the size by one and lowers c by one. *)
Definition topCost (c p:nat) : Z :=
  (2*Z.of_nat p+3*Z.of_nat c-1+Z.of_N (cellsW (topWord p c)))%Z.
(* The last word sets the threshold. A register short of its life
   by more than this amount keeps its size at a marker. *)
Definition Tthr := topCost 1.
Lemma cellsW_le w : (cellsW w <= 3 * N.of_nat (length w))%N.
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
Lemma cost_range c p :
  (2*Z.of_nat p+3*Z.of_nat c-1 <= topCost c p <= 5*Z.of_nat p+3*Z.of_nat c-1)%Z.
Proof. unfold topCost. pose proof (cellsW_le (topWord p c)) as C. rewrite top_len in C. lia. Qed.
Lemma cellsW_app u v : cellsW (u ++ v) = cellsW u + cellsW v.
Proof. induction u as [|x u IH]; cbn [app cellsW]; lia. Qed.
Definition pairOf (t : N) : ps := if t =? 0 then pD else if t =? 1 then pC else if t =? 2 then pB else pA.
(* A fresh register of size P: the head digit 0 and the word wFresh P. A blocked fall ends in one, and a dropped marker leaves one. *)
Definition wFresh (P : nat) : list ps := topWord P 3.
(* It stands just behind the left tape l, in front of r. *)
Definition launch P l r := cfgR l 2 (regP [0%nat] (wFresh P)) r.

(** ** word_value: The value of a word, the law of one round, and the blanks that the round reads. *)
Local Open Scope Z_scope.
(* The value of a word and the law of one round. *)
Definition edg (x : ps) : Z :=
  match x with pA => 3 | pB => 2 | pBp => 1 | pC => 1 | pD => 0 | pDp => -1 end.
Definition Ew (w : list ps) : Z := 4 * fold_left (fun a x => 4 * a + edg x) w 0.
(* A line that lies below 4^n0 with its slope stays below the powers of 4. *)
Lemma line_below a b n0 n : a <= p4 n0 -> a * Z.of_nat n0 + b <= p4 n0 -> (n0 <= n)%nat -> a <= p4 n /\ a * Z.of_nat n + b <= p4 n.
Proof. intros A L H. induction H as [|n H IH]; [exact (conj A L)|]. rewrite fourS. pose proof (four_pos n). lia. Qed.
Lemma Ew_app u v : Ew (u ++ v) = p4 (length v) * Ew u + Ew v.
Proof.
  unfold Ew. rewrite fold_left_app. set (f := fun a x => 4 * a + edg x).
  assert (H : forall a b, fold_left f v a - fold_left f v b = p4 (length v) * (a - b)).
  { induction v as [|x v IH]; intros a b; cbn [length fold_left]; [change (p4 0) with 1; ring|]. rewrite IH, fourS. unfold f. ring. }
  specialize (H (fold_left f u 0) 0). lia.
Qed.
Lemma Ew_cons x v : Ew (x :: v) = edg x * p4 (S (length v)) + Ew v.
Proof. change (Ew (x :: v)) with (Ew ([x] ++ v)). rewrite Ew_app, fourS. change (Ew [x]) with (4 * edg x). ring. Qed.
Lemma Ew_range w : 4 - p4 (S (length w)) <= 3 * Ew w /\ Ew w <= p4 (S (length w)) - 4.
Proof.
  induction w as [|x v IH]; [split; exact (Z.le_refl 0)|]. rewrite Ew_cons. cbn [length]. rewrite (fourS (S (length v))).
  destruct x; cbn [edg]; lia.
Qed.
(* THE LAW OF ONE ROUND. It lowers the value by the cells read, 4 or none, and a carry adds one bank; three cells go to the left. *)
Theorem rnd_law w : forall w' c e, rnd w = (w', c, e) ->
  length w' = length w /\ Ew w' = Ew w - 4 * Z.b2z e + Z.b2z c * p4 (S (length w)) /\ (cellsW w' + N.b2n c + 3 = cellsW w + 4 * N.b2n e)%N.
Proof.
  induction w as [|x v IH]; intros w' c e H; [injection H as <- <- <-; repeat split|].
  destruct (ps_eq_dec x pBp) as [->|N]; [injection H as <- <- <-; rewrite !Ew_cons; cbn [length edg cellsW ccl Z.b2z N.b2n]; repeat split; lia|].
  rewrite rnd_cons in H by exact N. destruct (rnd v) as [[v2 c2] e2]. destruct (IH _ _ _ eq_refl) as (L & V & C). injection H as <- <- <-.
  rewrite !Ew_cons. cbn [length cellsW]. rewrite L, V, (fourS (S (length v))). clear IH L V. split; [reflexivity|].
  destruct x, c2; try congruence; cbn [pre pinc cy edg ccl Z.b2z N.b2n] in *; lia.
Qed.
Lemma Ew_mod4 w : exists k, Ew w = 4 * k.
Proof. unfold Ew. eexists. reflexivity. Qed.
Local Open Scope nat_scope.
(* The blanks that the round reads. *)
Notation takes w := (if snd (rnd w) then 4 else 0)%nat.
(* WHAT A REGISTER of size P leaves when it overflows, and what stands there while it is stopped: seven ones, the last word without
   head digits, and the tail. The register is given by v (V register or not) and its tail T, the blank tape behind it by r. Without the tail the word
   of the kinds KE and K1 is WOv P. *)
Definition stop_tape v T P (r : side) : side := [S1]^^7 *> rs (enc (regD v [] (WP P))) (tc (tin v T (WP P)) *> r).
Definition WOv (Pb : nat) : list Sym := [S1;S1;S1;S1;S1;S1;S1] ++ flat (enc (dg (WP Pb) ++ [0])).
Lemma stop_cells T P r : stop_tape false T P r = WOv P *> tc T *> r.
Proof. unfold WOv. rewrite Str_app_assoc, <- rs_flat. reflexivity. Qed.
(* One round leads to the next word from the end, and the blanks that it reads are the difference of the two charges. *)
Theorem top_round p n : 1 <= n < Lp p -> let w := topWord p n in
  rnd w = (topWord p (S n), false, snd (rnd w)) /\ (Z.of_nat (takes w) = topCost (S n) p - topCost n p)%Z.
Proof.
  intros H w. destruct (turns_over p n ltac:(lia)) as [C R]. replace (n =? Lp p) with false in C, R by (symmetry; apply Nat.eqb_neq; lia). fold w in C, R.
  unfold topCost. fold w. rewrite <- R. unfold rw, cyo in *. destruct (rnd w) as [[u c] e] eqn:E. cbn [fst snd] in *. subst c. split; [reflexivity|].
  destruct (rnd_law _ _ _ _ E) as (_ & _ & D). destruct e; cbn [N.b2n] in D; lia.
Qed.

(** ** digit_pass: One pass of the head over a word whose digits may be too large, as an operation on the list of digits. *)
Inductive dres := DTurn (D' : list nat) | DEnd (K : list nat) | DFail.
(* At a turn, rev_append restores the stack in front of the unread digits in one pass. *)
Fixpoint dsc (K D : list nat) : dres :=
  match D with
  | [] => DEnd K
  | d :: D' =>
    if d <=? 1 then dsc (d :: K) D' else
    match K with
    | p :: K' =>
      if 1 <=? p then DTurn (rev_append K' ((p - 1) :: (d - 2) :: D'))
      else match K' with
           | pp :: K'' => if d <=? 3 then dsc ((d - 2) :: 1 :: S pp :: K'') D'
                          else DTurn (rev_append K'' (S pp :: 0 :: (d - 4) :: D'))
           | [] => DFail
           end
    | [] => DFail
    end
  end.
(* The whole pass over D from the stack K: the digits it leaves, and the blanks it reads at the end. *)
Definition dfull (K D : list nat) : option (list nat * nat) :=
  match dsc K D with
  | DTurn D' => Some (D', 0)
  | DEnd (S f :: K) => Some (rev (f :: K), 2)
  | DEnd (0 :: b :: K) => Some (rev (0 :: S b :: K), 4)
  | _ => None
  end.
Lemma dsc_app A : forall K B,
  dsc K (A ++ B) = match dsc K A with DEnd K2 => dsc K2 B | DTurn D' => DTurn (D' ++ B) | DFail => DFail end.
Proof.
  induction A as [|a A IH]; intros K B; [reflexivity|]. cbn [app dsc]. destruct (a <=? 1); [apply IH|].
  destruct K as [|p K']; [reflexivity|]. destruct (1 <=? p).
  - rewrite !rev_append_rev, <- app_assoc. reflexivity.
  - destruct K' as [|pp K'']; [reflexivity|]. destruct (a <=? 3); [apply IH|]. rewrite !rev_append_rev, <- app_assoc. reflexivity.
Qed.
(* A pass never looks at what lies under its own digits. *)
Lemma dsc_under K0 D : forall K, match dsc K D with
  | DEnd K' => dsc (K ++ K0) D = DEnd (K' ++ K0) | DTurn D' => dsc (K ++ K0) D = DTurn (rev K0 ++ D') | DFail => True end.
Proof.
  induction D as [|d D IH]; intro K; [reflexivity|]. cbn [dsc]. destruct (d <=? 1); [exact (IH (d :: K))|].
  destruct K as [|p K]; [exact I|]. cbn [app]. destruct (1 <=? p); [rewrite !rev_append_rev, rev_app_distr, <- app_assoc; reflexivity|].
  destruct K as [|pp K]; [exact I|]. cbn [app]. destruct (d <=? 3); [exact (IH ((d - 2) :: 1 :: S pp :: K))|rewrite !rev_append_rev, rev_app_distr, <- app_assoc; reflexivity].
Qed.
Notation dround := (dfull []).
Lemma dfull_under K0 D D' c : dfull [] D = Some (D', c) -> dfull K0 D = Some (rev K0 ++ D', c).
Proof.
  unfold dfull. pose proof (dsc_under K0 D []) as U. cbn [app] in U. intro E.
  destruct (dsc [] D) as [D1|[|[|f] [|b K]]|]; try discriminate; rewrite U; injection E as <- <-; cbn [app rev]; rewrite ?rev_app_distr, <- ?app_assoc; reflexivity.
Qed.
Lemma dsc_ne D : forall K K', K <> [] -> dsc K D = DEnd K' -> K' <> [].
Proof.
  induction D as [|d D IH]; intros K K' N E; cbn [dsc] in E; [injection E; intros <-; exact N|].
  destruct (d <=? 1); [refine (IH _ _ _ E); discriminate|]. destruct K as [|p [|pp K]]; [discriminate|destruct (1 <=? p); discriminate|].
  destruct (1 <=? p); [discriminate|]. destruct (d <=? 3); [refine (IH _ _ _ E); discriminate|discriminate].
Qed.
(* THE TAPE. The stack K stands on the tape with two cells more for each digit. On the way back every digit takes one from its right neighbour, so only the
   first one grows. *)
Definition sk (K : list nat) : list nat := map (fun x => 2 + x) K.
Lemma dt_S m X : dt (S m) ++ X = repeat Tp m ++ T1 :: X.
Proof. cbn [dt]. rewrite <- app_assoc. reflexivity. Qed.
Lemma dt_step d X r : rs (Tp :: dt (S d) ++ X) r = [S0;S0] *> rs (dt d ++ X) r.
Proof. destruct d as [|[|d]]; reflexivity. Qed.
Lemma st_turn_dt l L p d X r : CBr l ((3 + p) :: L) (Tp :: dt (S d) ++ X) r -[tm]->* CHr l L (repeat Tp p ++ T1 :: dt d ++ X) r.
Proof.
  pose proof (st_turn_end l L p (rs (dt d ++ X) r)) as Go. unfold CBr, CHr in *. rewrite dt_step. rewrite rs_repP in *. exact Go.
Qed.
Lemma st_merge_dt l L s d X r : CBr l (2 :: s :: L) (Tp :: dt (S d) ++ X) r -[tm]->* CBr l (3 :: S s :: L) (dt d ++ X) r.
Proof. unfold CBr. rewrite dt_step. exact (st_merge_end l L s (rs (dt d ++ X) r)). Qed.
Lemma walk_back K : forall p D l r, CHr l (sk K) (repeat Tp p ++ T1 :: enc D) r -[tm]->* CHr l [] (enc (inc_head (rev K ++ p :: D))) r.
Proof.
  induction K as [|k K IH]; intros p D l r; rewrite <- dt_S; [apply evstep_refl|]. eapply evstep_trans; [apply st_holer|].
  eapply evstep_trans; [exact (st_turn_dt l (sk K) k p (enc D) r)|]. cbn [rev]. rewrite <- app_assoc. exact (IH k (p :: D) l r).
Qed.
Lemma walk_back_end K l r : K <> [] -> CHr l (sk K) [Tp] r -[tm]->* CHr l [] (enc (inc_head (rev K))) r.
Proof.
  destruct K as [|k K]; [congruence|]. intros _. eapply evstep_trans; [apply st_holer|]. exact (evstep_trans _ _ _ _ (st_turn_end l (sk K) k r) (walk_back K k [] l r)).
Qed.
(* ONE PASS on the tape, from any stack. *)
Theorem pass_run D : forall K l r, match dsc K D with
  | DEnd K' => CBr l (sk K) (enc D) r -[tm]->* CBr l (sk K') [] r
  | DTurn D' => CBr l (sk K) (enc D) r -[tm]->* CHr l [] (enc (inc_head D')) r
  | DFail => True end.
Proof.
  induction D as [|d D IH]; intros K l r; [apply evstep_refl|].
  assert (Go : forall K1 R, CBr l (sk K) (enc (d :: D)) r -[tm]->* CBr l (sk K1) (enc D) r -> R = dsc K1 D -> match R with
    | DEnd K' => CBr l (sk K) (enc (d :: D)) r -[tm]->* CBr l (sk K') [] r
    | DTurn D' => CBr l (sk K) (enc (d :: D)) r -[tm]->* CHr l [] (enc (inc_head D')) r | DFail => True end).
  { intros K1 R H ->. specialize (IH K1 l r). destruct (dsc K1 D); try exact I; exact (evstep_trans _ _ _ _ H IH). }
  destruct d as [|[|d]]; [exact (Go (0 :: K) _ (st_T0r _ _ _ _) eq_refl)|exact (Go (1 :: K) _ (st_T1r _ _ _ _) eq_refl)|]. cbn [dsc Nat.leb].
  destruct K as [|[|p] K]; [exact I| |cbn [Nat.leb Nat.sub]; rewrite !Nat.sub_0_r, rev_append_rev; exact (evstep_trans _ _ _ _ (st_turn_dt l (sk K) p d _ r) (walk_back K p (d :: D) l r))].
  destruct K as [|pp K]; [exact I|]. pose proof (st_merge_dt l (sk K) (2 + pp) d (enc D) r) as M.
  destruct d as [|[|e]]; [exact (Go (0 :: 1 :: S pp :: K) _ (evstep_trans _ _ _ _ M (st_T0r _ _ _ _)) eq_refl)|exact (Go (1 :: 1 :: S pp :: K) _ (evstep_trans _ _ _ _ M (st_T1r _ _ _ _)) eq_refl)|].
  cbn [Nat.leb Nat.sub]. rewrite Nat.sub_0_r, rev_append_rev. eapply evstep_trans; [exact M|]. eapply evstep_trans; [apply (st_turn_dt l _ 0 e)|].
  pose proof (walk_back (S pp :: K) 0 (e :: D) l r) as Q. cbn [rev] in Q. rewrite <- app_assoc in Q. exact Q.
Qed.
(* A successful round says how the machine returns. The only calculation
   of the new digits and of the blanks read is dfull. *)
Definition sweep K D T D' T' c := forall l r,
  CBr l (sk K) (enc D) (tc T *> [S0]^^c *> r) -[tm]->* CHr l [] (enc D') (tc T' *> r).
Definition roundT D T D' T' c := match D with 2 :: ds => sweep [1] ds T D' T' c | _ => False end.
Theorem roundT_sound D T D' T' c l n r : roundT D T D' T' c ->
  cfgR l n (enc D) (tc T *> [S0]^^c *> r) -[tm]->+ cfgR l (3 + n) (enc D') (tc T' *> r).
Proof.
  destruct D as [|[|[|[|d]]] D]; try contradiction. intro H.
  exact (progress_evstep_trans _ _ _ _ (st_gadgetr l n (enc D) _) (H (base l (3+n)) r)).
Qed.
(* The stack of a register whose first digit 2 has been read, and the pass that ends on it *)
Definition stkL (K : list nat) : list nat := sk (K ++ [1]).
(* The walk back over the digits of a register that has made its pass *)
Lemma walk_digits D l r : CHr (ls l (stkL (rev D))) [] [Tp] r -[tm]->* CHr l [] (enc (2 :: D)) r.
Proof.
  pose proof (walk_back_end (rev D ++ [1]) l r ltac:(destruct (rev D); discriminate)) as Q. rewrite rev_app_distr, rev_involutive in Q. exact Q.
Qed.
Lemma touch_walk D K l n R c : dsc [] D = DEnd K -> CBr (base l (3 + n)) (stkL K) [] R -[tm]->* c -> cfgR l n (enc (2 :: D)) R -[tm]->+ c.
Proof.
  intros E W. eapply progress_evstep_trans; [exact (st_gadgetr l n (enc D) R)|]. eapply evstep_trans; [|exact W].
  pose proof (dsc_under [1] D []) as U. pose proof (pass_run D [1] (base l (3 + n)) R) as P. rewrite E in U. cbn [app] in U. rewrite U in P. exact P.
Qed.
(* With no digits in the tail the pass reads two blanks for a turn,
   or four for a merge followed by a turn. A turn inside D reads none. *)
Lemma pass_side K D D' c T : c = 0 \/ T = tE \/ T = t1 -> dfull K D = Some (D', c) -> sweep K D T (inc_head D') T c.
Proof.
  intros HT H l r. pose proof (pass_run D K l (tc T *> [S0]^^c *> r)) as P. unfold dfull in H.
  destruct (dsc K D) as [D1|[|[|f] K1]|]; try discriminate; [injection H as <- <-;exact P| |].
  all: eapply evstep_trans; [exact P|].
  - destruct K1 as [|b K1]; [discriminate|]. injection H as <- <-.
    destruct HT as [F|[->| ->]]; [discriminate| |].
    + exact (evstep_trans _ _ _ _ (st_merge_end l (sk K1) (2+b) _) (evstep_trans _ _ _ _ (st_turn_end l (sk (S b::K1)) 0 r) (walk_back (S b::K1) 0 [] l r))).
    + exact (evstep_trans _ _ _ _ (st_merge1 l (sk K1) (2+b) _) (evstep_trans _ _ _ _ (st_turn1 l (sk (S b::K1)) 0 r) (walk_back (S b::K1) 0 [] l _))).
  - injection H as <- <-. destruct HT as [F|[->| ->]]; [discriminate| |].
    + exact (evstep_trans _ _ _ _ (st_turn_end l (sk K1) f r) (walk_back K1 f [] l r)).
    + exact (evstep_trans _ _ _ _ (st_turn1 l (sk K1) f r) (walk_back K1 f [] l _)).
Qed.
(* A V tail stores the last pair [lo,0]. Run the same pass, splitting
   the last pair back out of its answer. *)
Lemma pass_tail K B lo D' c : lo <= 2 -> dfull K (B ++ [lo; 0]) = Some (D', c) ->
  exists B' lo', D' = B' ++ [lo'; 0] /\ lo' <= 2 /\ (K <> [] -> sweep K B (tailOf lo) (inc_head B') (tailOf lo') c).
Proof.
  intros Hl H. unfold dfull in H. rewrite dsc_app in H.
  pose proof (fun l r => pass_run B K l (tc (tailOf lo) *> [S0]^^c *> r)) as P.
  destruct (dsc K B) as [D1|K1|] eqn:E; [injection H as <- <-;exists D1,lo;auto| |discriminate].
  pose proof (fun N => dsc_ne _ _ _ N E) as N1. destruct lo as [|[|[|lo]]]; [| | |lia].
  - injection H as <- <-. exists (rev K1),1. split; [cbn [rev];rewrite <-app_assoc;reflexivity|]. split; [lia|]. intros N l r.
    exact (evstep_trans _ _ _ _ (P l r) (evstep_trans _ _ _ _ (st_end11 _ _ _) (walk_back_end K1 _ _ (N1 N)))).
  - injection H as <- <-. exists (rev K1),2. split; [cbn [rev];rewrite <-app_assoc;reflexivity|]. split; [lia|]. intros N l r.
    exact (evstep_trans _ _ _ _ (P l r) (evstep_trans _ _ _ _ (st_end011 _ _ _) (walk_back_end K1 _ _ (N1 N)))).
  - destruct K1 as [|[|p] K1]; [discriminate|destruct K1 as [|b K1]; [discriminate|]|cbn [dsc Nat.leb Nat.sub] in H; rewrite Nat.sub_0_r in H]; injection H as <- <-;
      [exists (rev (1 :: S b :: K1)), 1|exists (rev (p :: K1)), 0];
      (split; [cbn [rev]; rewrite ?rev_append_rev, <- !app_assoc; reflexivity|split; [lia|intros _ l r; eapply evstep_trans; [exact (P l r)|]]]).
    + exact (evstep_trans _ _ _ _ (st_merge_end _ _ _ _) (evstep_trans _ _ _ _ (st_end11 _ _ _) (walk_back_end (1 :: S b :: K1) _ _ ltac:(discriminate)))).
    + exact (evstep_trans _ _ _ _ (st_turn_end l (sk K1) p _) (walk_back K1 p [] l _)).
Qed.
(* The same digits for both kinds: V has the last two in its tail. *)
Definition bodyD (v : bool) (B : list nat) lo := if v then B ++ [lo; 0] else B.
Definition tipD (v : bool) T lo := if v then tailOf lo else T.
Lemma bodyD_app v D B lo : bodyD v (D ++ B) lo = D ++ bodyD v B lo.
Proof. destruct v; [symmetry; apply app_assoc|reflexivity]. Qed.
(* THE ROUND OF EITHER KIND is the pass over all its digits. *)
Theorem kind_round v T B lo B' lo' c : (v = true \/ c = 0 \/ T = tE \/ T = t1) -> lo <= 2 -> dfull [1] (bodyD v B lo) = Some (bodyD v B' lo', c) ->
  roundT (2 :: B) (tipD v T lo) (inc_head B') (tipD v T lo') c.
Proof.
  intros HT Hl E. cbn [roundT]. destruct v; cbn [bodyD tipD] in *.
  - destruct (pass_tail _ _ _ _ _ Hl E) as (B2 & lo2 & A & _ & R).
    change (B' ++ [lo'] ++ [0] = B2 ++ [lo2] ++ [0]) in A. rewrite !app_assoc in A. apply app_inv_tail, app_inj_tail in A as [<- <-]. apply R. discriminate.
  - exact (pass_side [1] _ _ c T ltac:(destruct HT; [discriminate|assumption]) E).
Qed.
Lemma word_form v w : (v = true -> w <> []) -> {B & {lo | dg w ++ [0] = bodyD v B lo /\ lo <= 2 /\ (forall D, regD v D w = D ++ B) /\ forall T, tin v T w = tipD v T lo} }.
Proof.
  intro N. destruct v; [|exists (dg w ++ [0]), 0; repeat split; lia]. destruct (exists_last (N eq_refl)) as (u & y & ->). exists (dg u ++ [phi_ y]), (plo y).
  unfold regD, tin, vtail. rewrite removelast_last, last_last, dg_app. cbn [dg bodyD]. rewrite app_nil_r, pdig_hl, <- !app_assoc. repeat split. destruct y; cbn; lia.
Qed.
(* A ROUND OF LETTERS is the pass over their digits. B' turns it. Every other letter hands its carry to the left and leaves a low digit that can take one
   from the right. The carry out of the word goes into the digit b in front of it. *)
Theorem word_pass w : forall b K, dfull (b :: K) (dg w ++ [0]) = let '(w', c, e) := rnd w in Some (rev K ++ Nat.b2n c + b :: dg w' ++ [0], if e then 4 else 0).
Proof.
  unfold dfull. induction w as [|x w IH]; intros b K; [cbn; rewrite <- app_assoc; reflexivity|].
  destruct x; cbn [dg pdig app dsc Nat.leb Nat.sub rnd]; try (rewrite IH; destruct (rnd w) as [[w' []] e]); rewrite ?rev_append_rev;
    cbn [rev dg pdig pre pinc cy Nat.b2n Nat.add]; rewrite <- ?app_assoc; reflexivity.
Qed.
(* So it is the round of letters on the tape, for either physical prefix. *)
Theorem letter_round v T h a w : a <= 1 -> 1 <= h + a -> inOK v T w ->
  let '(w', c, e) := rnd w in roundT (regD v (lead h a) w) (tin v T w) (regD v (lead h (Nat.b2n c + a)) w') (tin v T w') (if e then 4 else 0).
Proof.
  intros A H HT. pose proof (rnd_len w) as L. pose proof (word_pass w) as P. destruct (rnd w) as [[w' c] e]. cbn [fst] in L.
  destruct (word_form v w) as (B & lo & E & Hl & R & S); [intros ->; exact HT|].
  destruct (word_form v w') as (B' & lo' & E' & _ & R' & S'); [intros -> ->; destruct w; [exact (HT eq_refl)|discriminate L]|].
  rewrite R, R', S, S'. rewrite E, E' in P. assert (T1 : v = true \/ (if e then 4 else 0) = 0 \/ T = tE \/ T = t1) by (destruct v; auto).
  destruct h.
  - replace a with 1 in * by lia. refine (kind_round v T _ _ ([_] ++ B') _ _ T1 Hl _). rewrite bodyD_app. exact (P 1 []).
  - refine (kind_round v T ([a] ++ B) _ ([1; _] ++ B') _ _ T1 Hl _). rewrite !bodyD_app. refine (eq_trans _ (P a [1])). destruct a as [|[|a]]; [reflexivity|reflexivity|lia].
Qed.

(** ** digit_sum: A pass that turns lowers the digit sum by three. A pass that reaches the end leaves its last two digits as bits. *)
(* THE TWO SUMS of a stack, whose top is the last digit. They are its value and the distance of the value from the top. *)
Definition digitStep (x : Z * Z) (d : nat) : Z * Z := (Z.of_nat d + 2 * snd x, 1 - Z.of_nat d + 2 * fst x)%Z.
Fixpoint st (K : list nat) : Z * Z := match K with [] => (0, 0)%Z | d :: K' => digitStep (st K') d end.
(* No sum is ever negative. A new digit can only spoil the second one. *)
Fixpoint AK (K : list nat) : Prop := match K with [] => True | d :: K' => (0 <= snd (st K))%Z /\ AK K' end.
(* totals : the sums of written digits as numbers; crunch : conditions on digits and their sums, by linear arithmetic *)
Ltac totals := cbn [rev app st AK] in *; unfold digitStep in *; cbn [fst snd Z.of_nat Pos.of_succ_nat Pos.succ] in *.
Ltac crunch := totals; repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; first [assumption|lia].
(* A register is read from its first digit, so its sums are those of the digits in reverse. *)
Notation fin D := (st (rev D)).
Notation Inv D := (AK (rev D)).
Definition fs (D : list nat) : Z := fst (fin D).
Lemma unzip (K D : list nat) : rev (rev_append K D) = rev D ++ K.
Proof. rewrite rev_append_rev, rev_app_distr, rev_involutive. reflexivity. Qed.
(* The digits above a stack see only its sums. *)
Lemma st_app A K K2 : st K2 = st K -> st (A ++ K2) = st (A ++ K).
Proof. intro E. induction A as [|a A IH]; [exact E|]. cbn [app st]. rewrite IH. reflexivity. Qed.
Lemma AK_app A K : AK (A ++ K) -> AK K /\ forall K2, AK K2 -> st K2 = st K -> AK (A ++ K2).
Proof.
  induction A as [|a A IH]; [auto|]. intros [H HA]. destruct (IH HA) as [T G]. split; [exact T|]. intros K2 H2 E.
  split; [pose proof (st_app (a :: A) _ _ E) as Q; cbn [app] in Q; rewrite Q; exact H|exact (G K2 H2 E)].
Qed.
Lemma st_turn K' p d : 2 <= d -> 1 <= p -> st ((d - 2) :: (p - 1) :: K') = st (d :: p :: K').
Proof. intros. cbn [st]. unfold digitStep. cbn [fst snd]. f_equal; lia. Qed.
(* A digit is carried over an empty one: two of its units put 1 there (p = 1), and four put nothing (p = 0). *)
Lemma st_carry K'' pp d e p : e + 4 = d + 2 * p -> st (e :: p :: S pp :: K'') = st (d :: 0 :: pp :: K'').
Proof. intros. cbn [st]. unfold digitStep. cbn [fst snd]. f_equal; lia. Qed.
(* The two sums of a digit string: together they are fixed by the length alone. *)
Lemma sums K : AK K -> (0 <= fst (st K) /\ 0 <= snd (st K) /\ fst (st K) + snd (st K) + 1 = 2 ^ Z.of_nat (length K))%Z.
Proof.
  induction K as [|d K IH]; [cbn; lia|]. intros [H A]. destruct (IH A) as (F & S & E).
  cbn [length]. rewrite Nat2Z.inj_succ, Z.pow_succ_r, <- E by lia. totals. lia.
Qed.
Lemma dsum_rev K : dsum (rev K) = dsum K.
Proof. induction K as [|a K IH]; [reflexivity|]. cbn [rev dsum]. rewrite dsum_app, IH. cbn [dsum]. lia. Qed.
(* THE LAW OF A PASS, for any digits. A pass that turns takes three off the digit sum and one that reaches the end keeps it.
   The number of digits and the two sums stay. *)
Lemma dsc_law D : forall K, match dsc K D with
  | DTurn D1 => dsum D1 + 3 = dsum K + dsum D /\ length D1 = length K + length D /\ fin D1 = st (rev D ++ K)
  | DEnd K1 => dsum K1 = dsum K + dsum D /\ length K1 = length K + length D /\ st K1 = st (rev D ++ K)
  | DFail => True end.
Proof.
  induction D as [|d D IH]; intro K; [cbn [dsc dsum length]; repeat split; lia|]. cbn [dsc rev]. rewrite <- app_assoc.
  assert (GO : forall K2, dsum K2 = dsum K + d -> length K2 = S (length K) -> st K2 = st (d :: K) -> match dsc K2 D with
    | DTurn D1 => dsum D1 + 3 = dsum K + (d + dsum D) /\ length D1 = length K + S (length D) /\ fin D1 = st (rev D ++ d :: K)
    | DEnd K1 => dsum K1 = dsum K + (d + dsum D) /\ length K1 = length K + S (length D) /\ st K1 = st (rev D ++ d :: K) | DFail => True end)
    by (intros K2 E L S; specialize (IH K2); rewrite <- (st_app (rev D) _ _ S); destruct (dsc K2 D); try exact I; destruct IH as (? & ? & ?); repeat split; first [assumption|lia]).
  destruct (Nat.leb_spec d 1); [apply GO; cbn [dsum length]; first [reflexivity|lia]|].
  destruct K as [|p K]; [exact I|]. destruct (Nat.leb_spec 1 p).
  - rewrite unzip, rev_append_rev, dsum_app, length_app, dsum_rev, length_rev. cbn [dsum length rev]. do 2 (split; [lia|]). rewrite <- !app_assoc.
    exact (st_app (rev D) _ _ (st_turn K p d ltac:(lia) ltac:(lia))).
  - destruct K as [|pp K]; [exact I|]. replace p with 0 in * by lia. destruct (Nat.leb_spec d 3); [apply GO; [cbn [dsum]; lia|reflexivity|apply st_carry; lia]|].
    rewrite unzip, rev_append_rev, dsum_app, length_app, dsum_rev, length_rev. cbn [dsum length rev]. do 2 (split; [lia|]). rewrite <- !app_assoc.
    exact (st_app (rev D) _ _ (st_carry K pp d (d - 4) 0 ltac:(lia))).
Qed.
(* The first two digits of the stack, when present, are bits. If either sum is less than two, all digits read were bits,
   since a carry makes both sums at least two and later digits keep them there. *)
Definition bits (K : list nat) : Prop := match K with [] => True | a :: K' => a <= 1 /\ match K' with [] => True | b :: _ => b <= 1 end end.
Definition edge (x : Z * Z) := (fst x < 2 \/ snd x < 2)%Z.
Definition scanned K D out :=
  match out with
  | DTurn D1 => Inv D1
  | DEnd K1 => AK K1 /\ bits K1 /\ (edge (st K1) -> edge (st K) /\ K1 = rev D ++ K /\ Forall (fun d => d <= 1) D)
  | DFail => False
  end.
Lemma scan : forall D K, AK (rev D ++ K) -> bits K -> scanned K D (dsc K D).
Proof.
  induction D as [|d D IH]; intros K HA B; [split; [exact HA|split; [exact B|intro H; split; [exact H|split; [reflexivity|constructor]]]]|].
  cbn [rev] in HA. rewrite <- app_assoc in HA. destruct (AK_app (rev D) (d :: K) HA) as [[Hd HK] Sw]. cbn [dsc].
  assert (GO : forall K2, AK K2 -> bits K2 -> st K2 = st (d :: K) -> (edge (st K2) -> edge (st K) /\ K2 = d :: K /\ d <= 1) -> scanned K (d :: D) (dsc K2 D)).
  { intros K2 A B2 E P. specialize (IH K2 (Sw K2 A E) B2).
    destruct (dsc K2 D) as [Dt|Ke|]; [exact IH| |exact IH]. destruct IH as (A1 & B1 & F). do 2 (split; [assumption|]).
    intro H. destruct (F H) as (H2 & -> & R). destruct (P H2) as (H3 & -> & Hd1).
    split; [exact H3|]. split; [cbn [rev]; rewrite <- app_assoc; reflexivity|constructor; assumption]. }
  clear HA IH. destruct (Nat.leb_spec d 1) as [Hd1|Hd2].
  - apply (GO (d :: K)); [split; assumption|split; [exact Hd1|destruct K; [exact I|exact (proj1 B)]]|reflexivity|].
    intro H. split; [|split; [reflexivity|exact Hd1]]. revert H. clear - HK Hd Hd1. unfold edge. totals. lia.
  - destruct K as [|p K']; [exfalso; totals; lia|].
    destruct (Nat.leb_spec 1 p) as [Hp|Hp].
    + unfold scanned. rewrite unzip. cbn [rev]. rewrite <- !app_assoc.
      apply (Sw (d - 2 :: p - 1 :: K')); [clear - Hp Hd2 Hd HK; crunch|apply st_turn; assumption].
    + assert (p = 0) by lia. subst p. destruct K' as [|pp K'']; [exfalso; totals; lia|].
      destruct (Nat.leb_spec d 3) as [Hd3|Hd4].
      * apply (GO ((d - 2) :: 1 :: S pp :: K'')); [clear - Hd2 Hd HK; crunch|split; lia|apply st_carry; lia|].
        intro H. exfalso. revert H. clear - HK Hd Hd2 Hd3. unfold edge. totals. lia.
      * unfold scanned. rewrite unzip. cbn [rev]. rewrite <- !app_assoc.
        apply (Sw (d - 4 :: 0 :: S pp :: K'')); [clear - Hd4 Hd HK; crunch|apply st_carry; lia].
Qed.

(** ** row_gaps: The gaps of a row as a tape and as a stack. *)
Local Open Scope sym_scope.
(* A marker in front of every gap. *)
Fixpoint trailR (Gs : list N) (rr : side) : side :=
  match Gs with
  | [] => rr
  | G2 :: Gs' => [S1]^^6 *> [S0]^^(N.to_nat G2) *> trailR Gs' rr
  end.
Lemma trailR_app oa : forall ob v, trailR (oa ++ ob) v = trailR oa (trailR ob v).
Proof. induction oa as [|G oa IH]; intros ob v; [reflexivity|]. cbn [app trailR]. rewrite IH. reflexivity. Qed.

(** ** train_left: The train that a register leaves when it dies: a marker in front of every gap, one of three ends, and how the head walks back over it. *)
(* The four words that stand in a row: a marker between two gaps, and the
   three ends of a train. A dying register leaves Long or Short, which tells
   its tail, and a vertical one leaves Wide. *)
Definition Dd : list Sym := [S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S0;S1;S1].
Definition Db : list Sym := [S1;S1;S1;S1;S1;S1;S0;S1;S1;S1;S1;S1;S1;S1].
Definition Dv : list Sym := [S1;S1;S1;S0;S1;S1;S1;S1;S1;S1].
Inductive word := Mark | Long | Short | Wide.
Definition cells w := match w with Mark => mk6 | Long => Dd | Short => Db | Wide => Dv end.
(* The gaps of the train that a register of size q leaves. *)
Fixpoint dtsN (q : nat) : list N := match q with O => [] | S q' => (6 * LpN q')%N :: dtsN q' end.
(* What a register of size q leaves when it dies: a marker in front of every
   gap, then the end w and g blanks. The head stops at a tape that has one
   marker less, the first: that is the open train. *)
Definition train (w : word) (q g : nat) (r : side) : side := trailR (dtsN q) (cells w *> [S0]^^g *> r).
Definition openTrain (w : word) (q g : nat) (r : side) : side := [S0]^^(N.to_nat (6 * LpN q)) *> train w q g r.
Lemma train_S w q g r : train w (S q) g r = mk6 *> openTrain w q g r.
Proof. reflexivity. Qed.
Lemma open_train w q g r : 1 <= q -> mk6 *> openTrain w (q - 1) g r = train w q g r.
Proof. destruct q as [|q]; [lia|]. intros _. rewrite train_S. replace (S q - 1) with q by lia. reflexivity. Qed.
Lemma train_zeros w q a b r : train w q (a + b) r = train w q a ([S0]^^b *> r).
Proof. unfold train. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.
Fixpoint tlenN (hs : list N) : nat := match hs with [] => 0 | h :: t => (6 + N.to_nat h) + tlenN t end.
(* The cells of the train of a register of size p, and their closed form *)
Notation trainMass p := (tlenN (dtsN p)).
Lemma mass_formula p : (3 * Z.of_nat (trainMass p) = 8 * (p4 p - 1) + 12 * Z.of_nat p)%Z.
Proof. induction p as [|p IH]; [reflexivity|]. cbn [dtsN tlenN]. pose proof (L_A p). rewrite fourS. lia. Qed.
(* At an ordinary opening the first contact consumes six cells and the
   first gap. Together with the train, this is the full frozen width. *)
Lemma wake_width p : 6 + 6 * Lp p + trainMass p = 8 * Lp p + 4 * p + 4.
Proof. pose proof (mass_formula p). pose proof (Lp_Z p) as L. rewrite fourS in L. lia. Qed.

(** ** register_view: Marks on the left stack and the tape they form on a return. *)
(* THE STACK. A register that has gone leaves a mark m on its left: two blocks, 2 and 2 + m. The head turns a mark into m blanks and a marker when it walks
   back. *)
Definition pushMark (l : side) (m : N) : side := ls l [2; 2 + N.to_nat m]%nat.
Fixpoint pileOn (l : side) (K : list N) : side := match K with [] => l | m :: K' => pushMark (pileOn l K') m end.
(* The ground: the marks at the left end that stay for good. The last one meets the left edge. *)
Definition KA : list N := [580281972;539584116;537040500;536881524;536871588;516174178]%N.
Definition pile (K : list N) : side := pileOn (pileOn 0inf KA) K.
Fixpoint stackN (K : list N) : list run :=
  match K with [] => [] | m :: K' => (S0, 1%N) :: (S1, 2%N) :: (S0, 1%N) :: (S1, (2 + m)%N) :: stackN K' end.
Lemma stackN_den K l : den (stackN K) l = pileOn l K.
Proof. induction K as [|m K IH]; [reflexivity|]. cbn [stackN den pileOn]. rewrite IH, N2Nat.inj_add. reflexivity. Qed.
(* One block t contributes t - 2 zeros and three ones. *)
Lemma walk_block t l r : 2 <= t -> (C, (ls l [t], S1, S0 >> S0 >> r)) -[tm]->* (C, (l, S1, S0 >> S0 >> [S0]^^(t - 2) *> [S1;S1;S1] *> r)).
Proof.
  intro Ht. replace t with (2 + (t - 2))%nat at 1 by lia. eapply evstep_trans; [exact (st_holer l [] (2 + (t - 2)) [Tp] r)|].
  eapply evstep_trans; [exact (st_turn_end l [] (t - 2) r)|]. unfold CHr. rewrite rs_repP. cbn [rs rc].
  change ([S0;S1;S1;S1] *> [] *> r) with (S0 >> [S1;S1;S1] *> r). rewrite lpow_shift1. apply evstep_refl.
Qed.
(* So a mark gives m zeros and the six ones of a marker. *)
Lemma walk_mark l m r : (C, (pushMark l m, S1, S0 >> S0 >> r)) -[tm]->* (C, (l, S1, S0 >> S0 >> [S0]^^(N.to_nat m) *> mk6 *> r)).
Proof.
  pose proof (walk_block (2 + N.to_nat m) l ([S1;S1;S1] *> r) ltac:(lia)) as Second. replace (2 + N.to_nat m - 2) with (N.to_nat m) in Second by lia.
  exact (evstep_trans _ _ _ _ (walk_block 2 (ls l [2 + N.to_nat m]) r (le_n _)) Second).
Qed.

(** ** price_register: The prices of a fresh register of size P from X=4^P and the digit sum of its word: where it lands, its toll, and the cost of one row. *)
(* The cells of the fresh word less the linear part. Every price below takes this amount once. *)
Definition bias P := (topCost 3 P - 6)%Z.
(* The highest amount at which a fresh register still lands, less 1. *)
Definition AP P := (8*p4 P - 8 - bias P)%Z.
(* The toll of a size: what a register pays to fall through all its levels. Its first fall takes 6 L of it, and the levels below take 2 L.
   It is 8 L - bias; the power of four stands for 8 L, because the nine visits of start_number are counted out at the size 240. *)
Definition tollL P := (8*aL P - bias P)%Z.
(* A MARKER IN FRONT OF THE GAP g, at the price x. What x lacks of the toll is the debt d. The marker keeps the gap 3d+12, and the gap behind it loses 4d+12.
   The register comes out with the toll and this rest. *)
Definition markGap P x := Z.to_N (3*(tollL P-x)+12).
Definition pastGap P g x := (Z.of_N g-12-4*(tollL P-x)+tollL P)%Z.
Lemma bias_bounds n : (2*Z.of_nat n+2<=bias n<=5*Z.of_nat n+2)%Z.
Proof. pose proof (cost_range 3 n). unfold bias. lia. Qed.
Lemma toll_nonneg P : (0 <= tollL P)%Z.
Proof. pose proof (bias_bounds P). pose proof (Lp_ge P). unfold tollL. lia. Qed.

(** ** register_head: A register with its head digit, 0, 1 or none, as a word, and its value with that digit. *)
Local Open Scope nat_scope.
(* The second sum of the prefix counts the banks above the letters. *)
Definition worth D W := (p4 (S (length W)) * snd (fin D) + Ew W)%Z.
Lemma worth_digit d W : worth [d] W = (p4 (S (length W)) * (1 - Z.of_nat d) + Ew W)%Z.
Proof. unfold worth. change (snd (fin [d])) with (1 - Z.of_nat d + 2 * 0)%Z. ring. Qed.
Definition rin (v : bool) (Hd : list nat) (X : list ps) : list rt := enc (regD v (2 :: Hd) X).
(* A stretch of i rounds over either physical prefix. *)
Definition rounds i a w b W := exists t, t <= 4 * i /\ length W = length w /\
  (worth [b] W = worth [a] w - Z.of_nat t)%Z /\
  (cellsW W + N.of_nat (3 * i + b) = cellsW w + N.of_nat (t + a))%N /\
  forall h v T, 1<=h+a -> inOK v T w -> forall l n r,
    cfgR l n (enc (regD v (lead h a) w)) (tc (tin v T w) *> [S0]^^t *> r) -[tm]->*
    cfgR l (3*i+n) (enc (regD v (lead h b) W)) (tc (tin v T W) *> r).
Lemma no_round a w : rounds 0 a w a w.
Proof. exists 0. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. intros. apply evstep_refl. Qed.
Lemma round_hd i a w b W : a<=1 ->
  rounds i (Nat.b2n (cyo w) + a) (rw w) b W -> rounds (S i) a w b W.
Proof.
  intros O (t & B & L & E & Cl & Run). unfold rw, cyo in *.
  destruct (rnd w) as [[u c] e] eqn:R. cbn [fst snd] in *.
  destruct (rnd_law _ _ _ _ R) as (Lu & V & D). rewrite Lu in L.
  exists ((if e then 4 else 0) + t). split; [destruct e; lia|]. split; [exact L|]. split.
  - rewrite !worth_digit, L, Lu, V in E. rewrite !worth_digit, L. clear - E. destruct c,e; cbn [Z.b2z Nat.b2n] in *; nia.
  - split; [clear - Cl D; destruct c,e; cbn [Nat.b2n N.b2n] in *; lia|].
    intros h v T A I l n r. rewrite <- lpow_add'.
    pose proof (letter_round v T h a w O A I) as P. rewrite R in P.
    replace (3*S i+n) with (3*i+(3+n)) by lia.
    assert (Ok:inOK v T u) by (destruct v; [intros ->; destruct w; [exact (I eq_refl)|discriminate Lu]|exact I]).
    eapply evstep_trans; [apply progress_evstep; exact (roundT_sound _ _ _ _ _ l n _ P)|].
    exact (Run h v T ltac:(lia) Ok l (3+n) r).
Qed.
(* THE ROUNDS FROM ONE WORD TO A LATER ONE. Each unit of the initial digit counts for all the words of the size. *)
Lemma descend p b n : b <= 1 -> 1 <= n <= Lp p -> forall i a m, 1 <= m <= Lp p -> b * Lp p + n = i + (a * Lp p + m) ->
  rounds i a (topWord p m) b (topWord p n).
Proof.
  intros B N. induction i as [|i IH]; intros a m M E.
  - assert (a = b) by nia. subst b. replace n with m by lia. apply no_round.
  - destruct (turns_over p m M) as [C R]. apply round_hd; [nia|]. rewrite C, R. apply IH; destruct (Nat.eqb_spec m (Lp p)); cbn [Nat.b2n Nat.add Nat.mul]; lia.
Qed.
(* For every offset from the top the value of a register with head
   digit zero and the charge of the word add to six times the size unit. *)
Lemma top_price c q : 1<=c<=Lp q ->
  (Ew (topWord q c) + p4 (S q) = 6*aL q-topCost c q)%Z.
Proof.
  revert c. induction q as [|q IH]; intros c H; [replace c with 1 by (cbn in H; lia); reflexivity|].
  destruct (letter_of q (turns_over q) c H) as (x & m & E & M & A & N). specialize (IH m M). pose proof (Lp_Z q).
  unfold topCost in *. rewrite E, Ew_cons, top_len, (fourS (S q)). cbn [cellsW Lp]. destruct x; cbn [share mayStand edg ccl] in *; lia.
Qed.
Lemma last_value P : (Ew (WP P) = p4 (S P)-topCost 1 P-2)%Z.
Proof.
  pose proof (top_price 1 P ltac:(pose proof (Lp_ge P); lia)) as E. change (WP P) with (topWord P 1). pose proof (Lp_Z P). lia.
Qed.
Lemma last_worth P : (worth [2%nat] (WP P) = - topCost 1 P - 2)%Z.
Proof. rewrite worth_digit, last_len, last_value. lia. Qed.
Local Open Scope Z_scope.
(* THE PRICE OF A FRESH REGISTER at the gap 0 is the value of its word, with the head digit 0. *)
Lemma AP_fresh P : (1 <= P)%nat -> AP P = Ew (wFresh P) + p4 (S P).
Proof. intro H. pose proof (Lp_ge P). pose proof (top_price 3 P ltac:(lia) : Ew (wFresh P) + _ = _). pose proof (L_A P) as L. unfold AP,bias. lia. Qed.
Lemma bias_four P : (1 <= P)%nat -> bias P mod 4 = 0.
Proof. intro H. pose proof (AP_fresh P H) as E. unfold AP in E. rewrite fourS in E. destruct (Ew_mod4 (wFresh P)) as [k K]. lia. Qed.

(** ** register_state: A register in the later part of the proof: its kind KE, K1 or KV, its number of digits and its reading. *)
Local Open Scope nat_scope.
Inductive kd := KE | K1 | KV.
Definition isV (k : kd) : bool := match k with KV => true | _ => false end.
Definition kT (k : kd) : tailT := match k with KE => tE | _ => t1 end.
(* After closing, every carrier has the same two counters and prefix.
   Only the train behind the prefix depends on the carrier. *)
Definition endBy k := match k with KE => Short | K1 => Long | KV => Wide end.
Lemma kT_ok k : kT k = tE \/ kT k = t1.
Proof. destruct k; cbn; auto. Qed.
(* Compute once per ending so that later counts see three small integers. *)
Definition tofs := Eval compute in
  let offset k := (11 - Z.of_nat (length (cells (endBy k))))%Z in
  fun k => match k with KE => offset KE | K1 => offset K1 | KV => offset KV end.
Definition regState (A : Type) : Type := (kd * nat * A)%type.
Definition atSize {A : Type} (k : kd) h q (v : A) : regState A := (k, 2 * q + 1 + h, v).
Definition sst := regState Z.
Definition cfgK (k : kd) (Hd : list nat) (W : list ps) (l : side) (n : nat) (r : side) : Q * tape :=
  cfgR l n (rin (isV k) Hd W) (tc (tin (isV k) (kT k) W) *> r).
Definition bres (Iv : Z) : nat := Z.to_nat ((- Iv) mod 4).
Lemma bres_spec Iv : exists d, (- Iv = 4 * d + Z.of_nat (bres Iv))%Z /\ bres Iv < 4.
Proof.
  unfold bres.
  exists ((- Iv) / 4)%Z. split; lia.
Qed.
(* The residue modulo four of a gap. *)
Definition rN (h : N) : nat := N.to_nat (h mod 4).
Lemma rN_not g : rN g <> 0 <-> (Z.of_N g mod 4 <> 0)%Z.
Proof. unfold rN. lia. Qed.

(** ** fall_free: A register in a wide gap runs out and loses a size, falls through all its sizes, and the head comes back and leaves a train of gaps. *)
Lemma top_ne P n : 1 <= P -> topWord P n <> [].
Proof. intros H E. pose proof (top_len P n) as L. rewrite E in L. cbn in L. lia. Qed.
Notation letters w := (N.to_nat (cellsW w)).
(* After the digits D the letter A gives 1, then the register V with digit 0. *)
Lemma open_word v T V : V <> [] -> tin v T (pA :: V) = tin v T V /\
  forall D, regD v D (pA :: V) = D ++ 1 :: regD v [0] V.
Proof. destruct V;[contradiction|]. intros _. destruct v;split;reflexivity. Qed.
(* The digits 1 0 1 at the head leave one size on the left. *)
Theorem shed_size l0 n Y r :
  cfgR l0 n (enc (1 :: 0 :: 1 :: Y)) r -[tm]->+ CBr (base (ls l0 [2; 3 + n]) 2) [3] (enc Y) r.
Proof.
  assert (Shed : forall l r, l <* <[S0;S0] {{C}}> [S1;S0;S0;S1;S1;S1;S1;S1;S1;S0;S1;S1;S1] *> r -[tm]->*
    l <* <[S1;S1;S1;S0;S1;S1;S0;S1;S1;S0;S0;S1;S1;S1;S0] {{B}}> r) by (clear; intros l r; es' & l r).
  apply evstep_progress; [specialize (Shed (l0 <* [S1]^^n) (rs (enc Y) r)); cbn [lpow app Str_app] in Shed |- *; exact Shed|].
  unfold cfgR, CHr, CBr. intro E. inversion E.
Qed.
(* THE TURN THAT GIVES A SIZE, for the head digits 2 2 and a word A V: the head digits turn, the block is shed, and V makes one round without a carry. *)
Theorem shed_turn v T V l n r : T = tE \/ T = t1 -> V <> [] -> cyo V = false ->
  cfgR l n (enc (regD v [2; 2] (pA :: V))) (tc (tin v T (pA :: V)) *> [S0]^^(takes V) *> r) -[tm]->+
    cfgR (ls l [2; 6 + n]) 2 (rin v [0] (rw V)) (tc (tin v T (rw V)) *> r).
Proof.
  intros HT N C. pose proof (letter_round v T 1 0 V (Nat.le_0_l _) (le_n _) ltac:(destruct v; assumption)) as E.
  unfold cyo, rw in *. destruct (rnd V) as [[u c] e]. cbn [fst snd] in *. subst c.
  destruct (open_word v T V N) as [U Op]. rewrite Op,U. set (Y:=regD v [0] V).
  exact (progress_trans _ _ _ _ (roundT_sound ([2; 2] ++ 1 :: Y) (tin v T V) ([1; 0] ++ 1 :: Y) (tin v T V) 0 l n _
      (fun z t => pass_run (2::1::Y) [1] z (tc (tin v T V) *> t))) (progress_evstep_trans _ _ _ _ (shed_size l (3 + n) Y _) (E _ _))).
Qed.
(* THE FIRST CARRY. In front of letters z that send a carry out, the letters D take one round each: the first letter of z becomes D', then A or B, and the D in
   front of it is the next D'. The last carry makes the head digit 2. No other letter of z matters. *)
Lemma carry_step j z : cyo z = true -> rw (repeat pD (S j) ++ z) = repeat pD j ++ pDp :: rw z.
Proof. intro C. induction j as [|j IH]; cbn [repeat app] in *; rewrite rw_cons by discriminate; [rewrite C|rewrite cyo_cons, IH by discriminate]; reflexivity. Qed.
Lemma climb j : forall z, cyo z = true -> rounds (S j) 1 (repeat pD j ++ z) 2 (Nat.iter j (fun u => rw (pDp :: u)) (rw z)).
Proof.
  induction j as [|j IH]; intros z C; (apply round_hd; [lia|]).
  - cbn [repeat app]. rewrite C. apply no_round.
  - rewrite (carry_step j z C). cbn [repeat app]. rewrite cyo_cons, Nat.iter_succ_r by discriminate. apply IH. apply cyo_cons. discriminate.
Qed.
Notation calm u := (match u with (pA | pB | pC) :: _ => True | _ => False end).
(* Behind D' a letter A, B or C takes no carry in this round and the next. *)
Lemma calm_step j u : calm u -> exists V, Nat.iter (S j) (fun u => rw (pDp :: u)) u = pA :: V /\ cyo V = false.
Proof.
  assert (One : forall u, calm u -> exists V, rw (pDp :: u) = pA :: V /\ cyo V = false).
  { intros [|x s] H; [contradiction|]. exists (rw (x :: s)). rewrite (rw_cons pDp), cyo_cons, rw_cons by (destruct x; first [discriminate|contradiction]).
    destruct x; try contradiction; (split; [reflexivity|]); destruct (cyo s); try reflexivity; apply cyo_cons; discriminate. }
  intro H. induction j as [|j (V & E & _)]; [exact (One u H)|]. cbn [Nat.iter nat_rect] in E |- *. rewrite E. apply One. exact I.
Qed.
(* On the tape the marker is already one more letter, for every word. *)
Lemma mark_letter h w l n r : cfgR l n (rin false h w) (tc t1 *> mk6 *> r) = cfgR l n (rin false h (w ++ [pC])) (tc t1 *> r).
Proof. unfold rin, regD, cfgR, CHr. rewrite dg_app, !enc_app, !rs_app. reflexivity. Qed.
Lemma worth_mark a w : worth [a] (w ++ [pC]) = (4 * worth [a] w + 4)%Z.
Proof. rewrite !worth_digit, Ew_app, length_app, Nat.add_1_r, fourS. change (p4 (length [pC])) with 4%Z. change (Ew [pC]) with 4%Z. lia. Qed.
(* What a word w in front of a marker comes to, g blanks away, after i rounds: the head digit carries, and A and the word V stand behind it. The marker adds
   C. *)
Definition carries i g H w := exists V t, t + g <= 4 * i /\ cyo V = false /\ length V = length w /\
  worth [2] (pA :: V) = (4 * (worth [1%nat] w - Z.of_nat g) + 4 - Z.of_nat t)%Z /\
  (cellsW V + N.of_nat (3 * i + 2) = cellsW w + N.of_nat (g + t))%N /\
  forall l n r, cfgR l n (rin false [1] w) (tc t1 *> [S0]^^g *> mk6 *> [S0]^^H *> r) -[tm]->*
    cfgR l (3 * i + n) (rin false [2] (pA :: V)) (tc t1 *> [S0]^^(H - t) *> r).
Lemma climb_at j u H : calm (u ++ [pC]) -> 4 * S j <= H -> carries (S j) 0 H (repeat pD j ++ pDp :: u).
Proof.
  intros K HH. destruct (climb j (pDp :: u ++ [pC]) (cyo_cons pDp _ ltac:(discriminate))) as (t & B & L & VW & CW & Run).
  destruct (calm_step j (u ++ [pC]) K) as (V & E & CV). rewrite Nat.iter_succ_r in E. rewrite E, app_comm_cons, app_assoc in *. clear E.
  set (w := repeat pD j ++ pDp :: u) in *. rewrite worth_mark in VW. rewrite cellsW_app in CW. cbn [cellsW ccl] in CW. rewrite length_app, Nat.add_1_r in L. injection L as L.
  exists V, t. rewrite Nat.add_0_r. split; [exact B|]. split; [exact CV|]. split; [exact L|]. split; [clear - VW; lia|]. split; [clear - CW; lia|].
  intros l n r. cbn [lpow Str_app]. rewrite mark_letter. replace H with (t + (H - t)) at 1 by (clear - B HH; lia). rewrite <- lpow_add'.
  exact (Run 1 false t1 (le_S _ _ (le_n _)) (or_intror eq_refl) l n _).
Qed.
(* Up to the marker the rounds are those of the last word, and the gap is not long enough for all of them. *)
Lemma climb_to j : forall z g H, cyo z = true -> rw z = WP (length z) -> let w := repeat pD j ++ z in
  g <> 0 -> (Z.of_nat g mod 4 = 0)%Z -> (Z.of_nat g < worth [1%nat] w + topCost 1 (length w) + 2)%Z -> 4 * S j <= H + g -> carries (S j) g H w.
Proof.
  induction j as [|j IH]; intros z g H C Last w G M Room HH.
  - exfalso. destruct (climb 0 z C) as (t & B & _ & V & _). unfold w in *. cbn [Nat.iter nat_rect repeat app] in *. rewrite Last, last_worth in V. lia.
  - assert (Rd : rounds 1 1 w 1 (repeat pD j ++ pDp :: rw z)).
    { apply round_hd; [lia|]. unfold w. rewrite (carry_step j z C). cbn [repeat app]. rewrite cyo_cons by discriminate. apply no_round. }
    assert (Lz : length (pDp :: rw z) = S (length z)) by exact (f_equal S (rnd_len z)).
    specialize (IH (pDp :: rw z)). pose proof (climb_at j (rw z) H) as At. set (w1 := repeat pD j ++ pDp :: rw z) in *.
    destruct Rd as (t & B & L & V & CW & Run). assert (M1 : (Z.of_nat t mod 4 = 0)%Z).
    { rewrite !worth_digit in V. destruct (Ew_mod4 w) as [a Ea], (Ew_mod4 w1) as [b Eb]. clear - V Ea Eb. lia. }
    assert (Bt : t <= g) by (clear - B G M; lia).
    assert (Next : carries (S j) (g - t) H w1).
    { destruct (Nat.eq_dec (g - t) 0) as [G1|G1].
      - rewrite G1. apply At; [|clear - G1 B HH; lia]. rewrite Last. destruct (length z) as [|m]; [exact I|]. cbn [WP]. rewrite rw_cons by discriminate. destruct (cyo (WP m)); exact I.
      - apply IH; [apply cyo_cons; discriminate|rewrite Lz, Last; reflexivity|exact G1|clear - M M1 Bt; lia|rewrite L; clear - V Room Bt; lia|clear - B HH Bt; lia]. }
    destruct Next as (U & u & Bu & CU & LU & VU & CW1 & Run1). rewrite L in LU.
    exists U, u. split; [clear - Bu B; lia|]. split; [exact CU|]. split; [exact LU|]. split; [clear - VU V Bt; lia|]. split; [clear - CW1 CW Bt; lia|]. intros l n r.
    replace g with (t + (g - t)) at 1 by (clear - Bt; lia). rewrite <- lpow_add'. replace (3 * S (S j) + n) with (3 * S j + (3 * 1 + n)) by (clear; lia).
    exact (evstep_trans _ _ _ _ (Run 1 false t1 (le_S _ _ (le_n _)) (or_intror eq_refl) l n _) (Run1 l (3 * 1 + n) r)).
Qed.
(* The word of value zero: all its letters are pD. *)
Lemma zero_letters q : worth [1] (repeat pD q) = 0%Z /\ cellsW (repeat pD q) = N.of_nat q.
Proof.
  rewrite worth_digit. induction q as [|q (V & C)]; [split; reflexivity|]. cbn [repeat cellsW ccl]. rewrite Ew_cons, C. cbn [edg length]. split; lia.
Qed.
(* From the word of value zero, g blanks in front of the marker: the head digit carries, the size is shed and the next turn is made.
   The head digit is 0 then, and the value of the word behind it is all that is asked, regular or not. *)
Theorem shed_behind P g H : 1 <= P -> g <> 0 -> (Z.of_nat g mod 4 = 0)%Z -> (Z.of_nat g < topCost 1 P + 2)%Z -> 4 * P + 4 <= H ->
  exists v G, length v = P /\ (Ew v = 4 - 4 * Z.of_nat g + p4 (S P) - Z.of_nat H + Z.of_nat G)%Z /\
    (Z.of_N (cellsW v) + 2 * Z.of_nat P + 8 + Z.of_nat G = Z.of_nat (g + H))%Z /\
    forall l n r, cfgR l n (rin false [1] (repeat pD P)) (tc t1 *> [S0]^^g *> mk6 *> [S0]^^H *> r) -[tm]->+
      cfgR (ls l [2; 9 + (3 * P + n)]) 2 (rin false [0] v) (tc t1 *> [S0]^^G *> r).
Proof.
  intros HP G0 M Room HH. destruct (zero_letters P) as (V0 & C0).
  pose proof (climb_to P [] g H eq_refl eq_refl) as Cl. cbv zeta in Cl. rewrite app_nil_r, repeat_length, V0 in Cl.
  destruct (Cl G0 M ltac:(lia) ltac:(lia)) as (V & t & Bt & CV & LV & VW & CW & Run). clear Cl. rewrite repeat_length in LV. rewrite V0 in VW. rewrite C0 in CW.
  rewrite worth_digit, Ew_cons in VW. cbn [length edg] in VW. rewrite LV, (fourS (S P)) in VW.
  pose proof (fun l n r => shed_turn false t1 V l n r (or_intror eq_refl) ltac:(intros ->; cbn in LV; lia) CV) as Shed.
  unfold cyo, rw in *. destruct (rnd V) as [[v c] e] eqn:E. cbn [snd fst] in *. subst c. destruct (rnd_law _ _ _ _ E) as (L2 & V2 & C2). rewrite LV in L2, V2.
  set (s := if e then 4 else 0) in *. assert (Bs : s <= 4 /\ Z.of_nat s = (4 * Z.b2z e)%Z /\ N.of_nat s = (4 * N.b2n e)%N) by (unfold s; clear; destruct e; (split; [repeat constructor|split; reflexivity])).
  assert (Le : t + s <= H) by (clear - Bt Bs G0 M HH; lia).
  exists v, (H - t - s). split; [exact L2|]. split; [cbn [Z.b2z] in V2; clear - V2 VW Bs Le; lia|]. split; [cbn [N.b2n] in C2; clear - C2 CW Bs Le; lia|].
  intros l n r. eapply evstep_progress_trans; [exact (Run l n r)|].
  replace (9 + (3 * P + n)) with (6 + (3 * S P + n)) by (clear; lia). replace (H - t) with (s + (H - t - s)) at 1 by (clear - Le; lia). rewrite <- lpow_add'. apply Shed.
Qed.
(* The same last turn follows an overflow from a word or from raw digits. *)
Lemma shed_fresh v T p : T=tE \/ T=t1 -> 1<=p ->
  exists c, (Z.of_nat c + topCost 1 (S p) = topCost 3 p)%Z /\
    forall l n r, cfgR l n (enc (regD v [2;2] (WP (S p)))) (tc (tin v T (WP (S p))) *> [S0]^^c *> r) -[tm]->+
      cfgR (ls l [2;6+n]) 2 (rin v [0] (wFresh p)) (tc (tin v T (wFresh p)) *> r).
Proof.
  intros HT Hp. pose proof (Lp_ge p). change (WP (S p)) with (topWord (S p) 1). destruct (top_round p 2 ltac:(lia)) as [R E].
  exists (takes (topWord p 2)). unfold topCost in *. rewrite top_front by lia. split;[cbn [cellsW ccl];lia|].
  intros l n r. pose proof (shed_turn v T (topWord p 2) l n r HT (top_ne p _ Hp) ltac:(unfold cyo; rewrite R; reflexivity)) as Shed.
  unfold rw in Shed. rewrite R in Shed. exact Shed.
Qed.
(* The last overflow needs only the terminal pair and eight blanks. *)
Lemma last_death k : forall l r,
  cfgK k [2] (WP 1) l 0 ([S0]^^8 *> r) -[tm]->+
    CHr l [] [Tp] ([S0]^^4 *> train (endBy k) 1 0 r).
Proof.
  intros l r. change (WP 1) with [pB]. destruct k; unfold train, cfgK, cfgR, CHr, base, rin;
    cbn [dtsN trailR]; change (N.to_nat (6*LpN 0)) with 6;
    cbv [regD tin dg pdig vtail tailOf plo phi_ last removelast enc dt repeat app rs rc ls tc isV kT endBy cells Dv Dd Db lpow Str_app Streams.hd Streams.tl]; es' & l r.
Qed.

(** ** contact_two_die: A register whose word is used up dies at two of the marks and leaves its train and two more marks on the stack. *)
Local Open Scope sym_scope.
Lemma tail_erase : forall l r, l {{B}}> [1;0] *> r -[tm]->* l <* [0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma ep_two : forall l r, l <* <[0;0] {{C}}> [1;0;0;0;1;1;1;0;0;0;0;0;0] *> r -[tm]->* l {{C}}> [1;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Theorem two_die l K t r :
  cfgR (ls l K) t [Tp; T1] (tc tE *> [0]^^6 *> r) -[tm]->* CHr l K (repeat Tp t ++ [Tp; Tp; Tp; Tp; Tp; T1; T0]) (tc t1 *> r).
Proof.
  eapply evstep_trans; [exact (ep_two (ls l K <* [1]^^t) r)|].
  eapply evstep_trans; [exact (desc t (ls l K) ([0;0;0;0;0;0;1;1;1;1;1;1;1] *> r))|].
  unfold CHr. rewrite rs_repP. apply evstep_refl.
Qed.
Local Open Scope nat_scope.

(** ** register_late: THE NUMBERS OF A LEVEL. Everything at level m is counted in the length a of its word and the unit P = 4 ^ p, where p = 46 a + 12 is the
   size of the counter. The lists of the level (list_read) and the counter share these numbers. *)
Local Open Scope Z_scope.
Definition lp (m : nat) : nat := (46 * Lp m + 12)%nat.
Lemma lp_S m : S (lp (S m)) = (4 * lp m + 11)%nat.
Proof. unfold lp. cbn [Lp]. lia. Qed.
Lemma lev_am m : 4 * Z.of_nat m + 1 <= aL m.
Proof. pose proof (Lp_ge m). lia. Qed.
Lemma lev_pa m : Z.of_nat (lp m) = 46 * aL m + 12.
Proof. unfold lp. lia. Qed.
Lemma unit_big m : 1000000 * (aL m + 1) <= p4 (lp m).
Proof.
  pose proof (lev_pa m). pose proof (lev_am m). pose proof (Lp_Z m) as E.
  pose proof (compare_p4 (10 + S m) (lp m) ltac:(lia)) as B. rewrite p4plus in B. change (p4 10) with 1048576 in B. lia.
Qed.
(* THE PRICES OF THE ROUND TRIPS. A counter has a start price w and a constant s. Each round trip multiplies the distance to a fixed price by 16. *)
Fixpoint price (w s : Z) (i : nat) : Z := match i with O => w | S j => 16 * price w s j - 3 * s + 6 end.
Lemma price_closed w s i : 15 * price w s i = (15 * w - 3 * s + 6) * 16 ^ Z.of_nat i + 3 * s - 6.
Proof. induction i as [|i IH]; [change (16 ^ Z.of_nat 0) with 1|rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia]; cbn [price]; lia. Qed.
(* At a level: visit j has the price 4 visitY j + 24 4^p, and round trip i the price visitY (S i). *)
Definition startY (m : nat) : Z := 40 * aL m + 19.
Definition landY (m : nat) : Z := 80 * aL m + 28.
Definition visitY (m : nat) : nat -> Z := price (startY m) (landY m).
Lemma visitY_S m i : visitY m (S i) = 16 * visitY m i - 240 * aL m - 78.
Proof. unfold visitY. cbn [price]. unfold landY. lia. Qed.
(* Fifteen times this price is its moving part, which grows by 16 with each visit, and a constant of the level. *)
Definition growth (m i : nat) : Z := (360 * aL m + 207) * 16 ^ Z.of_nat i.
Lemma visitY_15 m i : 15 * visitY m i = growth m i + 240 * aL m + 78.
Proof. unfold visitY, growth. rewrite price_closed. unfold startY, landY. lia. Qed.
(* The moving part has two scales, whose exponents differ by the level. A visit adds two to both. *)
Lemma growth_size m i : growth m i = 120 * p4 (S m + 2*i) + 87 * p4 (2*i).
Proof.
  unfold growth. pose proof (Lp_Z m). rewrite p4plus, (p4_eq (2*i)), Nat2Z.inj_mul, Z.pow_mul_r by lia. change (4 ^ Z.of_nat 2) with 16.
  replace (p4 (S m)) with (3 * aL m + 1) by lia. ring.
Qed.
Lemma visitY_pos m i : startY m <= visitY m i.
Proof. assert (0 <= aL m) by lia. unfold startY. induction i as [|i IH]; [reflexivity|]. rewrite visitY_S. lia. Qed.
(* The price at which the table of level m reads its own time. *)
Definition readY (m : nat) : Z := 40 * aL m + 13.
Lemma aL_S m : aL (S m) = 4 * aL m + 1.
Proof. cbn [Lp]. lia. Qed.
(* The child of a level reads its own time at the price 2 s - 3, where s is the constant of the level. *)
Lemma readY_S m : readY (S m) = 2 * landY m - 3.
Proof. unfold readY, landY. rewrite aL_S. lia. Qed.

(** ** size_level: The register sizes P0K and PK of a level and the digit counts of the words of these sizes. *)
Local Open Scope nat_scope.
Local Open Scope sym_scope.
(* The price depends only on the suffix after leading A letters. *)
Lemma cost_split t m : forall c, (1 <= c -> c + m <= Lp t -> topCost c (m+t) = topCost (c+m) t)%nat.
Proof.
  induction m as [|m IH]; intros c C H; [rewrite Nat.add_0_r; reflexivity|]. rewrite Nat.add_succ_r, <- Nat.add_succ_l, <- IH by lia.
  assert (M : (Lp t <= Lp (m + t))%nat) by (apply Lp_mono; lia).
  unfold topCost. cbn [Nat.add]. rewrite (top_front (m + t) c) by lia. cbn [cellsW ccl]. lia.
Qed.
Local Open Scope nat_scope.
(* Measure both the distance from the first word and the cells by the length of the word.
   With these coordinates D changes neither number. *)
Definition count n s u := exists c, 1<=c<=Lp n /\
  (Z.of_nat (Lp n-c)=Z.of_nat n+s /\ Z.of_N (cellsW (topWord n c))=Z.of_nat n+u)%Z.
Definition shift n x := let l := aL n in (3*l-share l x)%Z.
Lemma count_S x n s u : In x [pD;pC;pB] -> count n s u ->
 count (S n) (shift n x+s)%Z (Z.of_N (ccl x)-1+u)%Z.
Proof.
  intros X (c & R & A & B).
  pose proof (Lp_ge n). set (l:=aL n). set (k:=Z.to_nat (share l x+Z.of_nat c)).
  assert (L:(Z.of_nat k=share l x+Z.of_nat c /\ 0<=share l x<=3*l)%Z) by (unfold k,l;destruct X as [<-|[<-|[<-|[]]]];cbn [share];lia).
  exists k. rewrite (word_front n x c k R ltac:(destruct X as [<-|[<-|[<-|[]]]];exact I) (proj1 L)).
  clearbody k. unfold shift,l in *. cbn [Lp cellsW]. repeat split;lia.
Qed.
Lemma count_pad n m s u : n<=m -> count n s u -> count m s u.
Proof.
  intros H C. induction H as [|m H IH];[exact C|].
  pose proof (count_S pD _ _ _ (or_introl eq_refl) IH) as T.
  replace (shift m pD) with 0%Z in T by (unfold shift;cbn [share];lia). exact T.
Qed.
Lemma count_top t m c s u v : count t s u -> t<=m -> 1<=c ->
  (Z.of_nat m+Z.of_nat c+s=aL t)%Z -> (v=3*(Z.of_nat m+Z.of_nat c)+u-1)%Z ->
  topCost c m = v.
Proof.
  intros (d & R & A & B) T C1 E U.
  replace m with ((m-t)+t) at 1 by lia. rewrite cost_split by lia. unfold topCost.
  replace (c+(m-t)) with d by lia. lia.
Qed.
Local Ltac count_letter x := eapply (count_S x);[cbn;auto|].
Local Ltac count_places := try unfold shift;cbn [share Lp ccl];lia.
(* At length one the words at the distances 0,1,2,3 from the first have 2,1,0,3 cells.
   A letter x before this suffix can be padded with any number of D. *)
Lemma count_center k i d x : S i<=k -> d<=3 ->
  (match x with pB => i=0 -> d<=min 2 k | pC => 1<=i | _ => False end) ->
  count k (shift i x+(Z.of_nat d-1))%Z (Z.of_N (ccl x)-1+(2-(Z.of_nat d+1) mod 4))%Z.
Proof.
  intros K D X. destruct i as [|i].
  - destruct x; try contradiction; try lia. specialize (X eq_refl). apply (count_pad (max 1 d) k _ _ ltac:(lia)).
    exists (Lp (max 1 d)-(max 1 d+2+d)). destruct d as [|[|[|d]]];[..|lia];repeat constructor.
  - apply (count_pad _ _ _ _ K).
    apply count_S;[destruct x;try contradiction;cbn;auto|].
    apply (count_pad 1 (S i) _ _ ltac:(lia)). exists (5-d). destruct d as [|[|[|[|d]]]];[..|lia];repeat constructor.
Qed.
Local Open Scope N_scope.
(* The two centers of the level, one for the pair and one for both
   the counter and the first row. The cost depends on the low digit. *)
Lemma center_words j k : j=2 \/ j=1 /\ (1<=k)%nat ->
 forall m c d,(1<=c<=3)%nat -> (d<=min 3 (k+2))%nat -> N.of_nat (m+c+d)=j*(23*LpN k+8) ->
 topCost c m=(3*(Z.of_nat m+Z.of_nat c)+3-Z.of_N j-(Z.of_nat d+1) mod 4)%Z.
Proof.
  intros J m c d T D E. pose proof (Lp_ge k). destruct J as [->|[-> K]].
  - eapply count_top;[count_letter pC;exact (count_center (S (S k)) k d pB ltac:(lia) ltac:(lia) ltac:(cbn;lia))|count_places..].
  - eapply count_top;[count_letter pB;count_letter pB;exact (count_center (S k) k d pC ltac:(lia) ltac:(lia) ltac:(cbn;lia))|count_places..].
Qed.
(* The list of level m has the index ka = m+2. Its register is twice as wide as the counter, and three more. *)
Definition P0K (ka : nat) : nat := (2 * lp (ka - 2) + 3)%nat.
Definition PbK (ka : nat) : nat := S (P0K ka).
(* The last gap of the list. The list is as long as the previous width, less one gap for every two levels from five on. *)
Definition listEnd (ka : nat) : nat := 23*Lp (ka-2)+3-(ka-3)/2.
Definition PK (ka : nat) : nat := (2 * P0K ka + 2)%nat.
(* The sizes of a level over Z. *)
Notation pK ka := (Z.of_nat (P0K ka)).
Lemma P0K_real m : P0K (m + 2) = (2 * lp m + 3)%nat.
Proof. unfold P0K. do 3 f_equal. lia. Qed.
Lemma pK_l ka : pK ka = (92 * aL (ka-2) + 27)%Z.
Proof. unfold P0K,lp. lia. Qed.
Lemma uK_l ka : (2 <= ka)%nat -> p4 ka = (12 * aL (ka-2) + 4)%Z.
Proof. intro H. replace ka with (S (S (ka-2))) at 1 by lia. pose proof (Lp_Z (ka-2)). rewrite fourS. lia. Qed.
(* The threshold and the costs of a frozen and a fresh word at a pair. *)
Theorem P0K_words ka : topCost 1 (S (P0K ka)) = (3*pK ka+5)%Z /\
  topCost 2 (P0K ka) = (3*pK ka+5)%Z /\ topCost 3 (P0K ka) = (3*pK ka+9)%Z.
Proof.
  pose proof (center_words 1 (S (ka-2)%nat) ltac:(lia)) as C. rewrite Lp_S in C.
  repeat split;[rewrite (C _ 1%nat 2%nat)|rewrite (C _ 2%nat 2%nat)|rewrite (C _ 3%nat 1%nat)];unfold P0K,lp;lia.
Qed.
Local Open Scope nat_scope.
(* THE LENGTH OF THE LIST. Four letters of the register belong to every gap, and two to every level after the third, rounded down to an even level. *)
Lemma list_count ka : 90*ka<=listEnd ka+154 /\ P0K ka=4*(listEnd ka+(ka-3)/2)+15.
Proof.
  pose proof (Lp_ge (ka-2)). pose proof (Nat.Div0.div_le_upper_bound (ka-3) 2 (ka-2) ltac:(lia)).
  unfold listEnd,P0K,lp. lia.
Qed.
(* THE ROOM OF A VISIT. Through the last gap of the list the moving part of the price is less than twice the unit of the level: two places are left above the
   larger of its two powers and four above the smaller one. The visits and the gaps need no other bound. *)
Lemma visit_scale ka i : (i <= listEnd ka)%nat -> (1024 * growth (ka-2) i <= 2007 * p4 (lp (ka-2)))%Z.
Proof.
  intro F. set (m := ka-2) in *. pose proof (lev_pa m). pose proof (lev_am m).
  assert (L : S m+2*i+3 <= lp m /\ 2*i+5 <= lp m).
  { pose proof (proj2 (list_count ka)) as C. unfold P0K in C. fold m in C. pose proof (Nat.div_mod_eq (ka-3) 2). pose proof (Nat.mod_upper_bound (ka-3) 2 ltac:(lia)). lia. }
  rewrite growth_size. pose proof (scale_p4 3 (S m+2*i) (lp m) ltac:(lia)). pose proof (scale_p4 5 (2*i) (lp m) ltac:(lia)). lia.
Qed.

(** ** frozen_word: The word that a register leaves when it stops in a gap: its letters, its length, and the blanks that a register needs to wake it. *)
(* What a register may have in front of the seven cells of a sleeping word when its head comes to them, and the digit that it makes of this:
   no blank, one blank, or its last digit l and two or three blanks. *)
Definition fronts : list (list sym * nat) :=
  [([], 0); ([S0], 1); ([S1;S1;S0;S0], 4); ([S1;S1;S0;S0;S0], 5); ([S0;S1;S1;S0;S0], 5); ([S0;S1;S1;S0;S0;S0], 6)].
Lemma contact7 P d l K Y r : In (P, d) fronts ->
  CBr l K [] (P *> [S1]^^7 *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls l (2 + d :: K)) 2) [3] Y r.
Proof.
  intro H. eapply evstep_trans; [|apply st_T1r]. unfold CBr, base. cbn [ls rs rc]. generalize (ls l K) as L, (rs Y r) as R. intros L R.
  repeat (destruct H as [H|H]; [injection H as <- <-; cbn [Nat.add]; es' & L R|]). destruct H.
Qed.
(* One life of a woken object, from the contact until the head is back at its first cell. *)
Definition OneLife (Y : list rt) (far beh : side -> side) (N : nat) : Prop := forall l r,
  CBr (base l 2) [3] Y (far r) -[tm]->* CHr l [] [Tp] ([S0]^^N *> beh r).
(* THE FIRST ROUND. The word that a stopped register leaves is a register. When it wakes, it takes one round, which costs it and its gap three cells. *)
Theorem first_round v T p e G : let w := topWord p (2 + e) in let w1 := topWord p (3 + e) in
  T = tE \/ T = t1 -> e <= 1 -> 1 <= p ->
  forall G', (Z.of_nat G' + topCost (3+e) p = Z.of_nat G + topCost 2 (p+e))%Z ->
  forall l r, CBr (base l 2) [3] (enc (regD v [0] w)) (tc (tin v T w) *> [S0]^^G *> r) -[tm]->*
    cfgR l 2 (rin v [0] w1) (tc (tin v T w1) *> [S0]^^G' *> r).
Proof.
  intros w w1 HT He Hp G' EG l r. pose proof (Lp_ge p) as L5.
  destruct (top_round p (2+e) ltac:(lia)) as [R W]. change (S (2+e)) with (3+e) in R, W. fold w w1 in R, W. rewrite (Nat.add_comm p), cost_split in EG by lia.
  pose proof (letter_round v T 1 0 w (Nat.le_0_l _) (le_n _) ltac:(destruct v; [exact (top_ne _ _ Hp)|exact HT])) as Turn. rewrite R in Turn.
  replace G with (takes w + G') by lia. rewrite <- lpow_add'. exact (Turn (base l 2) _).
Qed.
Local Open Scope N_scope.
(* A frozen word of size S p opens on the word of size p two rounds from the top.
   This description of its digits holds for any tail. *)
Definition fzr v p := enc (regD v [0%nat] (topWord p 2)).
Lemma stopped_tape v T p r : (1 <= p)%nat ->
  stop_tape v T (S p) r = [S1]^^7 *> rs (T1 :: fzr v p) (tc (tin v T (topWord p 2)) *> r).
Proof.
  intro Hp. pose proof (Lp_ge p). unfold stop_tape,fzr. change (WP (S p)) with (topWord (S p) 1). rewrite top_front by lia.
  destruct (open_word v T _ (top_ne p 2 Hp)) as [U R]. rewrite U,R. reflexivity.
Qed.
Lemma stopped_word p r : (1 <= p)%nat -> WOv (S p) *> r = [S1]^^7 *> rs (T1 :: fzr false p) r.
Proof. intro Hp. pose proof (stopped_tape false tE p r Hp) as O. rewrite stop_cells in O. exact O. Qed.
(* THE PRICE OF A WAKE. The blanks that the frozen word of size p uses when it wakes and leaves a train of size u. The wake pays for the second
   word; the next round pays the difference between the second and third words. *)
Definition wakeNeed (u p : nat) : N := Z.to_N (8 * aL u + 6 - topCost 2 p).
Theorem wake_sum P u : (P<=S u)%nat ->
  (Z.of_N (wakeNeed u P) = 8 * aL u + 6 - topCost 2 P)%Z.
Proof. intro H. unfold wakeNeed. pose proof (cost_range 2 P). pose proof (Lp_ge u). lia. Qed.
(* The first round consumes the difference between the two word charges. *)
Definition debc (P : nat) : nat := takes (topWord P 2).
Lemma debc_gen P : (1<=P)%nat ->
  (Z.of_nat (debc P) = topCost 3 P - topCost 2 P)%Z.
Proof. intro HP. pose proof (Lp_ge P). exact (proj2 (top_round P 2 ltac:(lia))). Qed.
Lemma six_LZ j : (Z.of_N (6 * LpN j) = 8 * p4 j - 2)%Z.
Proof. pose proof (L_A j) as H. lia. Qed.
(* ONE FALL. A register goes through the gaps 6 L(p-1), ..., 6 L(0) of a train of p markers. At each marker in front of a gap H its price Y, the value less the
   gap and 2 more, becomes 4 Y - 2 - H. This is its price behind the train: 4^p Y - 8 (16^p - 1) / 15. *)
Fixpoint afterValue p (Y : Z) : Z := match p with O => Y | S q => afterValue q (4 * Y - 8 * p4 q) end.
Lemma fall_price p : forall Y, (15 * afterValue p Y = 15 * (p4 p * Y) - 8 * (p4 p * p4 p) + 8)%Z.
Proof. induction p as [|p IH]; intro Y; cbn [afterValue]; [change (p4 0)%Z with 1%Z; lia|]. rewrite IH, fourS. ring. Qed.

(** ** frozen_first_round: The first round of the word that wakes: its head walks back over the old top digit 2 and begins a new one. *)
Local Open Scope nat_scope.
Lemma base2 l K R r : CBr l (2 :: K) [] ([S1] *> rs (T1 :: R) r) -[tm]->* CBr (base (ls l K) 2) [3] R r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  exact (tail_erase (ls l K <* <[S1;S1;S0]) ([S1;S1;S1] *> rs R r)).
Qed.

(** ** digit_repair: A register after a contact. Each pass that reaches the suffix of proper letters extends it by one pair. *)
Lemma st_pair x K : st (rev (pdig x) ++ K) = (4 * fst (st K) + 3 - edg x, 4 * snd (st K) + edg x)%Z.
Proof. destruct x; cbn [pdig rev app st edg]; unfold digitStep; cbn [fst snd]; f_equal; lia. Qed.
Lemma final_zero D : (2 * fs (D ++ [0%nat]) = 4 * snd (fin D))%Z.
Proof. unfold fs. rewrite rev_app_distr. cbn [rev app st digitStep fst]. lia. Qed.
(* As long as the value stays nonnegative the letters are good digits with exactly this value.
   This works for a head digit and also for joining a word to a register. *)
Lemma as_digits W : forall D, Inv D -> (0 <= worth D W)%Z ->
  Inv (D ++ dg W ++ [0]) /\ (2 * fs (D ++ dg W ++ [0%nat]) = worth D W)%Z.
Proof.
  induction W as [|x W IH]; intros D I H; destruct (sums _ I) as (P & Q & _).
  - cbn [dg app]. rewrite final_zero, rev_app_distr. unfold worth. change (Ew []) with 0%Z. change (p4 (S (length []))) with 4%Z. split; [crunch|lia].
  - assert (E : worth (D ++ pdig x) W = worth D (x :: W)).
    { unfold worth. rewrite rev_app_distr, st_pair, Ew_cons. cbn [length snd]. rewrite (fourS (S (length W))). lia. }
    cbn [dg]. rewrite <- app_assoc, app_assoc, <- E. apply IH; [|rewrite E; exact H]. rewrite rev_app_distr.
    unfold worth in H. rewrite Ew_cons in H. cbn [length] in H. rewrite (fourS (S (length W))) in H.
    assert (T : (0 <= 4 * snd (fin D) + edg x)%Z).
    { pose proof (proj2 (Ew_range W)). pose proof (four_pos (S (length W))). nia. }
    destruct x; cbn [pdig edg] in *; crunch.
Qed.
(* k passes over the digits D read c blanks and leave D2. The tape plays no part in it. *)
Inductive pass_to : nat -> nat -> list nat -> list nat -> Prop :=
| pass0 D : pass_to 0 0 D D
| passS k c c1 D D1 D2 : dround D = Some (D1, c1) -> pass_to k c D1 D2 -> pass_to (S k) (c1 + c) D D2.
(* A pass takes three cells off the digits and puts them in the count, and each blank it reads becomes a cell of a digit. *)
Lemma pass_width j c D D1 : pass_to j c D D1 -> 3 * j + dsum D1 = dsum D + c /\ length D1 = length D.
Proof.
  induction 1 as [D|k c c1 D D1 D2 E _ IH]; [lia|]. unfold dfull in E. pose proof (dsc_law D []) as S. cbn [dsum length] in S.
  destruct (dsc [] D) as [A|[|[|f] [|b K]]|]; try discriminate; injection E as <- <-;
    cbn [rev] in IH; rewrite ?dsum_app, ?length_app, ?dsum_rev, ?length_rev in IH; cbn [dsum length] in *; lia.
Qed.
(* The same passes on the tape, on either kind. *)
Theorem passes_run v T : forall k c D D', pass_to k c D D' -> c = 0 \/ T = tE \/ T = t1 -> forall B lo, lo <= 2 -> D = bodyD v B lo ->
  exists B' lo', D' = bodyD v B' lo' /\ lo' <= 2 /\ forall l n r,
    cfgR l n (enc (2 :: B)) (tc (tipD v T lo) *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (enc (2 :: B')) (tc (tipD v T lo') *> r).
Proof.
  intros k c D D' R. induction R as [D|k c c1 D D1 D2 E R IH]; intros HT B lo Hl ->.
  { exists B, lo. split; [reflexivity|]. split; [exact Hl|]. intros. apply evstep_refl. }
  assert (P : exists B1 lo1, D1 = bodyD v B1 lo1 /\ lo1 <= 2) by (destruct v; [destruct (pass_tail _ B lo _ _ Hl E) as (B1 & lo1 & -> & L1 & _); exists B1, lo1; exact (conj eq_refl L1)|exists D1, lo; exact (conj eq_refl Hl)]).
  destruct P as (B1 & lo1 & -> & L1). assert (W : roundT (2 :: B) (tipD v T lo) (2 :: B1) (tipD v T lo1) c1).
  { apply (kind_round v T _ _ (1 :: B1) lo1); [destruct HT; [right; left; lia|auto]|exact Hl|]. change (1 :: B1) with ([1] ++ B1). rewrite bodyD_app. exact (dfull_under [1] _ _ _ E). }
  destruct (IH ltac:(destruct HT; [left; lia|auto]) B1 lo1 L1 eq_refl) as (B' & lo' & E2 & L' & R2). exists B', lo'. split; [exact E2|]. split; [exact L'|].
  intros l n r. rewrite <- lpow_add'. eapply evstep_trans; [apply progress_evstep; exact (roundT_sound _ _ _ _ _ l n _ W)|].
  replace (3 * S k + n) with (3 * k + (3 + n)) by lia. apply R2.
Qed.
(* Every turn takes three off the digit sum. So passes that read nothing lead to one that ends, with the value and the length of the first digits on the stack.
   At the edge of the range every digit on the final pass is a bit, and the stack is just the digits in reverse. *)
Theorem to_end : forall D, Inv D ->
  {j & {D' & {K | pass_to j 0 D D' /\ dsc [] D' = DEnd K /\ AK K /\ st K = fin D /\ length K = length D /\ bits K /\
    (edge (st K) -> D' = rev K /\ Forall (fun x => x <= 1) D')} } }.
Proof.
  intro D. remember (dsum D) as m eqn:Hm. revert D Hm. induction m as [m IH] using lt_wf_rec. intros D -> HI.
  pose proof (scan D []) as HS. pose proof (dsc_law D []) as N. rewrite app_nil_r in HS, N. specialize (HS HI I). cbn [dsum length Nat.add] in N.
  destruct (dsc [] D) as [D1|K|] eqn:ES; [| |contradiction]; destruct N as (Drop & L & V).
  - destruct (IH (dsum D1) ltac:(lia) D1 eq_refl HS) as (j & D' & K & Run & EK & OK & F & LK & SK). exists (S j), D', K.
    split; [apply (passS j 0 0 _ D1); [unfold dfull; rewrite ES; reflexivity|exact Run]|]. rewrite <- V, <- L. auto 6.
  - destruct HS as (OK & B & P). exists 0, D, K. split; [constructor|]. do 5 (split; [first [assumption|symmetry; assumption]|]).
    intro E. destruct (P E) as (_ & -> & Q). rewrite app_nil_r, rev_involutive. exact (conj eq_refl Q).
Qed.
Lemma pass_trans j c D D1 : pass_to j c D D1 -> forall i a D2, pass_to i a D1 D2 -> pass_to (j + i) (c + a) D D2.
Proof. induction 1 as [D|k c c1 D D1 D2 E R IH]; intros i a D3 Q; [exact Q|]. rewrite <- Nat.add_assoc. exact (passS _ _ _ _ _ _ E (IH _ _ _ Q)). Qed.
(* The last bit tells how to get the final zero. At positive value one read takes two or four blanks. *)
Theorem next_read D : Inv D -> (0 < fs D)%Z ->
  {j & {c & {D' | pass_to j c D D' /\ 0 < c <= 4 /\ Inv D' /\ (2 * fs D' = 2 * fs D - Z.of_nat c)%Z /\ ((2 * fs D') mod 4 = 0)%Z} } }.
Proof.
  intros HI P. destruct (to_end D HI) as (j & D1 & K & R & E & A & F & _ & B & _). unfold fs in P |- *. rewrite <- F in P |- *.
  assert (READ : forall K1 c, dround D1 = Some (rev (0 :: K1), c) -> 0 < c <= 4 -> AK K1 -> (4 * snd (st K1) = 2 * fst (st K) - Z.of_nat c)%Z ->
    {j & {c & {D' | pass_to j c D D' /\ 0 < c <= 4 /\ Inv D' /\ (2 * fst (fin D') = 2 * fst (st K) - Z.of_nat c)%Z /\ ((2 * fst (fin D')) mod 4 = 0)%Z} } }).
  { intros K1 c Q C A1 V. exists (j + 1), (0 + (c + 0)), (rev (0 :: K1)). split; [exact (pass_trans _ _ _ _ R _ _ _ (passS _ _ _ _ _ _ Q (pass0 _)))|].
    rewrite rev_involutive, Nat.add_0_r. destruct (sums _ A1). split; [exact C|]. clear - A1 V H. crunch. }
  destruct K as [|f K]; [cbn in P; lia|]. destruct B as [F1 _]. destruct f as [|[|f]]; [| |lia].
  - destruct K as [|b K]; [cbn in P; lia|]. apply (READ (S b :: K) 4); [unfold dfull; rewrite E; reflexivity|lia|clear - A P; crunch..].
  - apply (READ K 2); [unfold dfull; rewrite E; reflexivity|lia|clear - A; crunch..].
Qed.
(* Bits whose second sum is zero end in the pair 0,1, and so do the bits in front of it. *)
Lemma zero_bits h q : h <= 1 -> forall K, length K = 2 * q + h -> Forall (fun x => x <= 1) K -> AK K -> snd (st K) = 0%Z ->
  rev K = repeat 1 h ++ dg (repeat pD q).
Proof.
  intro Hh. induction q as [|q IH]; intros K L B A Z.
  - destruct K as [|d [|e K]]; cbn [length] in L; [replace h with 0 by lia; reflexivity| |lia].
    replace h with 1 by lia. totals. replace d with 1 by lia. reflexivity.
  - destruct K as [|b [|a K]]; cbn [length] in L; [lia|lia|].
    inversion B as [|? ? Hb B1]. inversion B1 as [|? ? Ha B2]. destruct A as (_ & _ & A).
    destruct (sums _ A) as (_ & P & _).
    totals. assert (E : a = 0 /\ b = 1 /\ snd (st K) = 0%Z) by lia. destruct E as (-> & -> & E).
    cbn [rev repeat]. rewrite (IH K ltac:(lia) B2 A E), repeat_cons, dg_app, <- !app_assoc. reflexivity.
Qed.
(* ONE WORD HAS THE VALUE ZERO. Whatever the digits were, a few turns lead to it. *)
Theorem zero_word q h D : h <= 1 -> Inv D -> length D = 2 * q + 1 + h -> fs D = 0%Z ->
  exists j, pass_to j 0 D (repeat 1 h ++ dg (repeat pD q) ++ [0]).
Proof.
  intros Hh I L Z. destruct (to_end D I) as (j & D1 & K & R & _ & A & F & LK & _ & Near).
  unfold fs in Z. rewrite <- F in Z. destruct (Near ltac:(unfold edge; lia)) as [-> B]. apply Forall_rev in B. rewrite rev_involutive in B.
  destruct K as [|d K]; [cbn in LK; lia|]. cbn [length] in LK.
  destruct (sums _ (proj2 A)) as (_ & P & _).
  totals. assert (E : d = 0 /\ snd (st K) = 0%Z) by lia. destruct E as [-> E]. exists j.
  cbn [rev] in R. rewrite (zero_bits h q Hh K ltac:(lia) (Forall_inv_tail B) (proj2 A) E), <- app_assoc in R. exact R.
Qed.
(* The digits pushed by the end word come back above the stack. *)
Lemma push_run K p Dr l m r :
  CHr (base l m) (stkL K) (repeat Tp p ++ T1 :: enc Dr) r -[tm]->* cfgR l m (enc (2 :: rev K ++ p :: Dr)) r.
Proof. pose proof (walk_back (K ++ [1]) p Dr (base l m) r) as Q. rewrite rev_app_distr in Q. exact Q. Qed.

(** ** raw_register: A register as the digits that stand on the tape, with its value and its length. No digit is repaired between two contacts. *)
Notation "'pow' n" := (2 ^ Z.of_nat n)%Z (at level 10).
(* A register is a string of raw digits, for the kind KV without its last digit 0 and with the digit before it on the tape. val : its value. *)
Definition reg := (list nat * nat)%type.
Definition dig k (x : reg) := bodyD (isV k) (fst x) (snd x).
Definition val k x := (2 * fs (dig k x))%Z.
Definition cfgD k (x : reg) l n r := cfgR l n (enc (2 :: fst x)) (tc (tipD (isV k) (kT k) (snd x)) *> r).
Definition Raw k n x := snd x <= 2 /\ length (dig k x) = n /\ Inv (dig k x).
(* multistep' tm p is a run of the machine; with p it makes at least one step. *)
Lemma moves_any p c c' : multistep' tm p c c' -> c -[tm]->* c'.
Proof. destruct p; [apply progress_evstep|exact (fun H => H)]. Qed.
(* The cells of a register, counted on its digits: d + 3 for a digit d, and the rest for the digit in front and the tail. It is bookkeeping only:
   no proof asks that the tape has as many cells. *)
Definition cellsD k (x:reg) := 3*length (dig k x)+dsum (dig k x)+match k with KE=>5 | K1=>6 | KV=>1 end.
Lemma width_digits k x : (Z.of_nat (cellsD k x)+tofs k = Z.of_nat (3*length (dig k x)+dsum (dig k x)+2))%Z.
Proof. unfold cellsD. destruct k;cbn [tofs];lia. Qed.
(* A run carries a signed change z in the count and the width together. *)
Definition Go p k x (obj : side -> side) k' x' (beh : side -> side) (z:Z) :=
  exists j, (Z.of_nat (3*j+cellsD k' x') = Z.of_nat (cellsD k x)+z)%Z /\
    forall l n r, multistep' tm p (cfgD k x l n (obj r)) (cfgD k' x' l (3*j+n) (beh r)).
Lemma go_trans p k x A k1 x1 B k2 x2 C {a b} : Go p k x A k1 x1 B a -> Go true k1 x1 B k2 x2 C b -> Go true k x A k2 x2 C (a+b).
Proof.
  intros (i & E & R) (j & F & S). exists (j+i). split;[lia|]. intros l n r. eapply evstep_progress_trans;[exact (moves_any p _ _ (R l n r))|].
  replace (3*(j+i)+n) with (3*j+(3*i+n)) by lia. apply S.
Qed.
(* Appending digits on the same tape changes only the width. *)
Lemma go_append k x obj k' y F z : dig k' y = dig k x ++ F ->
  (Z.of_nat (dsum F + 3 * length F) + tofs k = tofs k' + z)%Z ->
  (forall l n r, cfgD k x l n (obj r) = cfgD k' y l n r) ->
  Go false k x obj k' y (fun r=>r) z.
Proof.
  intros D A R. exists 0. split.
  - pose proof (width_digits k x). pose proof (width_digits k' y) as E.
    rewrite D, length_app, dsum_app in E. lia.
  - intros. rewrite R. apply evstep_refl.
Qed.
(* Passes that read c blanks. *)
Lemma passes_go k n x c j D : Raw k n x -> pass_to j c (dig k x) D -> exists y, dig k y = D /\ snd y <= 2 /\
  (Z.of_nat (3*j+cellsD k y) = Z.of_nat (cellsD k x) + Z.of_nat c)%Z /\
  forall l n r, cfgD k x l n ([S0]^^c *> r) -[tm]->* cfgD k y l (3*j+n) r.
Proof.
  intros (H & _) P. destruct x as [B lo].
  destruct (passes_run (isV k) (kT k) _ _ _ _ P ltac:(right; destruct k; auto) B lo H eq_refl) as (B' & lo' & -> & H' & R).
  exists (B', lo'). split; [reflexivity|]. split; [exact H'|]. split; [|exact R].
  pose proof (width_digits k (B, lo)). pose proof (width_digits k (B', lo')). pose proof (pass_width _ _ _ _ P). unfold dig in *. cbn [fst snd] in *. lia.
Qed.
(* From a value V the register reads any c <= V blanks with 4 | V - c. *)
Lemma eats n c : forall D, Inv D -> length D = S n -> (Z.of_nat c <= 2 * fs D)%Z -> ((2 * fs D - Z.of_nat c) mod 4 = 0)%Z ->
  {j & {D' | pass_to j c D D' /\ Inv D' /\ length D' = S n /\ (2 * fs D' = 2 * fs D - Z.of_nat c)%Z} }.
Proof.
  induction c as [c IH] using lt_wf_rec. intros D I L C M.
  destruct (Nat.eq_dec c 0) as [->|NZ]; [exists 0, D; repeat (split; [first [constructor|assumption]|]); lia|].
  destruct (next_read D I ltac:(lia)) as (j & a & D1 & R & B & I2 & V2 & M2).
  destruct (IH (c - a) ltac:(lia) _ I2 (eq_trans (proj2 (pass_width _ _ _ _ R)) L) ltac:(lia) ltac:(lia)) as (i & D2 & R3 & I3 & L3 & V3).
  exists (j + i), D2. split; [|split; [exact I3|split; [exact L3|lia]]]. replace c with (a + (c - a)) by lia. exact (pass_trans _ _ _ _ R _ _ _ R3).
Qed.
(* Leave the blanks that align the value in the gap. The next contact reads all the way to its residue. *)
Definition Rep (s : sst) x (G : N) := let '(k, n, Iv) := s in
  3 <= n /\ ((Iv + Z.of_N G) mod 4 <= Z.of_N G)%Z /\ Raw k n x /\ val k x = (Iv + Z.of_N G)%Z.
(* The old alignment needs at most three blanks in the new gap. *)
Lemma change_gap k n V V' x G G' : Rep (k, n, V) x G -> (N.min 3 G <= G')%N ->
  (V + Z.of_N G = V' + Z.of_N G')%Z -> Rep (k, n, V') x G'.
Proof. intros (Q & M & R) L E. unfold Rep. rewrite <- E. split; [exact Q|]. split; [lia|exact R]. Qed.
Definition kindS (s : sst) := let '(k, _, _) := s in k.
Definition cfgS (s : sst) := cfgD (kindS s).
Definition clS (s : sst) := cellsD (kindS s).
(* The length 2q + 1 + h of a register as a power of two *)
Lemma pow_dig q h : h <= 1 -> (pow (2 * q + 1 + h) = 2 * (Z.of_nat h + 1) * p4 q)%Z.
Proof.
  intro H. rewrite p4_eq, !Nat2Z.inj_add, !Z.pow_add_r, Nat2Z.inj_mul, Z.pow_mul_r by lia. destruct h as [|[|h]]; [| |lia];
    change (2 ^ Z.of_nat 2)%Z with 4%Z; change (2 ^ Z.of_nat 1)%Z with 2%Z; change (2 ^ Z.of_nat 0)%Z with 1%Z; lia.
Qed.
(* A word gives a string of digits. Every split of that string between
   the register and its tip gives the same tape. *)
Lemma word_at k H w : w <> [] ->
  {x | dig k x = H ++ dg w ++ [0] /\ snd x <= 2 /\ forall y, dig k y = dig k x ->
    enc (2 :: fst y) = rin (isV k) H w /\ tipD (isV k) (kT k) (snd y) = tin (isV k) (kT k) w}.
Proof.
  intro NE. destruct (word_form (isV k) w (fun _ => NE)) as (B & d & E & L & R & S).
  exists (H++B,d). rewrite E,<-bodyD_app. split;[reflexivity|]. split;[exact L|].
  intros [Y e] F. unfold dig in F. unfold rin. rewrite R,S. cbn [fst snd app] in *.
  destruct (isV k);cbn [bodyD tipD] in *;[|rewrite F;split;reflexivity].
  change (Y ++ [e] ++ [0] = (H++B) ++ [d] ++ [0]) in F. rewrite !(app_assoc _ [_] [0]) in F.
  apply app_inv_tail, app_inj_tail in F as [-> ->]. split;reflexivity.
Qed.
(* A word of nonnegative value gives a raw register at the same place. The head digit zero adds a bank, enough even for an irregular word. *)
Theorem of_word k a q I W G : a = 0 \/ a = 1 /\ (0 <= I + Z.of_N G)%Z -> 1 <= q -> length W = q -> (worth [a] W = I + Z.of_N G)%Z -> let s := atSize k 1 q I in
  {x | Rep s x G /\ (forall l n r, cfgS s x l n r = cfgK k [a] W l n r) /\
    (Z.of_nat (clS s x) + tofs k = Z.of_N (cellsW W) + 6*Z.of_nat q + Z.of_nat a + 8)%Z}.
Proof.
  intros A Q L E s.
  assert (NE : W <> []) by (intros ->; cbn in L; lia).
  pose proof E as V0. rewrite worth_digit, L in V0. pose proof (proj1 (Ew_range W)) as B. rewrite L in B. pose proof (four_pos (S q)).
  assert (Pos : (0 <= I + Z.of_N G)%Z) by (destruct A as [->|[_ A]]; lia).
  destruct (as_digits W [a] ltac:(destruct A as [->|[-> _]]; crunch)) as [I1 V]; [lia|]. rewrite E in V.
  destruct (word_at k [a] W NE) as (x & D & Hl & At). destruct (At x eq_refl) as [A' T].
  pose proof (width_digits k x) as C.
  exists x. unfold s, atSize, Rep, Raw, val, cfgS, cfgD, kindS, cfgK. rewrite D, A', T.
  rewrite D in C. cbn [app length dsum] in C |- *. rewrite !length_app, ?dsum_app, dg_len', ?dg_sum, L in *.
  cbn [length dsum] in C |- *. destruct (Ew_mod4 W) as [m M]. rewrite fourS in V0.
  split; [|split; [reflexivity|change (clS _ x) with (cellsD k x); lia]].
  split; [lia|]. split; [lia|]. split; [split; [exact Hl|split; [lia|exact I1]]|exact V].
Qed.
(* At a known offset one charge gives both the raw value and the width. *)
Lemma top_rep k q c I G : 1<=q -> 1<=c<=Lp q ->
  (I + Z.of_nat G = 6*aL q - topCost c q)%Z ->
  let s := atSize k 1 q I in {x | Rep s x (N.of_nat G) /\
    (forall l n r, cfgS s x l n r = cfgK k [0] (topWord q c) l n r) /\
    (Z.of_nat (clS s x) + tofs k = 4*Z.of_nat q + 9 + topCost c q - 3*Z.of_nat c)%Z}.
Proof.
  intros Q H E s. pose proof (top_price c q H) as P. pose proof (top_len q c) as L.
  destruct (of_word k 0 q I _ (N.of_nat G) (or_introl eq_refl) Q L ltac:(rewrite worth_digit,L;lia)) as (x & R & A & B).
  exists x. split;[exact R|]. split;[exact A|]. unfold s,topCost in *. lia.
Qed.
(* DOWN TO ZERO. With a longer gap the register uses up its value and stands as the word of value zero. *)
Theorem to_zero k h q I x G : h<=1 -> Rep (atSize k h q I) x G -> (I<=0)%Z -> let w := repeat pD q in
  exists j, (Z.of_nat j + 7*Z.of_nat q + 5 + 4*Z.of_nat h = Z.of_nat (clS (atSize k h q I) x) + I + Z.of_N G + tofs k)%Z /\
  forall l n r, cfgS (atSize k h q I) x l n ([S0]^^(N.to_nat G) *> r) -[tm]->*
    cfgR l (j+n) (enc (regD (isV k) (lead h 1) w)) (tc (tin (isV k) (kT k) w) *> [S0]^^(Z.to_nat (-I)) *> r).
Proof.
  intros EH (Q & _ & RawD & HV) Neg w. unfold val in HV. pose proof RawD as (_ & L & HI). pose proof (proj1 (sums _ HI)) as Pos. fold (fs (dig k x)) in Pos.
  destruct (eats (2*q+h) (Z.to_nat (I+Z.of_N G)) _ HI ltac:(lia) ltac:(lia) ltac:(lia)) as (j & D1 & Pass & I1 & L1 & V1).
  destruct (zero_word q h D1 EH I1 ltac:(lia) ltac:(lia)) as (i & Turns).
  destruct (passes_go k _ x _ _ _ RawD (pass_trans _ _ _ _ Pass _ _ _ Turns)) as (y & F & Hy & Cells & Go). rewrite Nat.add_0_r in Cells,Go.
  destruct (zero_letters q) as (_ & C0). pose proof (repeat_length pD q) as L0. fold w in C0,L0,F.
  destruct (word_at k (repeat 1 h) w ltac:(intros N;rewrite N in L0;cbn in L0;lia)) as (z & D0 & _ & At). destruct (At y ltac:(rewrite D0;exact F)) as [A T].
  assert (EG:N.to_nat G=Z.to_nat (I+Z.of_N G)+Z.to_nat (-I)) by lia.
  exists (3*(j+i)). split.
  - pose proof (width_digits k y) as CW. rewrite F,!length_app,!dsum_app,dg_sum,dg_len',L0,C0,repeat_length in CW.
    replace (dsum (repeat 1 h)) with h in CW by (destruct h as [|[|h]];[reflexivity|reflexivity|lia]). cbn [length dsum] in CW.
    change (clS _ x) with (cellsD k x). lia.
  - intros l n r. rewrite EG,<-lpow_add'. eapply evstep_trans;[exact (Go l n _)|]. unfold cfgD. rewrite A,T.
    replace (lead h 1) with (2 :: repeat 1 h) by (destruct h as [|[|h]];[reflexivity|reflexivity|lia]). apply evstep_refl.
Qed.
(* THE OVERFLOW. From there the head digit carries after q+1 rounds, in front of the last word. Its deficit is 2q+4 plus the cells of this word. *)
Lemma overflow k h q I x G g : h<=1 -> Rep (atSize k h q I) x G ->
  (I + topCost 1 q + 2 + Z.of_nat g = 0)%Z ->
  exists j, (Z.of_nat (j + 2 + 4*h) = Z.of_nat (clS (atSize k h q I) x) + I + Z.of_N G + tofs k - 4*Z.of_nat q)%Z /\
  forall l n r, cfgS (atSize k h q I) x l n ([S0]^^(N.to_nat G) *> r) -[tm]->*
    cfgR l (j+n) (enc (regD (isV k) (lead h 2) (WP q))) (tc (tin (isV k) (kT k) (WP q)) *> [S0]^^g *> r).
Proof.
  intros H R Room. pose proof (proj1 R) as Q. pose proof (cost_range 1 q). destruct (to_zero k h q I x G H R ltac:(lia)) as (j & C & Run).
  destruct (climb q [] eq_refl) as (t & _ & _ & V & _ & Turn). change (Nat.iter q _ _) with (WP q) in V,Turn. rewrite app_nil_r in V,Turn.
  rewrite last_worth,(proj1 (zero_letters q)) in V.
  exists (3*S q+j). split;[lia|]. intros l n r. eapply evstep_trans;[exact (Run l n r)|].
  replace (Z.to_nat (-I)) with (t+g) by lia. rewrite <-lpow_add',<-Nat.add_assoc.
  apply (Turn h (isV k) (kT k)); [lia|]. destruct k;[left;reflexivity|right;reflexivity|intros N;destruct q;[lia|discriminate N]].
Qed.
(* THE LIFE TO THE END. A register without a head digit overflows when its gap holds its value and the constant of its size, and the head walks back
   over the digits K of whoever stood there before. Nothing else of it is asked. *)
Theorem life_ends k q I x G g : Rep (atSize k 0%nat q I) x G -> (I + Tthr q + 2 + Z.of_nat g = 0)%Z ->
  exists y, (Z.of_nat y = Z.of_nat (clS (atSize k 0%nat q I) x + N.to_nat G) + I - 4 * Z.of_nat q + tofs k - 2)%Z /\
  forall l n r, cfgS (atSize k 0%nat q I) x l n ([S0]^^(N.to_nat G) *> r) -[tm]->+ CHr l [] [Tp] ([S0]^^(n + y) *> stop_tape (isV k) (kT k) q ([S0]^^g *> r)).
Proof.
  intros R Room.
  destruct (overflow k 0 q I x G g (Nat.le_0_l _) R Room) as (j & C & Run).
  exists j. split;[lia|]. intros l n r. eapply evstep_progress_trans;[exact (Run l n r)|].
  rewrite Nat.add_comm. exact (ovf_pp_wipe l _ _ _).
Qed.
(* A SIZE IS LOST. A register with a head digit whose gap is long enough leaves its count on the left as a mark and is the fresh register one size below.
   The value, the gap and the charge of the fresh word add to minus two. *)
Theorem backoff k p I x G g : 1 <= p -> Rep (atSize k 1 (S p) I) x G ->
  (I + topCost 3 p + 2 + Z.of_nat g = 0)%Z ->
  let s := atSize k 1 (S p) I in forall l n r, exists m,
    cfgS s x l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k [0] (wFresh p) (pushMark l m) 2 ([S0]^^g *> r) /\
    (Z.of_N m + 2 = Z.of_nat (n + clS s x) + I + Z.of_N G - 4 * Z.of_nat (S p) + tofs k)%Z.
Proof.
  intros Hp HR Room s l n r.
  destruct (shed_fresh (isV k) (kT k) p (kT_ok k) Hp) as (c & W & Step).
  destruct (overflow k 1 (S p) I x G (c+g) (le_n _) HR ltac:(lia)) as (j & C & Run).
  exists (N.of_nat (4+(j+n))). split;[|unfold s;lia]. eapply evstep_trans;[exact (Run l n r)|].
  rewrite <- lpow_add'. apply progress_evstep. unfold pushMark. rewrite Nat2N.id. exact (Step l (j+n) _).
Qed.
(* A life in raw digits. The value is fixed by the balance. Each cell
   gained or lost at the start adds or subtracts one blank on return. *)
Definition raw_life k q b (obj : side -> side) z (body : side -> side) :=
  let I := (-2 * aL q - 6 - b)%Z in let s := atSize k 1 q I in
  forall x G, Rep s x G -> forall l n r, exists y,
    cfgS s x l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->+ CHr l [] [Tp] ([S0]^^y *> body r) /\
    (Z.of_nat y = Z.of_nat (n + clS s x) + Z.of_N G + I + tofs k - 4*Z.of_nat q - 2 + Z.of_N z - 6*aL q)%Z.
(* At either opening the width and the value together count three cells per round. *)
Lemma opens k q b obj z body d : 1<=q -> d<=1 ->
  (topCost (3+d) q <= 8*aL q+6+b)%Z ->
  raw_life k q b obj z body -> let w := topWord q (3+d) in exists G,
  (Z.of_nat G + topCost (3+d) q = 8*aL q+6+b)%Z /\
  forall l r, cfgK k [0] w l 2 ([S0]^^G *> obj r) -[tm]->+
    CHr l [] [Tp] ([S0]^^(N.to_nat z - 3*d) *> body r).
Proof.
  intros Hq Hd Space Life. set (c:=3+d) in *. set (G:=Z.to_nat (8*aL q+6+b-topCost c q)).
  assert (E:(Z.of_nat G+topCost c q=8*aL q+6+b)%Z) by (unfold G;lia).
  exists G. split;[exact E|]. intros l r. set (I := (-2 * aL q - 6 - b)%Z).
  destruct (top_rep k q c I G Hq ltac:(pose proof (Lp_ge q);unfold c;lia) ltac:(unfold I;lia)) as (x & R & A & B).
  destruct (Life x _ R l 2 r) as (y & Run & Y). rewrite A,Nat2N.id in Run.
  replace y with (N.to_nat z-3*d) in Run by (unfold I,c in *;lia). exact Run.
Qed.
(* Each lower size uses its ordinary opening. The larger one pays its
   own gap and marker, preserving the balance. *)
Theorem drops k q b obj z body :
  1 <= q -> (topCost 3 q <= 8*aL q+6+b)%Z -> raw_life k q b obj z body ->
  raw_life k (S q) b obj (6*LpN (S q)) (fun r => [S1]^^6 *> [S0]^^(N.to_nat z) *> body r).
Proof.
  intros Hq Room Life x G R l n r. destruct (opens _ _ _ _ _ _ 0 Hq (Nat.le_0_l _) Room Life) as (g & E & Run).
  change (3+0) with 3 in E,Run. rewrite Nat.sub_0_r in Run.
  destruct (backoff k q _ x G g Hq R ltac:(cbn [Lp];lia) l n (obj r)) as (m & Step & Cost).
  exists (N.to_nat m). split; [|lia]. eapply evstep_progress_trans;[exact Step|].
  eapply progress_evstep_trans; [apply Run|]. apply walk_mark.
Qed.
(* THE DESCENT. A life at size q is a life at every larger size q+i: the word loses i sizes first. The way back leaves one marker for each of them,
   and all gaps are between 8 and 18 L(q+i) + 5. *)
Lemma descends k q b obj z body i : 1<=q -> (topCost 3 q <= 8*aL q+6+b)%Z -> 8<=N.to_nat z<=18*Lp q+5 -> raw_life k q b obj z body ->
  exists y ms, length ms=i /\ Forall (fun g=>8<=N.to_nat g<=18*Lp (q+i)+5) (y::ms) /\ raw_life k (q+i) b obj y (fun r=>trailR ms (body r)).
Proof.
  intros Hq Room Z Life.
  assert (Rooms : forall j, (topCost 3 (q+j) <= 8*aL (q+j)+6+b)%Z).
  { induction j as [|j IH];[rewrite Nat.add_0_r;exact Room|]. rewrite Nat.add_succ_r. pose proof (cost_range 3 (q+j)). pose proof (cost_range 3 (S (q+j))). pose proof (Lp_ge (q+j)). cbn [Lp]. lia. }
  induction i as [|i (y & ms & Len & F & IH)].
  - exists z,(@nil N). rewrite Nat.add_0_r. split;[reflexivity|]. split;[constructor;[exact Z|constructor]|exact Life].
  - rewrite (Nat.add_succ_r q i). exists (6*LpN (S (q+i)))%N,(y::ms). split;[cbn [length];lia|]. split.
    + constructor;[pose proof (Lp_ge (q+i));rewrite (Lp_S (q+i));lia|]. refine (Forall_impl _ _ F). cbn [Lp]. intros g G. lia.
    + exact (drops k (q+i) b obj y _ ltac:(lia) (Rooms i) IH).
Qed.
(* A nonnegative balance is the final gap after the train. *)
Theorem dies_raw k q g : 1 <= q ->
  raw_life k q (Z.of_nat g) (fun r => r) (6*LpN q) (train (endBy k) q g).
Proof.
  intros Hq. induction Hq as [|q Hq IH].
  - intros x G R l n r. change (Lp 1) with 5 in *.
    destruct (overflow k 1 1 _ x G (8+g) (le_n _) R ltac:(change (topCost 1 1) with 6%Z;lia)) as (j & C & Run).
    exists (j+n+4). split;[|change (Z.of_N (6*LpN 1)) with 30%Z;lia]. eapply evstep_progress_trans; [exact (Run l n r)|].
    rewrite <- (lpow_add' [S0] 8 g). change g with (0+g). rewrite train_zeros.
    eapply progress_evstep_trans; [exact (last_death k (l <* [S1]^^(j+n)) ([S0]^^g *> r))|].
    pose proof (wipe 1%sym (j+n) l ([S0]^^6 *> train (endBy k) 1 0 ([S0]^^g *> r))) as W.
    rewrite lpow_add' in W. replace (j+n+6) with (2+(j+n+4)) in W by lia. exact W.
  - apply drops;[exact Hq| |exact IH]. pose proof (Lp_ge q). pose proof (cost_range 3 q). lia.
Qed.
Corollary dies k q : 1 <= q -> forall l G g r, Z.of_nat G = (tollL q + Z.of_nat g)%Z ->
  cfgK k [0] (wFresh q) l 2 ([S0]^^G *> r) -[tm]->+ CHr l [] [Tp] (openTrain (endBy k) q g r).
Proof.
  intros Hq l G g r E. unfold tollL,bias in E.
  destruct (opens k q (Z.of_nat g) _ _ _ 0 Hq (Nat.le_0_l _) ltac:(change (3+0) with 3;lia)
    (dies_raw k q g Hq)) as (G' & H & Run).
  change (3+0) with 3 in H,Run. rewrite Nat.sub_0_r in Run. replace G with G' by lia. exact (Run l r).
Qed.
Local Open Scope Z_scope.
(* A register with a head digit, by its price Y. *)
Definition priced k M Y : sst := (atSize k 1%nat M (Y - 2)).
(* A REGISTER THAT COMES FROM A PLACE. C l r is the machine at this place, with the tape l on its left and r behind everything that is read. From there
   the register s comes to stand in its gap in front of r, with B cells in all. Its digits and its gap are the same for every l and r. *)
Definition comes s (B : Z) (C : side -> side -> Q * tape) := exists x G n, Rep s x G /\ Z.of_nat (n + clS s x + N.to_nat G) = B /\
  forall l r, C l r -[tm]->* cfgS s x l n ([S0]^^(N.to_nat G) *> r).
(* The same for one tape: the register s stands at c with B cells in all. Neither the next word nor the next step needs its digits. *)
Inductive holding s (B : nat) (l r : side) (c : Q*tape) : Prop :=
| holds W G n : Rep s W G -> (n + clS s W + N.to_nat G)%nat = B -> c = cfgS s W l n ([S0]^^(N.to_nat G) *> r) -> holding s B l r c.
Arguments holds {s B l r c W G} n _ _ _.
Lemma comes_holds {s B C} l r : comes s B C -> exists c M, C l r -[tm]->* c /\ Z.of_nat M = B /\ holding s M l r c.
Proof. intros (x & G & n & R & <- & At). do 2 eexists. split; [exact (At l r)|]. split; [reflexivity|exact (holds n R eq_refl eq_refl)]. Qed.
(* A REGISTER THAT STANDS, with a head digit and P+1 pairs. All that anyone reads of it are two numbers: its price y, and the mark m that it leaves on the
   stack when it moves on. *)
Definition stands P y (m:N) l r c := exists B, holding (priced K1 (S P) y) B l r c /\ Z.of_nat B = Z.of_N m - y + 4 * Z.of_nat P + 12.
(* The cells and the value together are the mark plus 2, adjusted for
   the carrier and the pairs. Counting the digits gives a lower bound. *)
Lemma token_low {k q h I B l r c} : holding (atSize k h q I) B l r c ->
  2*Z.of_nat q + 3*Z.of_nat h + 5 <= Z.of_nat B + I + tofs k - 4*Z.of_nat q.
Proof.
  intros [x G n (_ & _ & (H & L & A) & V) <- _]. pose proof (width_digits k x).
  pose proof (proj1 (sums _ A)). unfold val,fs in V. change (clS _ x) with (cellsD k x). lia.
Qed.

(** * 2. Contacts and prices *)
(* A register meets a marker, the end of a train or a frozen word, and takes it into its word: the table of contacts. What the register has left, its price,
   decides where it lands, whether it passes a train, wakes a word or starts a child, and a large register keeps a margin along a whole list of objects. *)

(** ** margin_range: The width of a register's range and the largest cost of one reading. *)
Local Open Scope nat_scope.
Local Open Scope sym_scope.
(* The half-width and the value measured from the middle give the distance to the nearer end. *)
Definition zl (s : sst) : Z := let '(_, n, _) := s in (2 ^ Z.of_nat n)%Z.
Definition center (s : sst) := let '(_, _, V) := s in (V - zl s)%Z.
Definition reserve (s : sst) := (zl s - Z.abs (center s))%Z.
(* The linear cost of an end is tiny beside the range. *)
Lemma end_small q : 21 <= q -> (1073741824 * (64 * Z.of_nat q + 400) <= 2 * p4 q)%Z.
Proof. intro H. destruct (line_below 34359738368 214748364800 21 q) as [_ L]; [apply Z.leb_le; reflexivity..|lia|lia]. Qed.
(* THE RANGE OF A GAP: a register of size P reads the gap g. Four blanks pay for every ordinary reading, and the value has room for g. *)
Definition ranged P (g:N) : Prop := (4<=Z.of_N g<=64*p4 P)%Z.
Lemma ranged_up P Q g : (P<=Q)%nat -> ranged P g -> ranged Q g.
Proof.
 intros L (A & B). split;[exact A|]. refine (Z.le_trans _ _ _ B (Zmult_le_compat_l _ _ 64 _ ltac:(lia))). rewrite !p4_eq. apply Z.pow_le_mono_r;lia.
Qed.
Lemma six_bound p P : p<=S P -> ranged P (6*LpN p).
Proof.
 intro H. unfold ranged. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
 pose proof (L_A p). pose proof (four_pos p).
 pose proof (compare_p4 p (S P) H) as B. rewrite fourS in B. lia.
Qed.
Lemma six_res j : rN (6 * LpN j) = 2.
Proof. unfold rN. destruct j; [reflexivity|]. rewrite Lp_S. lia. Qed.

(** ** reading_table: The table of single readings: what one word does to a register of any kind, value and residue. *)
Local Open Scope nat_scope.
(* What one word does to a register, for all kinds, words and residues.
   reads : the table;  next : the register reached.  The machine does it: read_raw. *)
(* One reading appends `more` base-four digits, so it multiplies the value by 4^more. A turn first reflects the value in its range and gives one binary digit
   back. *)
Record row := Row { kind : kd; turn : bool; more : nat; plus : Z }.
(* A marker is read at every residue. The end of a train is read at the residue two only, which the last marker leaves, and never by KV (train_front). *)
Definition reads (k : kd) (w : word) (b : nat) : option row :=
  match k, w, b with
  | KE, Mark, _ | K1, Mark, (0 | 2) => Some (Row k false 1 4)
  | K1, Mark, _ => Some (Row K1 false 1 28)
  | KV, Mark, 0 => Some (Row KV false 1 4)
  | KV, Mark, 1 => Some (Row K1 true 0 3)
  | KV, Mark, _ => Some (Row KE false 0 (-8 - 3 * Z.of_nat b))
  | KE, Long, 2 => Some (Row KV false 3 80)
  | KE, Short, 2 => Some (Row K1 false 2 16)
  | KE, Wide, 2 => Some (Row KE true 2 (-32))
  | K1, Long, 2 => Some (Row KE true 3 (-96))
  | K1, Short, 2 => Some (Row KV false 3 152)
  | K1, Wide, 2 => Some (Row K1 true 2 16)
  | _, _, _ => None
  end.
(* The rows of a frozen word, for a register of kind k behind b blanks. Only KV at b = 0 has none: there the word is the next digits. *)
Definition contact k b : row := match k, b with
  | KE, _ => Row KE true 1 (-8)
  | K1, _ => if Nat.even b then Row KE false 1 5 else Row K1 true 1 (-56)
  | KV, (0 | 1) => Row KE true 0 5 | KV, 2 => Row KE true 0 10 | KV, _ => Row KE true 0 13 end.
(* At an even K1 and at KV behind one blank the word is opened one pair further on, and the train that it leaves is shorter. *)
Definition gapOpened k b := match k, b with K1, _ => Nat.even b | KV, (0 | 1) => true | _, _ => false end.
(* One case for each of the six rows *)
Ltac rows k b := unfold contact, gapOpened in *; destruct k; [|destruct (Nat.even b)|destruct b as [|[|[|b]]]].
Definition train_size (o : bool) p := if o then p-1 else p.
Lemma size_near o p : p-1<=train_size o p<=p.
Proof. destruct o; cbn; lia. Qed.
(* One contact, at the end of the stack. touching : the register is of kind K1 or KV, and the word is no digits for it. *)
Definition touching k w b := match k, w, b with KE, _, _ | _, Mark, 0 => false | _, _, _ => true end.
(* The blanks behind the word that the contact uses. *)
Definition used k b := match k, b with KV, 1 => 0 | _, _ => 4 end.
(* What a row asks for, at every size of the register. A word read as digits needs no blanks. A contact takes four, except KV at
   the marker behind one blank. There the reflection can leave a residue of two and the contact takes none. *)
Definition fee k w b : Z := match k, w, b with KE, _, _ | _, Mark, 0 => 0 | KV, Mark, 1 => 2 | _, _, _ => 4 end.
Definition least k w b : Z := match k, w, b with
  | K1, Mark, 1 | KV, Mark, 0 => 0 | KV, Mark, 1 => 12 | KV, _, _ => 24
  | _, _, _ => Z.of_nat b end.
Lemma asks k w b : b < 4 -> (0 <= fee k w b <= 4 /\ 0 <= least k w b <= 24)%Z.
Proof. intro B. destruct b as [|[|[|[|b]]]]; [..|lia]; destruct k, w; cbn [fee least]; repeat split; apply Z.leb_le; reflexivity. Qed.
(* The row adds pairs of digits. A turn takes away one digit and reflects the value in the full width 2z. *)
Definition size e n := if turn e then 2 * more e + n - 1 else 2 * more e + n.
Definition valueOf (e : row) (W V g : Z) : Z := ((if turn e then (p4 (more e) * (W - V) + plus e) / 2 else p4 (more e) * V + plus e) - g)%Z.
Definition next (e : row) (s : sst) (g : Z) : sst :=
  let '(_, n, Iv) := s in (kind e, size e n, valueOf e (2 * zl s) Iv g).
Lemma p4_0 : p4 0 = 1%Z. Proof. reflexivity. Qed.
Lemma p4_1 : p4 1 = 4%Z. Proof. reflexivity. Qed.
Lemma p4_2 : p4 2 = 16%Z. Proof. reflexivity. Qed.
Lemma p4_3 : p4 3 = 64%Z. Proof. reflexivity. Qed.
(* The room of a reading: the register can pay, and the row with 28 stays below the top of the range. *)
Definition Room (e : row) (w : word) (s : sst) (g : Z) : Prop :=
  let '(k, n, Iv) := s in let b := bres Iv in let V := (Iv + Z.of_nat b)%Z in
  (fee k w b <= g /\ least k w b <= V /\ (turn e = true -> (4 <= n)%nat) /\ (plus e = 28 -> V + 8 <= 2 * zl s))%Z.
(* what every row shares: the bound of its constant, the residue it leaves, and the room between the two kinds *)
Definition half (e : row) : Z := if turn e then 2%Z else 1%Z.
Definition keep k X := if isV k then (256*X)%Z else (32*X)%Z.
(* The potential is the actual gap plus the weighted width. The
   coefficients times the fixed reserves are both 256 X. At each reading
   the width grows enough to pay two half-widths and the local charge. *)
Definition weight k := if isV k then 1%Z else 8%Z.
Definition grows k e cost := forall z z', (8 * half e <= z -> half e * z' = p4 (more e) * z ->
  weight k * z + 2 * z + Z.of_nat cost <= weight (kind e) * z')%Z.
(* The row translates by its constant and the gap translates back. Allow for
   their difference and for rounding down when the register turns. *)
Definition pays k e X g := (half e * keep (kind e) X + Z.abs (plus e - half e * g) + (half e - 1) <= p4 (more e) * keep k X)%Z.
Lemma row_fact k w b e : b < 4 -> reads k w b = Some e ->
  let u := if touching k w b then used k b else 0 in grows k e (b + length (cells w) + u) /\
  (forall X g, (1 <= X)%Z -> (0 <= g <= 96 * X)%Z -> pays k e X g) /\
  ((u = 0 \/ u = 4) /\ fee k w b = (Z.of_nat u + if turn e && (Nat.eqb (more e) 0) then 2 else 0)%Z) /\
  (if turn e then 2 <= more e /\ (plus e mod 8 = 0)%Z \/ more e = 0 /\ b = 1 /\ plus e = 3%Z
   else ((p4 (more e) * Z.of_nat b - plus e) mod 4 = 0)%Z).
Proof.
  intro B. destruct b as [|[|[|[|b]]]]; [..|lia]; clear B; destruct k, w; intro E; try discriminate E; apply Some_inj in E; subst e;
    unfold grows, pays, weight, half, keep; cbn [plus more turn kind isV touching used fee Nat.eqb andb length cells Dd Db Dv mk6]; rewrite ?p4_0, ?p4_1, ?p4_2, ?p4_3; repeat split; intros; lia.
Qed.

(** ** raw_table: The table of readings on raw digits: the word is digits already, or it takes one contact. *)
Definition gives e b u n V V' : Prop :=
  (if turn e then 2 * (V' + Z.of_nat u) = p4 (more e) * (2 * pow n - V + Z.of_nat b) + plus e
   else V' + Z.of_nat u = p4 (more e) * (V - Z.of_nat b) + plus e)%Z.
(* A register of n digits and value V meets the object: afterwards it has the kind, the length and the value that the row e gives. *)
Definition Step p k e b u obj beh n V width := forall x, Raw k n x -> val k x = V ->
  exists x', Raw (kind e) (size e n) x' /\ gives e b u n V (val (kind e) x') /\ Go p k x obj (kind e) x' beh (Z.of_nat (b+width+u)).
(* A contact keeps the stack K. Its change in width depends only on
   the new suffix F, even though the register takes K in reverse. *)
Definition pushed K D := (Z.of_nat (dsum D + 3 * length D) - Z.of_nat (dsum K + 3 * length K))%Z.
Lemma pushed_suffix K F : pushed K (rev K ++ F) = Z.of_nat (dsum F + 3 * length F).
Proof. unfold pushed. rewrite length_app, length_rev,dsum_app,dsum_rev. lia. Qed.
Ltac tables w b e := destruct w; destruct b as [|[|[|[|b]]]]; cbn [reads]; intros H; try discriminate H; try lia; apply Some_inj in H; subst e.
Ltac nums := unfold size, gives in *; cbn [turn kind more plus] in *; rewrite ?p4_0, ?p4_1, ?p4_2, ?p4_3 in *.
Ltac facts := unfold Raw, val, dig; cbn [isV kind bodyD fst snd]; rewrite <- ?app_assoc; cbn [app];
  split; [clear; rewrite pushed_suffix; cbn [kind length dsum tofs cells Dd Db Dv mk6]; lia|];
  unfold fs; rewrite length_app, length_rev, rev_app_distr, rev_involutive; cbn [length rev app]; nums; totals; repeat split; first [assumption|lia].
(* 1. The word already is the next digits of the register. *)
Definition ends w g := match w with Mark => [g; 0] | Short => [g; 0; 1; 0] | Long => [g; 0; 0; 0; 1; 0] | Wide => [g; 1; 0] end.
(* A register of kind KE at any word, and every register that stands right at the mark: the machine does not move at all.
   The cells of the word, read as digits, are the new end of the register. *)
Lemma row_digits k w b e n V : reads k w b = Some e -> k = KE \/ w = Mark /\ b = 0 -> b <= 3 -> (Z.of_nat b <= V)%Z ->
  Step false k e b 0 (fun r => [S0]^^b *> cells w *> r) (fun r => r) n V (length (cells w)).
Proof.
  intros H C Hb P [D lo] (Hl & L & HI) HV. unfold val, fs in HV.
  destruct (sums _ HI) as (_ & T & S). rewrite length_rev, L in S.
  exists (match kind e, k with KV, KV => (D ++ [lo; 0], 0) | KV, _ => (D ++ [b; 0; 0; 0], 1) | _, _ => (D ++ ends w b, 0) end). revert H.
  destruct k; [tables w b e|destruct C as [|[-> ->]]; [discriminate|]; intro H; apply Some_inj in H; subst e..].
  all: unfold Raw, val, dig in *; cbn [isV kind bodyD fst snd ends] in *; unfold fs; rewrite <- ?app_assoc in *; cbn [app] in *; rewrite ?length_app, ?rev_app_distr in *;
    cbn [length] in *; (split; [split; [lia|split; [nums; lia|crunch]]|split; [nums; crunch|]]).
  all: eapply go_append; [unfold dig;cbn [isV kind bodyD fst snd];rewrite <- ?app_assoc;reflexivity|reflexivity|].
  all: intros; unfold cfgD, cfgR, CHr; cbn [isV kT tipD fst snd]; change (2 :: D ++ ?F) with ((2 :: D) ++ F); rewrite enc_app, rs_app;
    try (destruct lo as [|[|[|lo]]]; [| | |lia]); reflexivity.
Qed.
(* 2. THE ARRIVAL, for every kind. *)
(* The head in front of an object behind b blanks: what the stack holds, and what stands between it and the object. Two blanks move one unit on the stack. *)
Definition under k b c (K : list nat) := if isV k then K else c + b / 2 :: K.
Definition held k b (S : list nat) := if isV k then S else b / 2 :: S.
Definition ahead k b c : list sym := if isV k then tc (tailOf c) ++ [S0]^^b else tc (kT k) ++ [S0]^^(b mod 2).
Definition at_object k b c K l m R := CBr (base l m) (stkL (held k b (under k b c K))) [] (ahead k b c *> R).
Lemma arrive k b y c K : b <= 3 -> snd y <= 2 -> dsc [] (dig k y) = DEnd (0 :: c :: K) -> forall a n R,
  cfgD k y a n ([S0]^^b *> R) -[tm]->+ at_object k b c K a (3 + n) R.
Proof.
  intros B Hy E a n R. destruct y as [D lo]. unfold at_object, held, under, ahead, cfgD. destruct k; cbn [isV] in *.
  3: { (* The digit of a V tail is already there. A 2 first merges into the stack. *)
    unfold dig in E. cbn [isV bodyD fst snd] in E. rewrite dsc_app in E. destruct (dsc [] D) as [|Ks|] eqn:HS; try discriminate.
    apply (touch_walk _ _ _ _ _ _ HS). rewrite Str_app_assoc. cbn [snd] in Hy |- *.
    destruct lo as [|[|[|lo]]]; [injection E as <- <-; apply evstep_refl|injection E as <- <-; apply evstep_refl| |lia].
    destruct Ks as [|[|p] [|pp Ks]]; try discriminate. injection E as <- <-.
    change (stkL (0 :: pp :: Ks)) with (2 :: 2 + pp :: stkL Ks). apply st_merge_end. }
  all: apply (touch_walk _ _ _ _ _ _ E); rewrite Str_app_assoc;
    destruct b as [|[|[|[|b]]]]; [..|lia]; cbn [Nat.div Nat.modulo Nat.divmod fst snd Nat.sub]; rewrite ?Nat.add_0_r, ?Nat.add_1_r; try apply evstep_refl;
    first [apply st_merge_end|apply st_merge1].
Qed.
(* A register at a contact. The two top digits are bits, and the value is divisible by four,
   so they are 0 and c. K is the rest of the stack. *)
Definition Stack n V c K := AK K /\
  (0 <= fst (st K) /\ 0 <= snd (st K) /\ 8 * fst (st K) = V - 4 + 4 * Z.of_nat c /\ 8 * snd (st K) = 2 * pow (S (S n)) - 4 - V - 4 * Z.of_nat c)%Z /\
  length K = n /\ c <= 1.
(* After any run of passes, arrive with a stack and count the cells for
   any suffix that the object will put on it. The witness is the same
   whether the register returns or its digits stay on the left. *)
Lemma at_stack k n x j a D : Raw k (S (S n)) x -> pass_to j a (dig k x) D ->
  Inv D -> (2*fs D mod 4 = 0)%Z ->
  {i & {c & {K | Stack n (2*fs D) c K /\
    (forall k' y z, (pushed K (dig k' y)+tofs k=Z.of_nat (3+c)+tofs k'+z)%Z ->
      (Z.of_nat (3*i+cellsD k' y)=Z.of_nat (cellsD k x+a)+z)%Z) /\
    forall b, b<=3 -> forall l m r, cfgD k x l m ([S0]^^(a+b) *> r) -[tm]->+ at_object k b c K l (3*i+m) r} } }.
Proof.
  intros H P I M. pose proof (eq_trans (proj2 (pass_width _ _ _ _ P)) (proj1 (proj2 H))) as L. destruct (sums _ I) as (A0 & _ & S0). rewrite length_rev, L in S0.
  destruct (to_end D I) as (u & D' & K & R & E & A & F & LK & B & _).
  pose proof (dsc_law D' []) as N. rewrite E in N.
  rewrite L in LK. destruct K as [|z [|c K]]; [discriminate LK|discriminate LK|]. destruct B as [Z C]. unfold fs in M. rewrite <- F in M, S0, A0.
  assert (z = 0) as -> by (clear - Z M; totals; lia).
  exists (S (j+u)), c, K. split.
  { destruct A as (_ & _ & A). destruct (sums _ A) as (_ & Y & _).
    unfold fs. rewrite <- F. cbn [length] in LK. clear - A S0 A0 LK L C Y. crunch. }
  cbn [dsum length] in N,LK.
  pose proof (pass_trans _ _ _ _ P _ _ _ R) as T. rewrite Nat.add_0_r in T.
  destruct (passes_go k _ x _ _ _ H T) as (y & <- & Hy & Cost & Run). split.
  - clear - LK N Cost Hy. intros k' w z Z0. pose proof (width_digits k y). pose proof (width_digits k' w). unfold pushed in Z0. lia.
  - intros b B l m r. rewrite <- lpow_add'. eapply evstep_progress_trans; [exact (Run l m _)|].
    replace (3*S (j+u)+m) with (3+(3*(j+u)+m)) by lia. exact (arrive k b y c K B Hy E l _ _).
Qed.
(* Pass to the object once, for every kind. Its action on the tape needs only the bit c.
   Its action on the two sums uses only the equations of Stack. *)
Theorem touches k k' b n n' obj beh (aft : nat -> list nat -> reg) (P : Z -> Prop) V x z :
  b <= 3 -> (V mod 4 = 0)%Z ->
  (forall c K l m r, c <= 1 -> at_object k b c K l m (obj r) -[tm]->* cfgD k' (aft c K) l m (beh r)) ->
  Raw k (S (S n)) x -> val k x = V -> (forall c K, Stack n V c K -> (pushed K (dig k' (aft c K)) + tofs k = Z.of_nat (3+c) + tofs k' + z)%Z /\
    Raw k' n' (aft c K) /\ P (val k' (aft c K))) ->
  exists x', Raw k' n' x' /\ P (val k' x') /\ Go true k x (fun r => [S0]^^b *> obj r) k' x' beh z.
Proof.
  intros B M T H <- F. pose proof H as (_ & _ & I).
  destruct (at_stack k n x 0 0 _ H (pass0 _) I M) as (i & c & K & S & Cost & Run).
  destruct (F c K S) as (Z0 & R' & HP). destruct S as (_ & _ & _ & C).
  exists (aft c K). split; [exact R'|]. split; [exact HP|]. exists i. split.
  - rewrite (Cost _ _ _ Z0), Nat.add_0_r. reflexivity.
  - intros l m r. exact (progress_evstep_trans _ _ _ _ (Run b B l m (obj r)) (T c K l (3*i+m) r C)).
Qed.
(* THE DIGITS OF A CONTACT with the word w behind b blanks: P are pushed on the stack, p and Dr stand in front of them. For the kind K1, d = b / 2 is
   the digit that the gap has left on the stack, and for the kind KV, c is the last digit, which stands on the tape. *)
Definition tip k w b c : list nat * nat * list nat := let d := b / 2 in match k, w with
  | KV, _ => if b =? 1 then ([], c + 2, []) else ([], c + b + 3, [0])
  | _, Mark => if b =? 2 then ([], 1, [1; 0]) else ([], 2 + d, [0; 0])
  | _, Short => ([0; d], 2, [0; 0])
  | _, Long => ([0; 0; 0; d], 2, [0])
  | _, Wide => ([1], 2, [0; 0]) end.
Lemma contact_digits k w b e c : reads k w b = Some e -> touching k w b = true -> b <= 3 -> c <= 1 -> let '(P, p, Dr) := tip k w b c in forall l S r,
  CBr l (stkL (held k b S)) [] (ahead k b c *> cells w *> [S0]^^(used k b) *> r) -[tm]->*
  CHr l (stkL (P ++ S)) (repeat Tp p ++ T1 :: enc Dr) (tc (tipD (isV (kind e)) (kT (kind e)) 0) *> r).
Proof.
  intros H M B C. revert M. revert H. destruct k; [discriminate 2|clear C|destruct c as [|[|c]]; [| |lia]]; tables w b e; intro M; try discriminate M.
  all: cbv beta iota zeta delta [tip]; intros l S r; unfold CBr, CHr; cbn; set (L := ls l (map _ _)); cbv [mk6 Dd Db Dv lpow Str_app app tc rc rs]; es' & L r.
Qed.
(* The register behind a contact. K is the stack without its first digit 0 and the digit c. *)
Definition turned k w b c (K : list nat) : reg := let '(P, p, Dr) := tip k w b c in (rev (under k b c K) ++ rev P ++ p :: Dr, 0).
Lemma contact_reg k w b e c K : reads k w b = Some e -> touching k w b = true -> b <= 3 -> c <= 1 -> forall a n r,
  at_object k b c K a n (cells w *> [S0]^^(used k b) *> r) -[tm]->* cfgD (kind e) (turned k w b c K) a n r.
Proof.
  intros H M B C a n r. pose proof (contact_digits k w b e c H M B C) as E. unfold cfgD, turned, at_object.
  destruct (tip k w b c) as [[P p] Dr]. eapply evstep_trans; [apply E|]. eapply evstep_trans; [apply push_run|]. rewrite rev_app_distr, <- app_assoc. apply evstep_refl.
Qed.
(* THE CONTACT as a row of the table, for both kinds *)
Lemma row_touch k w b e n V : reads k w b = Some e -> touching k w b = true -> b <= 3 -> (V mod 4 = 0)%Z -> (least k w b <= V)%Z ->
  (plus e = 28 -> V + 8 <= 2 * pow (S (S n)))%Z -> Step true k e b (used k b) (fun r => [S0]^^b *> cells w *> [S0]^^(used k b) *> r) (fun r => r) (S (S n)) V (length (cells w)).
Proof.
  intros H I Hb M P Q x R HV.
  apply (touches k (kind e) b n _ (fun r => cells w *> [S0]^^(used k b) *> r) (fun r => r)
    (turned k w b) (gives e b (used k b) (S (S n)) V) V x _ Hb M); [|exact R|exact HV|].
  - intros c K l m r C. exact (contact_reg k w b e c K H I Hb C l m r).
  - intros c K (A & S1 & S2 & C). unfold turned. revert I P Q. revert H. destruct k; [discriminate 2| |]; tables w b e; intros I P Q; try discriminate I;
      cbn [least plus] in P, Q; try specialize (Q eq_refl); cbn [tip under isV Nat.div Nat.divmod Nat.eqb fst Nat.sub rev app used]; facts.
Qed.
Ltac pows := rewrite ?Nat2Z.inj_succ, ?Z.pow_succ_r in * by lia.
(* In a gap the register reads c blanks: its value falls by c and its length stays. *)
Lemma reads_down k n x c obj : Raw k (S n) x -> (Z.of_nat c <= val k x)%Z -> ((val k x - Z.of_nat c) mod 4 = 0)%Z ->
  exists y, Raw k (S n) y /\ (val k y = val k x - Z.of_nat c)%Z /\ Go false k x (fun r => [S0]^^c *> obj r) k y obj (Z.of_nat c).
Proof.
  intros R C M. destruct (eats n c _ (proj2 (proj2 R)) (proj1 (proj2 R)) C M) as (j & D & P & I & L & V).
  destruct (passes_go k _ x c j D R P) as (y & <- & Hy & E & G). exists y. split; [exact (conj Hy (conj L I))|]. split; [exact V|].
  exists j. split; [exact E|intros; apply G].
Qed.
Local Open Scope Z_scope.
Definition credit (s : sst) := weight (kindS s) * zl s.
Lemma rep_range k m V x G : Rep (k, m, V) x G -> 0 <= V + Z.of_N G <= 2 * zl (k, m, V).
Proof.
  intros (_ & _ & (_ & L & I) & HV).
  destruct (sums _ I) as (F & S & E). rewrite length_rev, L in E.
  unfold val, fs in HV. unfold zl. lia.
Qed.
Local Open Scope nat_scope.
(* The width and the margin grow by the same factor, 4^more divided by half.
   Before dividing, subtract the size of the translation by the row and gap together. *)
Lemma next_laws e k m Iv g : 1 <= m ->
  let s := (k, m, Iv) in let t := next e s g in
  (half e * zl t = p4 (more e) * zl s)%Z /\
  (p4 (more e) * reserve s <= half e * reserve t + Z.abs (plus e - half e * g) + (half e - 1))%Z.
Proof.
  intros Q s t.
  assert (Scale : (pow (2 * more e + m) = p4 (more e) * pow m)%Z).
  { rewrite p4_eq, Nat2Z.inj_add, Nat2Z.inj_mul, Z.pow_add_r, Z.pow_mul_r by lia. reflexivity. }
  (* A turn negates the centered value before the translation. *)
  assert (A : (half e * zl t = p4 (more e) * zl s /\
    center t = ((if turn e then - (p4 (more e) * center s) else p4 (more e) * center s) + plus e) / half e - g)%Z).
  { unfold t, s, next, center, zl, half, size, valueOf. destruct (turn e); [|split; lia].
    replace (2 * more e + m) with (S (2 * more e + m - 1)) in Scale by lia.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in Scale by lia. split; lia. }
  destruct A as (W & V). split; [exact W|].
   unfold reserve. rewrite !Z.mul_sub_distr_l, W, V.
  replace (p4 (more e) * Z.abs (center s))%Z with (Z.abs (p4 (more e) * center s)) by
    (rewrite Z.abs_mul, (Z.abs_eq (p4 _)) by lia; reflexivity).
  clear. unfold half. destruct (turn e); lia.
Qed.
(* A step consumes len cells, charged both to the physical tape and to the
   potential. *)
Definition StepD p (s : sst) (obj beh : side -> side) (s' : sst) len := forall x G, Rep s x G -> exists x' G' j, Rep s' x' G' /\
  (Z.of_nat len + credit s + Z.of_N G <= credit s' + Z.of_N G')%Z /\ j + clS s' x' + N.to_nat G' = clS s x + N.to_nat G + len /\
  forall l n r, multistep' tm p (cfgS s x l n ([S0]^^(N.to_nat G) *> obj r)) (cfgS s' x' l (j + n) ([S0]^^(N.to_nat G') *> beh r)).
Lemma step_join {p s o b s1 c s2 i1 i2} : StepD p s o b s1 i1 -> StepD false s1 b c s2 i2 -> StepD p s o c s2 (i1 + i2).
Proof.
  intros A B x G R. destruct (A x G R) as (y & H & i & S & E & X & P). destruct (B y H S) as (z & K & j & T & F & Y & Q).
  exists z, K, (j + i). split; [exact T|]. split; [lia|]. split; [lia|]. intros l n r. rewrite <- Nat.add_assoc. specialize (P l n r). specialize (Q l (i + n) r).
  destruct p; [exact (progress_evstep_trans _ _ _ _ P Q)|exact (evstep_trans _ _ _ _ P Q)].
Qed.
(* A register that comes from a place reads on from there. *)
Lemma comes_step {p s o s1 len B C} : StepD p s o (fun r => r) s1 len -> comes s B C -> comes s1 (B + Z.of_nat len) (fun l r => C l (o r)).
Proof.
  intros A (x & G & n & R & E & At). destruct (A x G R) as (y & H & i & S & _ & X & P). exists y, H, (i+n). split; [exact S|]. split; [lia|].
  intros l r. exact (evstep_trans _ _ _ _ (At _ _) (moves_any _ _ _ (P l n r))).
Qed.
(* A register that is held takes a step: it is held again, and the cells passed are added. *)
Lemma pass_word {p s obj beh s' len B l r c} : StepD p s obj beh s' len -> holding s B l (obj r) c ->
  exists d, multistep' tm p c d /\ holding s' (B + len) l (beh r) d.
Proof.
  intros Step [W G n R <- ->]. destruct (Step W G R) as (X & T & j & A & _ & E & Run).
  eexists. split; [exact (Run l n r)|]. refine (holds (j + n) A _ eq_refl). lia.
Qed.
(* A step works in front of any remaining tape. *)
Lemma step_front {p s o c s1 len} b : StepD p s o c s1 len -> StepD p s (fun r => o (b r)) (fun r=>c (b r)) s1 len.
Proof. intros A x G R. destruct (A x G R) as (y & H & i & S & E & X & P). exists y, H, i. exact (conj S (conj E (conj X (fun l n r => P l n _)))). Qed.
(* A complete reading: the register consumes its object. *)
Definition StepOKL s obj len s' := StepD false s obj (fun r => r) s' len.
(* THE LANDING. After the contact the two blanks that the next register may need for its residue stay in the gap. *)
Theorem land p k m I e obj beh g width : (turn e = true -> 4 <= m) ->
  let V := (I + Z.of_nat (bres I))%Z in (0 <= V)%Z ->
  (forall n, m = S (S n) -> (V mod 4 = 0)%Z ->
   exists u, grows k e (bres I + width + u) /\ u <= g /\
     (2 + u <= g \/ if turn e then 2 <= more e /\ ((plus e - 2 * Z.of_nat u) mod 8 = 0)%Z
      else ((plus e - p4 (more e) * Z.of_nat (bres I) - Z.of_nat u) mod 4 = 0)%Z) /\
     Step p k e (bres I) u (fun r => [S0]^^(bres I) *> obj r) (fun r => [S0]^^(g - u) *> beh r) (S (S n)) V width) ->
  StepD p (k, m, I) obj beh (next e (k, m, I) (Z.of_nat g)) (width + g).
Proof.
  intros Q2 V V0 Contact x GN HR. pose proof (proj2 (rep_range _ _ _ _ _ HR)) as Up.
  destruct HR as (Q & M & R & HV). subst V. destruct m as [|[|n]]; [lia|lia|]. set (G := N.to_nat GN).
  replace (Z.of_N GN) with (Z.of_nat G) in * by lia. destruct (bres_spec I) as (d & E & B). set (b := bres I) in *.
  destruct (Contact n eq_refl ltac:(lia)) as (u & Grow & U & O & ST).
  (* The read consumes at most two half-widths, then the residue, word and blanks. *)
  assert (Range : (8 * half e <= zl (k, S (S n), I))%Z).
  { clear - Q Q2. unfold zl, half. destruct (turn e); [change (pow 4 <= pow (S (S n)))%Z|change (pow 3 <= pow (S (S n)))%Z]; apply Z.pow_le_mono_r; lia. }
  specialize (Grow _ _ Range (proj1 (next_laws e k (S (S n)) I (Z.of_nat g) ltac:(lia)))).
  destruct (reads_down k (S n) x (G - b) (fun r => [S0]^^b *> obj r) R ltac:(lia) ltac:(rewrite HV; lia)) as (y & RY & VY & G1).
  destruct (ST y RY ltac:(lia)) as (z & RZ & VZ & G2).
  assert (C : (val (kind e) z mod 4 <= Z.of_nat (g - u))%Z).
  { destruct O as [O|O]; [unfold val; lia|]. unfold gives in VZ. destruct (turn e).
    - destruct (more e) as [|[|i]]; [lia|lia|]. rewrite !fourS in VZ. lia.
    - destruct (more e) as [|i]; [rewrite p4_0 in VZ,O; lia|]. rewrite fourS in VZ,O. lia. }
  exists z, (N.of_nat (g - u)). rewrite Nat2N.id.
  destruct G1 as (j1 & E1 & G1), G2 as (j2 & E2 & G2). exists (3 * j2 + 3 * j1).
  unfold next. split; [|split; [clear - Grow Up V0 U; unfold next in Grow; unfold credit; cbn [kindS]; lia|]].
  { unfold Rep. rewrite nat_N_Z. split; [clear - Q Q2; unfold size; destruct (turn e); lia|].
    unfold gives, valueOf, zl in *. destruct (turn e); split; [lia|split; [exact RZ|lia]|lia|split; [exact RZ|lia]]. }
  split.
  { unfold clS. cbn [kindS]. fold G. lia. }
  intros l i r. fold G.
  replace G with ((G - b) + b) at 1 by lia. rewrite <- lpow_add', <- Nat.add_assoc.
  destruct p; [exact (evstep_progress_trans _ _ _ _ (G1 l i r) (G2 l (3 * j1 + i) r))|exact (evstep_trans _ _ _ _ (G1 l i r) (G2 l (3 * j1 + i) r))].
Qed.
(* A step works in front of any tape. *)
Lemma step_rest p k e b u obj beh n V width g : Step p k e b u obj beh n V width ->
  Step p k e b u (fun r => obj ([S0]^^g *> r)) (fun r => beh ([S0]^^g *> r)) n V width.
Proof. intros H x R HV. destruct (H x R HV) as (y & S & P & j & E & G). exists y. split; [exact S|]. split; [exact P|]. exists j. exact (conj E (fun l n0 r => G l n0 _)). Qed.
(* A step that uses u blanks behind the word leaves the other g - u blanks of a wider gap where they are. *)
Lemma with_gap p k e b u g w n V : u <= g -> Step p k e b u (fun r => [S0]^^b *> cells w *> [S0]^^u *> r) (fun r => r) n V (length (cells w)) ->
  Step false k e b u (fun r => [S0]^^b *> cells w *> [S0]^^g *> r) (fun r => [S0]^^(g - u) *> r) n V (length (cells w)).
Proof.
  intros U H x R HV. destruct (H x R HV) as (y & S & P & j & E & G). exists y. split; [exact S|]. split; [exact P|]. exists j. split; [exact E|]. intros.
  replace g with (u + (g - u)) at 1 by lia. rewrite <- lpow_add'. exact (moves_any _ _ _ (G l n0 ([S0]^^(g - u) *> r))).
Qed.
(* THE TABLE. A register in front of any word: it reads its gap down to the residue b of I modulo 4, meets the word in one of these two ways,
   and stands in the gap g behind the word as the next state, `next`, says. Nothing is asked of its digits, and of its value only the room of the row. *)
Theorem read_raw k m I w g e : reads k w (bres I) = Some e -> Room e w (k, m, I) (Z.of_N g) ->
  StepOKL (k, m, I) (fun r => cells w *> [S0]^^(N.to_nat g) *> r) (length (cells w) + N.to_nat g) (next e (k, m, I) (Z.of_N g)).
Proof.
  rewrite <- N_nat_Z. generalize (N.to_nat g). clear g. intro g.
  intros H (F & Lo & Q2 & T). destruct (bres_spec I) as (_ & _ & B). set (b := bres I) in *.
  set (V := (I + Z.of_nat b)%Z) in *. pose proof (asks k w b B).
  destruct (row_fact _ _ _ _ B H) as (Grow & _ & (Pay & Fee) & End).
  apply (land false k m I e _ (fun r => r) g (length (cells w)) Q2); [fold b V; lia|].
  fold b V. intros n -> M. unfold zl in T.
  set (u := if touching k w b then used k b else 0) in *.
  assert (U : u <= g) by (destruct (turn e && (more e =? 0)); lia).
  exists u. split; [exact Grow|]. split; [lia|]. split.
  - destruct (turn e); [destruct End as [A|(E & _)]|]; try (right; lia). left. rewrite E in Fee. cbn [andb Nat.eqb] in Fee. lia.
  - unfold u in *. destruct (touching k w b) eqn:Mt.
    + apply (with_gap true k e b (used k b) g w _ _ U).
      exact (row_touch k w b e n V H Mt ltac:(lia) M Lo ltac:(intro A; specialize (T A); lia)).
    + assert (D : k = KE \/ w = Mark /\ b = 0) by (destruct k, w, b as [|[|b]]; try discriminate Mt; auto).
      apply (with_gap false _ _ _ _ _ _ _ _ (Nat.le_0_l _)). apply (row_digits k w b e _ V H D ltac:(lia)).
      destruct D as [->|[_ ->]]; [exact Lo|lia].
Qed.

(** ** reading_step: One step of a register over an object, the number of cells it passes against the loss of value, and how steps are put together. *)
Lemma StepOKL_trans s o1 a1 s1 o2 a2 s2 : StepOKL s o1 a1 s1 -> StepOKL s1 o2 a2 s2 -> StepOKL s (fun r => o1 (o2 r)) (a1 + a2) s2.
Proof. intros A B. exact (step_join (step_front o2 A) B). Qed.
Lemma StepOKL_id s : StepOKL s (fun r => r) 0 s.
Proof. intros W G HR. exists W, G, 0. split; [exact HR|]. split; [lia|]. split; [lia|]. intros. apply evstep_refl. Qed.
(* The size at arrival bounds the distance read plus the value left. *)
Lemma way_length {p s obj beh len k h q I W G} : StepD p s obj beh (atSize k h q I) len -> Rep s W G -> h<=1 ->
  (Z.of_nat len + I <= 40 * p4 q)%Z.
Proof.
  intros T R H. destruct (T W G R) as (W' & G' & _ & R' & A & _).
  pose proof (rep_range _ _ _ _ _ R') as Up.
  assert (P : (0 <= credit s)%Z).
  { unfold credit, weight. destruct s as [[j n] J]. unfold zl. apply Z.mul_nonneg_nonneg; [destruct (isV _);lia|apply Z.pow_nonneg;lia]. }
  unfold credit at 2 in A. unfold atSize, zl, weight in A,Up. cbn [kindS] in A.
  rewrite pow_dig in A,Up by lia.
   destruct (isV k); nia.
Qed.
(* THE READING OF A TAPE. The register s reads the tape X down to its rest Y and then satisfies P. Where no value is asked for, every step is of this form:
   a marker, the end of a train, a frozen word and a contact, which puts a train in the place of the word. They compose by reads_bind. *)
Definition reads_to (s : sst) (X Y : side) (P : sst -> Prop) : Prop := exists len e, StepD false s (fun _ => X) (fun _ => Y) e len /\ P e.
Lemma reads_step {p s o c e len} r (P : sst -> Prop) : StepD p s o c e len -> P e -> reads_to s (o r) (c r) P.
Proof.
  intros A H. exists len, e. split; [|exact H]. intros x G R. destruct (A x G R) as (y & H' & i & S & E & X & Run). exists y, H', i.
  exact (conj S (conj E (conj X (fun l n _ => moves_any _ _ _ (Run l n r))))).
Qed.
Lemma reads_here s X (P : sst -> Prop) : P s -> reads_to s X X P.
Proof. exact (reads_step X P (StepOKL_id s)). Qed.
Lemma reads_bind {s X Y Z P Q} : reads_to s X Y P -> (forall e, P e -> reads_to e Y Z Q) -> reads_to s X Z Q.
Proof. intros (l & e & A & H) K. destruct (K e H) as (l2 & e2 & B & H2). exists (l + l2), e2. exact (conj (step_join A B) H2). Qed.
(* A train by its run. Read s w g d : from s the word w with g blanks behind it leads to d;  Train s gs d : the markers with the gaps gs do.
   They compose by StepOKL_trans; the register d is a value of the statement, no function computes it. *)
Definition Read (s : sst) (w : word) (g : N) (d : sst) : Prop :=
  StepOKL s (fun r => cells w *> [S0]^^(N.to_nat g) *> r) (length (cells w) + N.to_nat g) d.
Definition Train (s : sst) (gs : list N) (d : sst) : Prop := StepOKL s (trailR gs) (tlenN gs) d.
(* A MARKER, for a register of kind KE or K1: the value, less the gap, goes on by I -> 4 I + c, where c is 4, or 28 if the kind is K1 and I is odd. What is
   asked is that the value left at the marker is not negative, and for 28 that it stays eight below the top of the range. *)
Definition markPlus k I : Z := match k with K1 => if Z.odd I then 28 else 4 | _ => 4 end.
Lemma markPlus_even k I : (2 | I)%Z -> markPlus k I = 4%Z.
Proof. intros [v ->]. destruct k; cbn [markPlus]; rewrite ?Z.odd_mul, ?Bool.andb_false_r; reflexivity. Qed.
Theorem marker k m I g : k <> KV -> ((0 <= I \/ k = K1 /\ -1 <= I) /\ (k = KE \/ 4 <= Z.of_N g))%Z ->
  (markPlus k I = 28 -> I + 8 <= 2 * pow m)%Z -> let a := (k, S (S m), (4 * I + markPlus k I - Z.of_N g)%Z) in
  Read (k, m, I) Mark g a.
Proof.
  intros K [Lo G] Top a. destruct (bres_spec I) as (d & E & B).
  assert (Top4 : (markPlus k I = 28 -> I + Z.of_nat (bres I) + 8 <= 2 * pow m)%Z).
  { intro M. specialize (Top M). destruct m; [change (pow 0) with 1%Z in *|rewrite Nat2Z.inj_succ, Z.pow_succ_r in Top |- * by lia]; lia. }
  assert (Od : if Z.odd I then bres I = 1 \/ bres I = 3 else bres I = 0 \/ bres I = 2).
  { destruct (Z.odd I) eqn:O; [apply Z.odd_spec in O as [j J]|rewrite <- Z.negb_even in O; apply Bool.negb_false_iff, Z.even_spec in O as [j J]]; lia. }
  assert (R : reads k Mark (bres I) = Some (Row k false 1 (markPlus k I)) /\ Room (Row k false 1 (markPlus k I)) Mark (k, m, I) (Z.of_N g)).
  { unfold Room, markPlus, zl in *. cbn [turn plus].
    destruct k; [| |contradiction]; destruct (Z.odd I); destruct Od as [O|O]; rewrite O in *; (split; [reflexivity|]); cbn [fee least];
      (destruct Lo as [Lo|[L Lo]]; [|try discriminate L]); (destruct G as [G|G]; [try discriminate G|]); repeat split; try discriminate; intros; lia. }
  destruct R as [R Ro]. exact (read_raw k m I Mark _ _ R Ro).
Qed.
Lemma train_nil s : Train s [] s.
Proof. exact (StepOKL_id s). Qed.
Lemma train_cons s g a gs d : Read s Mark g a -> Train a gs d -> Train s (g :: gs) d.
Proof. exact (StepOKL_trans s _ _ a _ _ d). Qed.
Lemma train_one s g d : Read s Mark g d -> Train s [g] d.
Proof. intro H. exact (train_cons _ _ _ _ _ H (train_nil d)). Qed.
(* The price Y goes to 4 Y - 2 - g. Since g is at least six, a result above -4 forces the value Y - 2 to be nonnegative. *)
Theorem exact_train k n : k <> KV -> forall m (Y : Z), (2 | Y)%Z \/ k = KE ->
  let J := afterValue n Y in (-4 < J)%Z ->
  (-4 < Y)%Z /\ Train (k, m, (Y - 2)%Z) (dtsN n) (k, 2 * n + m, (J - 2)%Z).
Proof.
  intros K. induction n as [|n IH]; intros m Y B J L; [split; [exact L|apply train_nil]|].
  pose proof (six_LZ n) as Six. unfold J in *. cbn [dtsN afterValue] in *.
  set (Y' := (4 * Y - 8 * p4 n)%Z) in *. replace (2 * S n + m) with (2 * n + S (S m)) by lia.
  destruct (IH (S (S m)) Y' ltac:(left; exists (2 * Y - 4 * p4 n)%Z; unfold Y'; lia) L) as (Low & T).
  assert (A : (2 <= Y)%Z) by (unfold Y' in Low; lia). split; [lia|]. refine (train_cons _ _ _ _ _ _ T).
  assert (Pl : markPlus k (Y - 2) = 4%Z) by (destruct B as [[v B]| ->]; [apply markPlus_even; exists (v - 1)%Z; lia|reflexivity]).
  pose proof (marker k m (Y - 2) (6 * LpN n) K ltac:(split; [left; lia|right; lia]) ltac:(rewrite Pl; discriminate)) as R.
  rewrite Pl in R. replace (Y' - 2)%Z with (4 * (Y - 2) + 4 - Z.of_N (6 * LpN n))%Z by (unfold Y'; lia). exact R.
Qed.
(* The last marker fixes the residue at two, for either head count.
   Hence one row reads the end word at any positive final price. *)
Theorem train_read k p m (Y : Z) w g e : k <> KV -> (2 | Y)%Z \/ k = KE -> 1 <= p -> reads k w 2 = Some e ->
  (fee k w 2 <= Z.of_N g)%Z -> (turn e = true -> 4 <= 2 * p + m) ->
  let J := afterValue p Y in let s := (k, m, (Y - 2)%Z) in let a := next e (k, 2 * p + m, (J - 2)%Z) (Z.of_N g) in (0 < J)%Z ->
  StepOKL s (train w p (N.to_nat g)) (tlenN (dtsN p) + (length (cells w) + N.to_nat g)) a.
Proof.
  intros K E P R G Q J s a L.
  assert (J2 : (J mod 4 = 0)%Z).
  { destruct p as [|p]; [lia|]. pose proof (fall_price (S p) Y) as F. fold J in F. rewrite fourS in F. lia. }
  assert (B : bres (J - 2) = 2) by (unfold bres; lia).
  assert (C : (least k w 2 = 2 /\ plus e <> 28)%Z).
  { clear - K R. destruct k, w; try contradiction; injection R as <-; (split; [reflexivity|discriminate]). }
  destruct (exact_train k p K m Y E ltac:(fold J; lia)) as [_ T].
  refine (step_join (step_front _ T)
    (read_raw k (2 * p + m) (J - 2)%Z w g e ltac:(rewrite B; exact R) _)).
  unfold Room. rewrite B. split; [exact G|]. split; [lia|]. split; [exact Q|lia].
Qed.

(** ** fall_early: A register of an early level falls through the markers of a train and climbs at the last one; its value and the word that it leaves. *)
Local Open Scope sym_scope.
(* What is left of the whole range behind a train of n markers, when the price in front of them is T below the top of the range (T <= 0). *)
Definition shortE n T := (12 - 32 * afterValue n T)%Z.
(* The value of the shorter register that a register of M letters leaves behind q markers, from the price Y in front of them. *)
Definition exitV (q M : nat) (Y : Z) : Z := shortE q (Y - 2 * p4 (S M)).
Lemma exitV_15 q M Y : (15 * exitV q M Y = 960 * p4 (S (M + q)) - 480 * p4 q * Y + 256 * (p4 q * p4 q) - 76)%Z.
Proof. unfold exitV,shortE. pose proof (fall_price q (Y - 2 * p4 (S M))). change (S (M + q)) with (S M + q)%nat. rewrite p4plus. lia. Qed.
(* WHAT A FALL LEAVES. In front of the train, or wherever else the machine c is, it comes to a KE register of PE letters in front of the rest of the gap g.
   Its value is V+4-g. It returns A blanks if it overflows: its cells plus this value, less 4 PE + 5. *)
Definition leaves (PE : nat) (V A : Z) (g : N) l R c : Prop := let I := (V + 4 - Z.of_N g)%Z in
  exists d B, c -[tm]->* d /\ holding (atSize KE 0%nat PE I) B l R d /\
    (Z.of_nat B + I = A + 4 * Z.of_nat PE + 5)%Z.
(* What a register of PE letters reads besides its value, to its overflow: the constant of its size. *)
Definition spill (PE : nat) : Z := (Tthr PE + 6)%Z.

(** ** fall_train: A register falls through a train of markers: one rule gives its value behind each marker, and behind the train it is again a register in a
   gap. *)
Local Open Scope Z_scope.
(* ONE FALL. At a marker in front of the gap H the price of a register goes on by Y -> 4 Y - H - 2, whatever the register was (marker). The fall works on raw
   digits: each marker is one row of the table read_raw, for both tails that a register can have, t1 when it comes from the left and tE for the child
   of an overflowed parent. The register behind the train is a string of raw digits as well (leaves), and nobody needs its letters. *)
(* THE FALL. From here on the register is a string of raw digits (raw_register), a marker is one row of the table (read_raw),
  and nothing settles on the way. *)
(* At least 8/15 of the train leaves a full power of four in 15 times the new price.
   Equality at the border would make that multiple of 15 equal to 8. *)
Lemma past_train n Y : 8 * p4 n <= 15 * Y -> p4 n + 8 <= 15 * afterValue n Y.
Proof.
  intro Low. pose proof (fall_price n Y) as F. pose proof (four_pos n) as P.
  assert (D : 1 <= 15 * Y - 8 * p4 n) by (destruct (Z.eq_dec (15 * Y) (8 * p4 n)) as [E|E]; [rewrite E in *|]; nia).
  pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 n) ltac:(lia) D). lia.
Qed.
(* Applying the common train and end-word law to a headed register. *)
Theorem fall_word k n M Y w e g : k <> KV -> (2 | Y) -> 8 * p4 n <= 15 * Y -> (1 <= n)%nat -> (1 <= M)%nat ->
  reads k w 2 = Some e -> fee k w 2 <= Z.of_nat g ->
  StepOKL (priced k M Y) (train w n g) (trainMass n + (length (cells w) + g))%nat (next e (priced k (n + M) (afterValue n Y)) (Z.of_nat g)).
Proof.
  intros K Ev Low N M1 R F. pose proof (past_train n Y Low) as J. pose proof (four_pos n).
  pose proof (train_read k n (2 * M + 1 + 1)%nat Y w (N.of_nat g) e K (or_introl Ev) N R
    ltac:(rewrite nat_N_Z; exact F) ltac:(lia) ltac:(lia)) as T.
  rewrite Nat2N.id, nat_N_Z in T. unfold priced, atSize.
  replace (2 * (n + M) + 1 + 1)%nat with (2 * n + (2 * M + 1 + 1))%nat by lia. exact T.
Qed.
(* THE FALL OF A REGISTER WITH THE TAIL t1. At the end of the train it becomes a shorter register, which reads the first blanks behind the train
  (leaves). *)
Theorem fall_step n M Y g : (1 <= n)%nat -> (1 <= M)%nat -> (2 | Y) -> 8 * p4 n <= 15 * Y -> 4 <= Z.of_nat g ->
  StepOKL (priced K1 M Y) (train Long n g) (trainMass n + (length (cells Long) + g))%nat (atSize KE 0%nat (M + n + 3) (exitV n M Y + 4 - Z.of_nat g)).
Proof.
  intros N1 M1 Ev Low Hg. set (Z0 := afterValue n Y).
  assert (EV : exitV n M Y = 32 * (2 * p4 (S (n + M)) - Z0) + 12)
    by (pose proof (fall_price n Y); pose proof (exitV_15 n M Y); unfold Z0; replace (S (n + M)) with (n + S M)%nat by lia; replace (S (M + n)) with (n + S M)%nat in * by lia; rewrite p4plus in *; lia).
  pose proof (fall_word K1 n M Y Long _ g ltac:(discriminate) Ev Low N1 M1 eq_refl ltac:(cbn [fee]; lia)) as C. fold Z0 in C.
  replace (atSize KE 0%nat (M + n + 3) (exitV n M Y + 4 - Z.of_nat g)) with (next (Row KE true 3 (-96)) (priced K1 (n + M) Z0) (Z.of_nat g)); [exact C|].
  unfold priced, atSize, next, valueOf, size. cbn [turn kind more plus zl]. change (p4 3) with 64. rewrite EV, fourS, pow_dig by lia.
  f_equal; [f_equal|]; [lia|clear; lia].
Qed.
(* A merge, a fresh register and a shorter child read their end here. *)
Theorem long_fall n P Y m g l R c : let M := S P in (1 <= n)%nat -> (2 | Y) -> 8 * p4 n <= 15 * Y -> 4 <= Z.of_N g ->
  stands P Y m l (train Long n (N.to_nat g) R) c ->
  leaves (M + n + 3) (exitV n M Y) (Z.of_N m - Y + exitV n M Y + 2 * aL n + 8) g l R c.
Proof.
  intros M N1 Ev Low Hg (B & H & C). destruct (pass_word (fall_step n M Y (N.to_nat g) N1 ltac:(unfold M;lia) Ev Low ltac:(lia)) H) as (d & Run & D).
  rewrite N_nat_Z in D. exists d. eexists. split; [exact Run|]. split; [exact D|]. pose proof (wake_width n). unfold M. cbn [length cells Dd]. lia.
Qed.

(** ** row_visit: One visit of a row: a register crosses the gaps of a train, each contact leaves a pair, and the merge ends it. *)
Local Open Scope nat_scope.
Local Open Scope sym_scope.
(* The head has walked back to the left end L; the side v lies behind the
   two zeros at the head. What the walk went over is in v only. *)
Notation ready L v := (CHr L [] [Tp] v).
(* The price of a register of size P+1 that brings the amount r, and just as well the amount that a register of the price r brings. *)
Definition priceOf P r := (- bias P - 6 - r)%Z.
Lemma priceOf_sub P r : priceOf P r = (priceOf P 0 - r)%Z.
Proof. unfold priceOf. lia. Qed.
Lemma priceOf_twice P r : priceOf P (priceOf P r) = r.
Proof. unfold priceOf. lia. Qed.
(* A register of size P+1 that brings the amount r to the tape R. The amount is what the gap leaves when the register has lost a size. *)
Notation brings P r := (stands P (priceOf P r)).
(* A fresh register of size P with the price Y: this price and its gap are AP P + 2 together. *)
Definition freshReg P Y (l R : side) : Q * tape :=
  launch P l (tc t1 *> [S0]^^(Z.to_nat (AP P + 2 - Y)) *> R).
Lemma fresh_digits P Y : 1 <= P -> (Y <= AP P + 2)%Z -> exists x G, Rep (priced K1 P Y) x G /\
  (Z.of_nat (2 + clS (priced K1 P Y) x + N.to_nat G) = 6 * aL P - Y + 4 * Z.of_nat P + 8)%Z /\
  forall l R, freshReg P Y l R = cfgS (priced K1 P Y) x l 2 ([S0]^^(N.to_nat G) *> R).
Proof.
  intros HP HG. pose proof (L_A P) as LP. destruct (top_rep K1 P 3 (Y-2) (Z.to_nat (AP P + 2 - Y)) HP ltac:(pose proof (Lp_ge P);lia)
    ltac:(unfold AP,bias in *;lia)) as (x & Rx & At & Cx). cbn [tofs] in Cx.
  exists x, (N.of_nat (Z.to_nat (AP P + 2 - Y))). split; [exact Rx|]. split; [unfold priced, AP, bias in *; lia|].
  intros l R. unfold priced. rewrite At, Nat2N.id. reflexivity.
Qed.
Lemma fresh_stands M Y l R : let P := S M in (Y <= AP P + 2)%Z -> stands M Y (6 * LpN P) l R (freshReg P Y l R).
Proof.
  intros P HG. destruct (fresh_digits P Y ltac:(unfold P;lia) HG) as (x & G & Rx & Cx & At). eexists.
  split; [exact (holds 2 Rx eq_refl (At l R))|]. unfold P in *. lia.
Qed.
(* A register that loses a size is the fresh one of size P, whatever it was, and the lost size raises its price by 6 Lp P + 2. *)
Lemma stands_fresh {P y m l R c} Y : 1 <= P -> (y + 6 * aL P + 2 = Y)%Z -> (Y <= AP P + 2)%Z -> stands P y m l R c ->
  c -[tm]->* freshReg P Y (pushMark l m) R.
Proof.
  intros HP EY R0 (B & [x G n Rx CB ->] & Cn). unfold freshReg, priced in *. pose proof (L_A P) as LP.
  destruct (backoff K1 P (y-2)%Z x G (Z.to_nat (AP P + 2 - Y)) HP Rx ltac:(unfold AP,bias in *; lia) l n R) as (m0 & Run & CX).
  cbn [tofs] in CX. replace m with m0 by (clear - CX Cn CB; lia). exact Run.
Qed.
Lemma brings_fresh {P r m l R c} : 1 <= P -> (0 <= r)%Z -> brings P r m l R c -> c -[tm]->* freshReg P (AP P + 2 - r) (pushMark l m) R.
Proof. intros HP R0. exact (stands_fresh (P := P) (y := priceOf P r) (AP P + 2 - r) HP ltac:(pose proof (L_A P); unfold priceOf,AP; lia) ltac:(lia)). Qed.
(* So it stands again, one size smaller. *)
Lemma drop_size {K y m l R c} : (0 <= priceOf (S K) y)%Z -> stands (S K) y m l R c ->
  exists c', c -[tm]->* c' /\ stands K (y + 2 * p4 (S (S K))) (6 * LpN (S K)) (pushMark l m) R c'.
Proof.
  intros R0 H. pose proof (L_A (S K)). rewrite (fourS (S K)). unfold priceOf in R0. eexists.
  split; [exact (stands_fresh (P := S K) (y := y) (y + 2 * (4 * p4 (S K))) ltac:(lia) ltac:(lia) ltac:(unfold AP; lia) H)|apply fresh_stands; unfold AP; lia].
Qed.
Definition PEof (P : nat) : nat := S (2 * P + 3).
Definition Pnx (P : nat) : nat := 4 * P + 8.
(* What a register meets behind its head, one object after the other: a saved marker, a train of size K, or a frozen word of size p, each
   with the gap behind it. The older word of a row P has the size 2P+3, and the word that a fallen register leaves is shorter. *)
Inductive obj := gapMark (g:N) | Trn (K:nat) (g:N) | Word (p:nat) (g:N).
Definition objTape u (T:side) := match u with
 | gapMark g=>trailR [g] T | Trn K g=>train Long K (N.to_nat g) T | Word p g=>WOv (S p) *> [S0]^^(N.to_nat g) *> T end.
Definition tapeOf l T := fold_right objTape T l.
Lemma tapeOf_app a b T : tapeOf (a++b) T=tapeOf a (tapeOf b T). Proof. apply fold_right_app. Qed.
Definition marksOf gs := List.map gapMark gs.
Lemma tapeOf_marks gs T : tapeOf (marksOf gs) T=trailR gs T.
Proof. induction gs as [|g gs IH];[reflexivity|]. change (trailR [g] (tapeOf (marksOf gs) T)=trailR [g] (trailR gs T)). rewrite IH. reflexivity. Qed.
(* The older word b of a row P as a list. *)
Definition older P (b:option N) := match b with None=>[] | Some g=>[Word (2*P+3) g] end.
(* THE MARKS OF A PASSAGE. A register with the mark m on the tape l pushes its mark and has the next one, once for each of the gaps gs. This gives its left tape
   and its own mark behind them. The head takes every mark back, so these are the gaps in front of whatever stands behind them. *)
Definition marked l (m : N) gs : side * N := fold_left (fun s g => (pushMark (fst s) (snd s), g)) gs (l, m).
Lemma way_back gs : forall l m v, let s := marked l m gs in
  ready (fst s) ([S0]^^(N.to_nat (snd s)) *> v) -[tm]->* ready l ([S0]^^(N.to_nat m) *> trailR gs v).
Proof.
  induction gs as [|g gs IH]; intros l m v; [apply evstep_refl|]. exact (evstep_trans _ _ _ _ (IH (pushMark l m) g v) (walk_mark l m _)).
Qed.
(* A register that brings r in front of A passes on to B: it comes to size Q and brings x there, behind the marks gs. *)
Definition passesTo P r A (gs : list N) Q x B := forall m l c, brings P r m l A c -> let s := marked l m gs in
  exists c', c -[tm]->* c' /\ brings Q x (snd s) (fst s) B c'.
Lemma passes_nil P r A : passesTo P r A [] P r A.
Proof. intros m l c C. exists c. exact (conj (evstep_refl _ _) C). Qed.
Lemma passes_app {P r A gs Q x B hs R w C} : passesTo P r A gs Q x B -> passesTo Q x B hs R w C -> passesTo P r A (gs ++ hs) R w C.
Proof.
  intros H K m l c S. destruct (H m l c S) as (c1 & Run & S1). destruct (K _ _ c1 S1) as (c2 & Go & D). exists c2.
  unfold marked in *. rewrite fold_left_app, (surjective_pairing (fold_left _ gs _)). exact (conj (evstep_trans _ _ _ _ Run Go) D).
Qed.
(* From the toll on the register stays, and the rest of the amount is its fee. *)
Theorem toll_walk P r X l R c : 1 <= P -> (0 <= r - tollL P)%Z -> brings P r X l R c ->
  c -[tm]->+ ready (pushMark l X) (openTrain Long P (N.to_nat (Z.to_N (r - tollL P))) R).
Proof.
  intros HP Hr C. pose proof (toll_nonneg P) as U.
  refine (evstep_progress_trans _ _ _ _ (brings_fresh (r := r) HP ltac:(lia) C) _).
  unfold freshReg. replace (AP P + 2 - (AP P + 2 - r))%Z with r by ring.
  refine (dies K1 P HP _ _ _ R _). lia.
Qed.
Local Open Scope Z_scope.
Definition gapsOf (P : nat) (rs : list Z) : list N := map (markGap P) rs.
Local Open Scope nat_scope.
(* A MERGE at the price x falls through the train of its row at the price 24 X less the charge of x, X=4^P. It leaves a word of this value, and its walk brings
   this token. *)
Definition mergeValue P x := exitV P (S P) (24 * p4 P - 4 * (x + bias P)).
Definition mergeToken P x := (mergeValue P x + x + 8 * aL P + bias P + 14)%Z.

(** ** size_costs: The costs of a register in closed form, and the digit counts at the sizes of a level. *)
Local Open Scope Z_scope.
(* The highest price of a fresh register, at the gap 0. *)
Lemma room_bounds n : 6 * aL n - 8 - 5 * Z.of_nat n <= AP n <= 6 * aL n - 8 - 2 * Z.of_nat n.
Proof. pose proof (cost_range 3 n). pose proof (L_A n). unfold AP,bias. lia. Qed.
Lemma P0_min ka : (N.to_nat 119 <= P0K ka)%nat.
Proof. unfold P0K,lp. pose proof (Lp_ge (ka-2)). lia. Qed.
(* The constants of the gaps of a list and of its prices. *)
Definition dK (ka : nat) : Z := 480 * p4 (lp (ka-2)) + 6060 * aL (ka-2) + 2004.
Definition crK (ka : nat) : Z := 17 * (2 * dK ka - 75).
Fixpoint PL (ka i : nat) : nat := match i with O => PK ka | S i' => Pnx (PL ka i') end.
Lemma row_floor k i j : (i<=j)%nat -> (PL k i<=PL k j)%nat.
Proof. intro I. induction I;[apply le_n|]. cbn [PL]. unfold Pnx. lia. Qed.
(* Each step multiplies the shifted width by four. *)
Theorem size_at k i : (2<=k)%nat -> (3*Z.of_nat (PL k i)+8=p4 i*(46*p4 k-8))%Z.
Proof.
 intro K. induction i as [|i E];cbn [PL].
 - change (p4 0) with 1%Z. rewrite (uK_l k K). unfold PK. pose proof (pK_l k). lia.
 - unfold Pnx. rewrite fourS. nia.
Qed.
(* Only the first row needs the exact cost of its fresh register. *)
Lemma bias_PK k : bias (PK k)=3*Z.of_nat (PK k)+4.
Proof.
 pose proof (center_words 2 (S (k-2)%nat) (or_introl eq_refl) (PK k) 3%nat 3%nat) as C. rewrite Lp_S in C. unfold bias,PK,P0K,lp in *. lia.
Qed.
Lemma PK_large k : (N.to_nat 240<=PK k)%nat.
Proof. pose proof (P0_min k). unfold PK. lia. Qed.
(* Above the first trail a linear term stays far below 4^n. *)
Lemma A_big n : (N.to_nat 240<=n)%nat -> 1048576 * (12 * Z.of_nat n + 20) <= p4 n /\ 1048576 * p4 n <= p4 n * p4 n.
Proof. intro H. destruct (line_below (1048576 * 12) (1048576 * 20) 32 n ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) ltac:(lia)) as [_ L]. split; [lia|]. apply Z.mul_le_mono_nonneg_r; lia. Qed.
Local Open Scope N_scope.
Lemma pow_divide b x y : (0 <= x <= y)%Z -> (b ^ x | b ^ y)%Z.
Proof. intro H. exists (b ^ (y - x))%Z. rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.
Local Open Scope Z_scope.

(** ** row_ascent: On the way back every mark turns into a gap of the same length, and the mark of the register becomes the last gap. *)
Local Open Scope nat_scope.
Local Open Scope sym_scope.
(* A turn of size P: the register arrives with the amount r and the mark m in front of the tape A, and the head comes back to the left end. The mark
   has become the first gap, and B stands behind it. This holds in front of every left tape. *)
Definition turnsTo P r A B := forall m l c, brings P r m l A c ->
  c -[tm]->+ ready l ([S0]^^(N.to_nat m) *> B).
(* A walk that starts at the register leaves one gap. *)
Lemma turn_at P r A a R : (forall m l c, brings P r m l A c -> c -[tm]->+ ready (pushMark l m) ([S0]^^(N.to_nat a) *> R)) -> turnsTo P r A (trailR [a] R).
Proof.
 intros H m l c C. exact (progress_evstep_trans _ _ _ _ (H m l c C) (way_back [a] l m R)).
Qed.
Theorem toll_turn P r T : 1<=P -> (0<=r-tollL P)%Z ->
  turnsTo P r T (trailR [(6*LpN P)%N] (objTape (Trn P (Z.to_N (r-tollL P))) T)).
Proof. intros HP Hg. apply turn_at. intros X l c C. exact (toll_walk P r X l _ c HP Hg C). Qed.
(* A turn behind a passage is a turn in front of it. *)
Lemma passes_turn {P r A gs Q x B D} : passesTo P r A gs Q x B -> turnsTo Q x B D -> turnsTo P r A (trailR gs D).
Proof.
 intros Pass W X l c C. destruct (Pass _ _ _ C) as (c1 & Go & C1).
 exact (evstep_progress_trans _ _ _ _ Go (progress_evstep_trans _ _ _ _ (W _ _ _ C1) (way_back gs l X D))).
Qed.
Local Open Scope Z_scope.
(* The gaps of a merge, from its price x alone: the gap that its walk returns, and what the word leaves of the gap g behind it. *)
Definition middleFee P x := Z.to_N (mergeToken P x).
Definition wordGap P (g : N) x := Z.to_N (Z.of_N g-(mergeValue P x+spill (PEof P))).
(* A contact at the price a in a bare gap G holds a fee. The next merge, at the price b, saves a word in it. *)
Definition hold P G a := Z.to_N (pastGap P G a-tollL P).
(* The fee held in the gap that a merge has returned. *)
Definition train_cost P b c := hold P (middleFee P b) c.

(** ** visit_landing: A register takes a marker in front of a wide gap (marker_contact), whatever its digits and the parity of its price Y. An odd price stays
   8 below the top of the range. A fresh register of P letters has the price AP P + 2 - r in front of the gap r. So it lands at every odd r from 6 to AP P + 1
   (meet). No digit of r is read. The marker acts on two numbers only, the price and the mark of the register (marker_contact). *)
(* A fresh register of P letters lands at every odd gap r that its price reaches. *)
Definition Lands P (r : Z) := 6 <= r /\ r mod 2 = 1 /\ r <= AP P + 1.
Lemma Tthr_range P : 2 * Z.of_nat P + 2 <= Tthr P <= 5 * Z.of_nat P + 2.
Proof. unfold Tthr. pose proof (cost_range 1 P). lia. Qed.
(* The price is positive, the gap H behind the marker holds what the reading takes, and an odd price stays below the top of its range. *)
Definition fits P Y H := 0 < Y /\ 4 <= H /\ (Z.odd Y = true -> Y <= 8 * p4 P - 8).
(* THE CONTACT. A register takes the marker in front of the gap H, whatever its digits are. It gains a letter, and its new price and its new mark T follow from
   the old ones, from H and from the parity of the price. *)
Theorem marker_contact {M Y m l R c} (H T : N) : let P := S M in let d := if Z.odd Y then 24 else 0 in fits P Y (Z.of_N H) ->
  stands M Y m l (trailR [H] R) c -> Z.of_N T = Z.of_N m + 3 * Y + d -> exists c', c -[tm]->* c' /\ stands P (4 * Y - 2 + d - Z.of_N H) T l R c'.
Proof.
  intros P d (He & HH & Top) (B & Hold & C) ET.
  assert (O : markPlus K1 (Y - 2) = 4 + d) by (unfold markPlus, d; replace (Y - 2) with (Y + 2 * (-1)) by lia; rewrite Z.odd_add_mul_2; destruct (Z.odd Y); reflexivity).
  pose proof (marker K1 (2 * P + 1 + 1)%nat (Y - 2) H ltac:(discriminate) ltac:(split; right; [split; [reflexivity|]|]; lia)
    ltac:(rewrite O, pow_dig by lia; unfold d; destruct (Z.odd Y); [specialize (Top eq_refl); lia|discriminate])) as Step.
  rewrite O in Step. destruct (pass_word Step Hold) as (c' & Run & Hold'). exists c'. split; [exact Run|].
  replace (_ + (4 + d) - _) with (4 * Y - 2 + d - Z.of_N H - 2) in Hold' by lia.
  replace (S (S (2 * P + 1 + 1))) with (2 * S P + 1 + 1)%nat in Hold' by lia. eexists. split; [exact Hold'|]. change (length (cells Mark)) with 6%nat. unfold P. lia.
Qed.
(* A register that brings an amount r at which it lands falls to the fresh one of size P and takes the marker in front of the gap H. It brings the next amount.
   The gap has to hold six words of this size, as every gap of a row does. *)
Theorem meet {P H r m l R c} : (2 <= P)%nat -> Lands P r -> (6 * LpN P <= H)%N -> brings P r m l (trailR [H] R) c ->
  exists c', c -[tm]->* c' /\ brings P (pastGap P H r) (markGap P r) (pushMark l m) R c'.
Proof.
  intros HP (R6 & Od & Rm) HH B. destruct P as [|M]; [lia|]. pose proof (brings_fresh (P := S M) (r := r) ltac:(lia) ltac:(lia) B) as First.
  rewrite Lp_S in HH. set (Y := AP (S M) + 2 - r) in *.
  pose proof (bias_bounds (S M)). pose proof (bias_four (S M) ltac:(lia)) as A4. pose proof (L_A (S M)) as LM. unfold AP in *.
  assert (Oy : Z.odd Y = true) by (apply Z.odd_spec; exists ((8 * p4 (S M) - 8 - bias (S M) + 1 - r) / 2); unfold Y; lia).
  destruct (marker_contact (M := M) (Y := Y) H (markGap (S M) r) ltac:(split; [unfold Y; lia|]; split; [lia|]; intros _; unfold Y; lia)
    (fresh_stands M Y (pushMark l m) (trailR [H] R) ltac:(unfold Y, AP; lia)) ltac:(rewrite Oy; unfold markGap, tollL, Y in *; lia)) as (c' & Run & St). rewrite Oy in St.
  exists c'. split; [exact (evstep_trans _ _ _ _ First Run)|].
  replace (priceOf (S M) _) with (4 * Y - 2 + 24 - Z.of_N H) by (unfold pastGap, tollL, priceOf, AP, Y; lia). exact St.
Qed.

(* The row that it leaves when it overflows is two blanks shorter than this. *)
Definition exitRow q M Y := exitV q M Y - Y + 6 * aL M + 2 * aL q + 8.
(* A fresh register of any positive size crosses the train as soon as its price
   is even and reaches the 8/15 boundary. *)
Definition crosses (q M : nat) (Y : Z) : Prop := (1 <= q)%nat /\ (1 <= M)%nat /\ Y <= AP M + 2 /\
  Z.even Y = true /\ 8 * p4 q <= 15 * Y.
Lemma fresh_fall {M q Y} (g : N) l R : crosses q M Y -> 4 <= Z.of_N g -> leaves (M + q + 3) (exitV q M Y) (exitRow q M Y) g l R
  (freshReg M Y l (train Long q (N.to_nat g) R)).
Proof.
  intros (Q & H & Up & E & Low) Hg. destruct M as [|P]; [lia|].
  assert (Even : (2 | Y)) by (apply Zeven_bool_iff, Zeven_ex in E as [x U]; exists x; lia).
  pose proof (long_fall q P Y _ g l R _ Q Even Low Hg (fresh_stands P Y l _ Up)) as F. cbv zeta in F.
  replace (exitRow q (S P) Y) with (Z.of_N (6 * LpN (S P)) - Y + exitV q (S P) Y + 2 * aL q + 8) by (unfold exitRow; lia). exact F.
Qed.
(* Behind the train of its row the register leaves the word of the price x. *)
Definition merges P x := leaves (PEof P) (mergeValue P x) (mergeToken P x).
(* A register that finds room for its whole life overflows: it leaves its mark and its frozen word. The other f blanks stay behind them. *)
Lemma leaves_walk {PE V A g l R c} f : leaves PE V A g l R c -> Z.of_N g = V + spill PE + Z.of_nat f ->
  3 <= A /\ c -[tm]->+ ready l ([S0]^^(Z.to_nat A) *> WOv PE *> [S0]^^f *> R).
Proof.
  intros (d & B & Come & H & C) Room. pose proof (token_low H) as T. destruct H as [x G n Rx CB ->]. unfold spill, Tthr in Room.
  destruct (life_ends _ _ _ _ _ f Rx ltac:(unfold Tthr; lia)) as (y & Y & End). cbn [tofs] in Y.
  cbn [tofs] in T.
  split; [lia|]. eapply evstep_progress_trans; [exact Come|].
  replace (Z.to_nat A) with (n + y)%nat by lia. specialize (End l n R). cbn [isV] in End. rewrite stop_cells in End. exact End.
Qed.

(** ** one_marker: A REGISTER AND ONE MARKER, then the register is used up. This is the step of the round trips at the left end of a level.
   A register of size P takes a marker (marker_contact), has one letter more, uses up that size in the blanks behind the marker, and is fresh again with
   size P. It leaves its mark on its left. Mark and rest follow from its price, its old mark and the gap, whatever its word is. *)
(* The register takes the marker and uses up the size that it has gained: it is fresh again at its old size, with the price that the rest of the gap tells. *)
Theorem one_marker {M Y m l R c} (H T : N) : let P := S M in let d := if Z.odd Y then 24 else 0 in let Y1 := 4 * Y + d + 6 * aL P - Z.of_N H in
  fits P Y (Z.of_N H) -> stands M Y m l (trailR [H] R) c -> Y1 <= AP P + 2 -> Z.of_N T = Z.of_N m + 3 * Y + d -> c -[tm]->* freshReg P Y1 (pushMark l T) R.
Proof.
  intros P d Y1 F St R0 ET. destruct (marker_contact H T F St ET) as (c' & Run & St').
  exact (evstep_trans _ _ _ _ Run (stands_fresh (P := P) (y := 4 * Y - 2 + d - Z.of_N H) Y1 ltac:(lia) ltac:(unfold Y1, P; ring) R0 St')).
Qed.
(* At a positive even price, room for the new price already gives four blanks at the marker. *)
Theorem even_marker {M Y m l R c} (H T : N) : let P := S M in let Y1 := 4 * Y + 6 * aL P - Z.of_N H in 0 < Y -> Z.even Y = true ->
  Y1 <= AP P + 2 -> stands M Y m l (trailR [H] R) c -> Z.of_N T = Z.of_N m + 3 * Y -> c -[tm]->* freshReg P Y1 (pushMark l T) R.
Proof.
  intros P Y1 He Ev Hh St ET. pose proof (room_bounds P) as Q.
  assert (Od : Z.odd Y = false) by (rewrite <- Z.negb_even, Ev; reflexivity).
  pose proof (one_marker H T (M := M) (Y := Y) (m := m) (l := l) (R := R) (c := c)) as O. cbv zeta in O. fold P in O.
  rewrite Od, !Z.add_0_r in O.
  refine (O _ St Hh ET). split; [lia|]. split; [unfold Y1 in *; lia|rewrite Od; discriminate].
Qed.
(* The row that a block of the stack puts in front of the next marker: the mark of a fresh register that has spent Y. *)
Definition mark P Y : N := Z.to_N (Z.of_N (6 * LpN P) + 3 * Y).
(* A SIZE IS LOST. At a price Y below zero the register meets the marker before it can overflow. The marker adds C, the head digit carries
   all the same, and the register sheds the size. What follows are the numbers of a fresh register one size smaller that takes the marker at the price B,
   also where B is too large for such a register. *)
Theorem lost_size {p Y m l R c} (H : nat) : let P := S p in let B := Y + 6 * aL p + 2 in let Y1 := 4 * B + 6 * aL p - Z.of_nat H in
  (1 <= p)%nat -> - Tthr P < Y < 0 -> Y mod 4 = 2 ->
  4 * Z.of_nat P + 4 <= Z.of_nat H -> Y1 <= AP p + 2 -> stands p Y m l (trailR [N.of_nat H] R) c ->
  c -[tm]->+ freshReg p Y1 (pushMark (pushMark l m) (mark p B)) R.
Proof.
  intros P B0 Y1 Hp YR E4 HH Room (B & [x0 G1 n R0 CB ->] & Cn). fold P in R0, CB, Cn |- *.
  assert (Six : 6 * aL P = 2 * p4 (S P) - 2) by (pose proof (Lp_Z P); lia).
  pose proof (Lp_ge P) as LP.
  (* The register goes down to zero. The gap that is left does not reach the overflow. *)
  destruct (to_zero K1 1 P (Y-2) x0 G1 (le_n 1) R0 ltac:(lia)) as (d & Cd & J). cbn [tofs] in Cd.
  destruct (shed_behind P (Z.to_nat (-(Y-2))) H ltac:(unfold P;lia) ltac:(lia) ltac:(lia) ltac:(unfold Tthr in YR;lia) ltac:(lia)) as (v & G & L & E & Cv & Shed).
  set (y := 4 * Y + 6 * aL P - Z.of_nat H). pose proof (Lp_S p) as Lo. fold P in Lo.
  replace (mark p B0) with (mark P Y) by (unfold mark, B0; f_equal; lia).
  destruct (of_word K1 0 P (y-2) v (N.of_nat G) (or_introl eq_refl) ltac:(unfold P;lia) L ltac:(rewrite worth_digit,L;unfold y;lia)) as (x & Rv & At & Cx).
  assert (St : stands p y (mark P Y) (pushMark l m) R (cfgK K1 [0%nat] v (pushMark l m) 2 ([S0]^^G *> R))).
  { eexists. split; [refine (holds (W := x) (G := N.of_nat G) 2 Rv eq_refl _); rewrite Nat2N.id; symmetry; exact (At _ _ _)|].
    change (clS _ x) with (clS (atSize K1 1%nat P (y - 2)) x). cbn [tofs] in Cx.
    pose proof (Tthr_range P) as Tr. clear - Cx Cv YR LP Tr. unfold mark, y, P in *. lia. }
  eapply evstep_progress_trans; [exact (J l n _)|]. cbn [trailR]. rewrite Nat2N.id. eapply progress_evstep_trans; [exact (Shed l (d + n)%nat R)|].
  replace (9 + (3 * P + (d + n)))%nat with (2 + N.to_nat m)%nat by (clear - Cn CB Cd; unfold P, priced in *; lia).
  exact (stands_fresh (P := p) (y := y) Y1 Hp ltac:(unfold y, Y1, B0; lia) Room St).
Qed.

(** ** register_end: A register with a head digit dies in a gap that holds its end; without one it freezes there. *)
Local Open Scope nat_scope.
(* What a register of kind k and size q leaves at its end. With h head digits it dies and leaves a train, with none it
   stops and leaves a frozen word. A register that wakes that word finds the train of the same kind in it. *)
Definition leftBy k h q r := match h with 0 => stop_tape (isV k) (kT k) q r | _ => train (endBy k) q 0 r end.
(* The head count of a register KE with h head digits when it has crossed a train or a word and has the kind k. *)
Definition exitHead h k := match k with K1=>1-h | _=>h end.
(* WHAT A LEVEL FINDS at the far end of the tape: what the last register of the level before left there. It had the size q. In front of a line (o)
   it had no head digit as KE, otherwise one. *)
Definition farWord (o:bool) k q := leftBy k (exitHead (if o then 0 else 1) k) q 0inf.
(* THE END OF A REGISTER in its gap. Without a head digit it freezes, with one it dies, and both ends are one tape: the head stands where the register
   stood, then come y blanks and what the register leaves (leftBy). Of the blanks behind its gap it takes endNeed, and y is everything spent so far plus
   endGap. Both depend on the register alone. *)
Definition endGap k q V := (V-4*Z.of_nat q+tofs k-2)%Z.
Definition endNeed h q V :=
 match h with
 | 0%nat => V+Tthr q+2
 | _ => V+8*aL (q-1)+8
 end%Z.
Lemma end_train k q g r : leftBy k 1 q ([S0]^^g *> r)=train (endBy k) q g r.
Proof. exact (eq_sym (train_zeros _ q 0 g r)). Qed.
(* The gap holds everything that the register needs. Overflow changes the first digit of the last word from two to three and adds one cell. *)
Theorem own_end k h q V W G : let st:=atSize k h q V in h<=1 -> 1<=q -> Rep st W G -> (endNeed h q V<=0)%Z ->
 forall l n r, exists y, cfgS st W l n ([S0]^^(N.to_nat G) *> r) -[tm]->+ ready l ([S0]^^y *> leftBy k h q ([S0]^^(Z.to_nat (-endNeed h q V)) *> r)) /\
 Z.of_nat y=(Z.of_nat (n+clS st W+N.to_nat G)+endGap k q V)%Z.
Proof.
 intros st H Q R Need l n r. destruct h as [|[|h]];[| |lia].
 - destruct (life_ends k q V W G (Z.to_nat (-endNeed 0%nat q V)) R ltac:(unfold endNeed in *;lia)) as (y & Y & Run).
   exists (n+y). split;[|unfold st,endGap;lia]. exact (Run l n r).
 - set (g:=Z.to_nat (-endNeed 1 q V)). pose proof (dies_raw k q g ltac:(lia)) as D. unfold raw_life in D.
   replace (-2*aL q-6-Z.of_nat g)%Z with V in D by (destruct q as [|p]; [lia|]; unfold g,endNeed in *; replace (S p-1) with p in * by lia; cbn [Lp]; lia).
   destruct (D W G R l n r) as (y & Run & Y). exists y. split; [rewrite end_train;exact Run|].
   unfold st,endGap. lia.
Qed.
(* Each blank added to the gap counts as a cell already passed and subtracts one from the value. *)
Lemma join_gap {k m V a B l r c} : holding (k,m,V) B l ([S0]^^a *> r) c ->
 holding (k,m,(V-Z.of_nat a)%Z) (B+a) l r c.
Proof.
 intros [W G n R <- ->]. refine (holds (W:=W) (G:=(G+N.of_nat a)%N) n _ _ _).
 - eapply change_gap;[exact R|lia|lia].
 - unfold clS;cbn [kindS];lia.
 - rewrite lpow_add'. replace (N.to_nat G+a) with (N.to_nat (G+N.of_nat a)) by lia. reflexivity.
Qed.
(* A register that stands in front of the gap g ends in it. The blanks counted in the gap cancel the loss in value. *)
Theorem gap_end {k h q V B} l g r {c} : holding (atSize k h q V) B l ([S0]^^g *> r) c -> h<=1 -> 1<=q -> (endNeed h q V<=Z.of_nat g)%Z ->
 exists v,Z.of_nat v=(Z.of_nat B+endGap k q V)%Z /\
 c -[tm]->+ ready l ([S0]^^v *> leftBy k h q ([S0]^^(Z.to_nat (Z.of_nat g-endNeed h q V)) *> r)).
Proof.
 intros H H1 Q Need. destruct (join_gap H) as [W G n R C ->].
 assert (E:(endNeed h q (V-Z.of_nat g)=endNeed h q V-Z.of_nat g)%Z) by (destruct h;unfold endNeed;lia).
 destruct (own_end k h q _ W _ H1 Q R ltac:(lia) l n r) as (y & Run & Y).
 rewrite E,Z.opp_sub_distr,Z.add_comm in Run. exists y. split;[unfold endGap,atSize in *;lia|exact Run].
Qed.
(* ONE LIFE. A register that reads the tape X and ends in the gap behind it: what it returns is fixed by the cells read and by its end. *)
Lemma own_life {p a q I X Y len k h u D} g z : StepD p (atSize a 1 q I) X (fun r=>[S0]^^g *> Y r) (atSize k h u D) len -> h<=1 -> 1<=u ->
 (endNeed h u D<=Z.of_nat g)%Z -> (Z.of_N z=Z.of_nat len+endGap k u D+4*Z.of_nat q+2-tofs a+6*aL q-I)%Z ->
 raw_life a q (-2*aL q-6-I) X z (fun r=>leftBy k h u ([S0]^^(Z.to_nat (Z.of_nat g-endNeed h u D)) *> Y r)).
Proof.
 intros S H1 Q Need Ez. unfold raw_life. replace (-2*aL q-6-(-2*aL q-6-I))%Z with I by lia. intros x G R l n r.
 destruct (pass_word (r:=r) S (holds (l:=l) n R eq_refl eq_refl)) as (d & Go & At). destruct (gap_end l g (Y r) At H1 Q Need) as (y & Ey & Run).
 exists y. split;[|lia]. exact (evstep_progress_trans _ _ _ _ (moves_any _ _ _ Go) Run).
Qed.
(* A continuation of blanks has every gap that is needed. *)
Corollary blank_end {k h q V B l c} : holding (atSize k h q V) B l 0inf c -> h<=1 -> 1<=q ->
 exists y,Z.of_nat y=(Z.of_nat B+endGap k q V)%Z /\ c -[tm]->+ ready l ([S0]^^y *> leftBy k h q 0inf).
Proof.
 intros Hold H Q. rewrite <-(zeros_inf (Z.to_nat (endNeed h q V))) in Hold.
 destruct (gap_end l _ 0inf Hold H Q ltac:(lia)) as (y & Eq & Run). rewrite zeros_inf in Run. exists y. exact (conj Eq Run).
Qed.
(* The marker read by a register whose value is known. *)
Lemma exact_mark q I a : (0<=I)%Z ->
 StepOKL (atSize KE 1 q I) (fun r=>mk6 *> [S0]^^a *> r) (6+a) (atSize KE 1 (S q) (4*I+4-Z.of_nat a)%Z).
Proof.
 intros L. pose proof (marker KE (2*q+1+1) I (N.of_nat a) ltac:(discriminate)
   ltac:(split;left;[exact L|reflexivity]) ltac:(discriminate)) as M.
 unfold Read in M. rewrite Nat2N.id,nat_N_Z in M. unfold atSize. replace (2*S q+1+1) with (S (S (2*q+1+1))) by lia. exact M.
Qed.
(* The gap of the first death falls short of twice 4^(p+1) by a small part of it. *)
Definition first_gap p G := let d:=(2*p4 (S p)-Z.of_nat G)%Z in (5*Z.of_nat p+10<=d /\ 64*d<=p4 (S p))%Z.
(* The register dies behind the first marker, and the gap that is left is too short for the new one. That one goes on with a value V in
   the middle of its range. *)
Theorem one_descent p G : 1<=p -> first_gap p G -> exists g B, let V:=(AP p-Z.of_nat g)%Z in
  (6*p4 p<=V /\ 4*V<=25*p4 p /\ V mod 4=2 /\ Z.of_nat B+V=8*p4 p+4*Z.of_nat p+3)%Z /\
  (forall l r, holding (atSize KE 1 p V) B l r (launch p l ([S0]^^g *> r))) /\
  forall l r, exists m, (15*p4 p<=2*Z.of_N m<=20*p4 p)%Z /\
  launch p l ([S0]^^G *> mk6 *> [S0]^^(N.to_nat (6*LpN (p-1))) *> r) -[tm]->* launch p (pushMark l m) ([S0]^^g *> r).
Proof.
  intros P (L & U). pose proof (Lp_Z (p-1)) as Fb. pose proof (fourS p) as F4.
  pose proof (fourS (p-1)) as F3. replace (S (p-1)) with p in * by lia.
  pose proof (cost_range 3 p). pose proof (Lp_Z p). pose proof (Lp_ge p). pose proof (top_price 3 p ltac:(lia)) as E.
  fold (wFresh p) in E. rewrite <- (AP_fresh p P) in E. set (I:=(AP p-Z.of_nat G)%Z).
  destruct (top_rep KE p 3 I G P ltac:(lia) ltac:(unfold I;lia)) as (W0 & HR & R & N0). cbn [tofs] in N0.
  set (a:=N.to_nat (6*LpN (p-1))). set (F:=(4*I+4-Z.of_nat a)%Z).
  set (g:=Z.to_nat (-(F+topCost 3 p+2))). exists g,(2+clS (atSize KE 1 p I) W0+N.to_nat (N.of_nat g)).
  split;[unfold g,F,I,a in *;lia|]. split.
  { intros l r. refine (holds (W:=W0) (G:=N.of_nat g) 2 _ eq_refl _).
    - eapply change_gap;[exact HR|unfold g,F,I,a;lia|unfold I;lia].
    - rewrite Nat2N.id. symmetry. exact (R _ _ _). }
  intros l r.
  destruct (pass_word (exact_mark p I a ltac:(unfold I;lia)) (holds (l:=l) (r:=mk6 *> [S0]^^a *> r) 2 HR eq_refl eq_refl)) as (d & T & [W g0 n M1 C ->]).
  destruct (backoff KE p F W _ g P M1 ltac:(unfold g,F,I,a;lia) l n r) as (m & Run & Cost).
  exists m. split.
  - unfold clS in C,Cost,N0. cbn [kindS atSize tofs] in C,Cost,N0. unfold F,I in Cost. lia.
  - unfold launch. rewrite Nat2N.id,R in T. exact (evstep_trans _ _ _ _ T Run).
Qed.

(** ** frozen_contact: A contact with a frozen word in general: the part that needs the tape in front, and the part behind. *)
(* A contact that stops one pair further on, in the word without its first two turns *)
Definition fzV (Y : list rt) (r : side) : side := [S1]^^7 *> rs (T1 :: T0 :: T1 :: Y) r.
(* All that a contact asks of the tape to its right: a sleeping word with one life. It leaves N blanks, and three of them are the first round of a word that is
   opened further on. Single words, short words and ladder rungs are such objects. *)
Definition impact (o:bool) (obj beh:side->side) N : Prop := exists Y far, if o
  then (forall r, obj r = fzV Y (far r)) /\ OneLife Y far beh (N-3)
  else (forall r, obj r = [S1]^^7 *> rs (T1::Y) (far r)) /\ OneLife Y far beh N.
Definition taken k b := if gapOpened k b then 3 else match k with K1 => 6 | _ => 0 end.
Lemma k12_stack Y K l m r : CBr (base l m) (stkL K) [] ([S1] *> fzV Y r) -[tm]->* cfgR l m (enc (2 :: rev K ++ [0; 0; 2])) (tc t1 *> rs (T1 :: Y) r).
Proof.
  unfold fzV. change ([S1] *> [S1]^^7 *> rs (T1 :: T0 :: T1 :: Y) r) with (rs [T0; T0] ([S1;S1;S0;S1;S1;S1;S1;S1;S1] *> rs (T1 :: Y) r)).
  eapply evstep_trans; [apply st_T0r|]. eapply evstep_trans; [apply st_T0r|].
  pose proof (contact_reg KV Mark 1 _ 0 (0 :: 0 :: K) eq_refl eq_refl ltac:(lia) ltac:(lia) l m (rs (T1 :: Y) r)) as Q.
  unfold turned, under in Q. cbn [tip Nat.eqb isV rev app] in Q. rewrite <- !app_assoc in Q. exact Q.
Qed.
(* The digits that a wake, or the death behind it, leaves above the stack. *)
Definition wakeTip k b c := match k with KE => [c + b / 2; b / 2; b mod 2] | K1 => [c + b / 2; 7 + b / 2; 0] | KV => [c + b + 2] end.
(* THE OPENING. The register comes to the word, and the word starts its life on the left tape L. When the head is back at L, the next register stands there.
   At KE and KV the new digits already are on L. At K1 two of them come from a second contact, which takes six blanks. *)
Lemma enter k b c K a m : gapOpened k b=false -> b<=3 -> c<=1 -> let D := rev K ++ wakeTip k b c in exists L,
  (k <> K1 -> L = ls (base a m) (stkL (rev D))) /\
  (forall Y r, at_object k b c K a m ([S1]^^7 *> rs (T1::Y) r) -[tm]->* CBr (base L 2) [3] Y r) /\
  forall N r, 6 <= N -> CHr L [] [Tp] ([S0]^^N *> r) -[tm]->* cfgD (kind (contact k b)) (D, 0) a m ([S0]^^(N - taken k b) *> r).
Proof.
  intros Op B C. cbv zeta. destruct k.
  2: { assert (O : b = 1 \/ b = 3) by (destruct b as [|[|[|[|b]]]]; try discriminate Op; lia).
    exists (ls (ls (base a m) (2 + b / 2 :: stkL (c + b / 2 :: K)) <* [S0]) [3]). split; [intro E; contradiction|]. split.
    - intros Y r. unfold at_object, held, under, ahead. cbn [isV kT]. replace (b mod 2) with 1 by (destruct O; subst; reflexivity).
      eapply evstep_trans; [apply tail_erase|]. exact (contact7 [S0] 1 _ [] Y _ ltac:(cbn; auto)).
    - intros N r HN. replace (kind (contact K1 b)) with K1 by (destruct O; subst; reflexivity). unfold taken. rewrite Op.
      replace N with (6 + (N - 6)) at 1 by lia. rewrite <- lpow_add'.
      eapply evstep_trans; [exact (walk_digits [] _ _)|].
      eapply evstep_trans; [exact (two_die (base a m) (stkL (c + b / 2 :: K)) (2 + b / 2) _)|].
      pose proof (push_run (c + b / 2 :: K) (2 + b / 2 + 5) [0] a m (tc t1 *> [S0]^^(N - 6) *> r)) as Q.
      rewrite repeat_app, <- app_assoc in Q. replace (2 + b / 2 + 5) with (7 + b / 2) in Q by lia.
      cbn [rev] in Q. rewrite <- app_assoc in Q. exact Q. }
  all: eexists; split; [intros _; reflexivity|]; split;
    [|intros N r _; replace (taken _ b) with 0 by (unfold taken; rewrite Op; reflexivity); rewrite Nat.sub_0_r;
      replace (kind (contact _ b)) with KE by (destruct b as [|[|[|b]]]; reflexivity); exact (walk_digits _ _ _)].
  all: intros Y r; rewrite rev_app_distr, rev_involutive.
  - apply (contact7 _ (b mod 2) _ (stkL (b / 2 :: c + b / 2 :: K))). destruct b as [|[|[|[|b]]]]; [cbn; auto..|lia].
  - apply (contact7 _ (c + b + 2) _ (stkL K)). destruct b as [|[|[|[|b]]]]; try discriminate Op; [..|lia];
      (destruct c as [|[|c]]; [..|lia]); cbn; auto 12.
Qed.
(* A word that is opened one pair further on wakes by the marker alone. *)
Lemma wake n V x Y far N beh : OneLife Y far beh N -> Raw K1 (S (S n)) x -> val K1 x = V -> (V mod 4 = 0)%Z ->
  exists x', Raw KE (S n) x' /\ (2 * val KE x' = 2 * pow (S (S n)) - 4 - V)%Z /\ Go true K1 x (fun r => rs (T1 :: Y) (far r)) KE x' (fun r => [S0]^^N *> beh r) (-1)%Z.
Proof.
  intros W R HV M.
  apply (touches K1 KE 0 n _ (fun r => rs (T1 :: Y) (far r)) _ (fun c K => (rev K ++ [c], 0))
    (fun v => 2 * v = 2 * pow (S (S n)) - 4 - V)%Z V x (-1)%Z (Nat.le_0_l _) M); [|exact R|exact HV|].
  - intros c K l m r _. unfold at_object, held, under. cbn [isV]. rewrite Nat.add_0_r.
    eapply evstep_trans; [exact (base2 (base l m) (stkL (c :: K)) Y (far r))|].
    eapply evstep_trans; [apply W|]. rewrite <- (rev_involutive (c :: K)). apply walk_digits.
  - intros c K (A & S1 & S2 & C). facts.
Qed.
(* The first digit above the stack fixes the lower bound on the
   incoming value, before adding the residue. *)
Definition need k b : Z := match k, b with KV, (0 | 1) => 7 | KV, 2 => 14 | KV, _ => 17 | _, _ => -1 end.
Lemma need_range k b : (-1 <= need k b <= 17)%Z.
Proof. destruct k, b as [|[|[|b]]]; cbn [need]; lia. Qed.
(* When the word is opened here, the row left on the stack already
   gives the next register, with the charge of the contact. *)
Lemma wake_digits k b n V : gapOpened k b = false -> b<=3 -> (V mod 4=0)%Z ->
  (need k b <= V - Z.of_nat b)%Z -> (k = K1 -> V+16 <= 2*pow (S (S n)))%Z ->
  forall c K, Stack n V c K -> let y := (rev K ++ wakeTip k b c, 0) in let e := contact k b in
  (pushed K (dig (kind e) y)+tofs k = Z.of_nat (3+c)+tofs (kind e)+Z.of_nat (b+6+taken k b))%Z /\
  Raw (kind e) (size e (S (S n))) y /\ gives e b (taken k b) (S (S n)) V (val (kind e) y).
Proof.
  intros Op Hb M P Q c K (A & S1 & S2 & C). cbv zeta.
  destruct k; [|specialize (Q eq_refl)|]; (destruct b as [|[|[|[|b]]]]; [..|lia]); try discriminate Op; cbn [need] in *;
    cbn [wakeTip Nat.div Nat.modulo Nat.divmod fst snd Nat.sub]; rewrite ?Nat.add_0_r; unfold taken; cbn [contact gapOpened Nat.even] in *; facts.
Qed.
Theorem row_contact k b N obj beh n V : (k = KV -> b <> 0) -> b <= 3 -> impact (gapOpened k b) obj beh N -> 8 <= N -> (V mod 4 = 0)%Z -> (need k b <= V - Z.of_nat b)%Z ->
  (k = K1 -> gapOpened k b = false -> V + 16 <= 2 * pow (S (S n)))%Z ->
  Step true k (contact k b) b (taken k b) (fun r => [S0]^^b *> obj r) (fun r => [S0]^^(N - taken k b) *> beh r) (S (S n)) V (if gapOpened k b then 10 else 6).
Proof.
  intros Ac Hb (Y & far & T) HN M P Q x R HV. destruct (gapOpened k b) eqn:Op; destruct T as [EZ T].
  2: { apply (touches k (kind (contact k b)) b n _ obj _ (fun c K => (rev K ++ wakeTip k b c, 0))
      (gives (contact k b) b (taken k b) (S (S n)) V) V x _ Hb M); [|exact R|exact HV|].
    - intros c K l m r C. rewrite EZ. destruct (enter k b c K l m Op Hb C) as (L & _ & In & Back).
      eapply evstep_trans; [apply In|]. eapply evstep_trans; [apply T|]. apply Back. lia.
    - exact (wake_digits k b n V Op Hb M P (fun E => Q E eq_refl)). }
  destruct k; [discriminate Op|assert (Ev : b = 0 \/ b = 2) by (destruct b as [|[|[|[|b]]]]; try discriminate Op; lia)|
    assert (b = 1) by (specialize (Ac eq_refl); destruct b as [|[|[|b]]]; [lia|reflexivity|discriminate Op..])].
  - cbn [need] in P. unfold taken. rewrite Op. replace (contact K1 b) with (Row KE false 1 5) by (destruct Ev; subst; reflexivity). clear Ac Q Op.
    destruct (touches K1 K1 b n (S (S (S (n + 2)))) obj (fun r => rs (T1 :: Y) (far r))
      (fun c K => (rev K ++ [c + b / 2; b / 2; 0; 0; 2], 0))
      (fun v => v = 8 * (2 * pow (S (S n)) - 1 - V + Z.of_nat b))%Z V x (Z.of_nat (b+14)) Hb M) as (x1 & R1 & V1 & G1); [|exact R|exact HV| |].
    + intros c K l m r _. rewrite EZ. unfold at_object. replace (ahead K1 b c) with [S1] by (destruct Ev; subst; reflexivity).
      pose proof (k12_stack Y (held K1 b (under K1 b c K)) l m (far r)) as G. unfold held, under in *. cbn [isV rev] in G.
      rewrite <- !app_assoc in G. exact G.
    + intros c K (A & S1 & S2 & C). destruct Ev as [-> | ->]; cbn [Nat.div Nat.divmod fst Nat.sub Nat.add]; facts.
    + destruct (wake _ _ x1 _ _ _ _ T R1 V1 ltac:(lia)) as (x2 & R2 & V2 & G2). exists x2.
      replace (size (Row KE false 1 5) (S (S n))) with (S (S (n + 2))) by (cbn; lia). split; [exact R2|].
      split.
      2: { replace (Z.of_nat (b+10+3)) with (Z.of_nat (b+14) + -1)%Z by lia.
           exact (go_trans _ _ _ _ _ _ _ _ _ _ G1 G2). }
      replace (n + 2) with (S (S n)) in V2 by lia. nums. pows. lia.
  - subst b. cbn [need] in P. clear Ac Q Op.
    assert (Top : (V <= 2 * pow (S (S n)))%Z).
    { destruct R as (_ & L & I). pose proof (sums _ I) as (_ & B & D). rewrite length_rev, L in D. unfold val, fs in HV. lia. }
    (* the first contact merges the last two digits l and 0 into l + 2 and keeps the kind, the second one is the row of a marker behind one blank *)
    destruct (touches KV KV 1 n (S (S (S n))) obj (fun r => rs (T1 :: T0 :: T1 :: Y) (far r))
      (fun c K => (rev K ++ [c + 2], 0)) (fun v => v = 2 * (2 * pow (S (S n)) + 6 - V))%Z V x 8%Z Hb M) as (x1 & R1 & V1 & G1); [|exact R|exact HV| |].
    { intros c K l m r C. rewrite EZ. exact (contact_reg KV Mark 1 _ c K eq_refl eq_refl ltac:(lia) C l m _). }
    { intros c K (A & S1 & S2 & C). facts. }
    destruct (row_touch KV Mark 1 _ (S n) (val KV x1) eq_refl eq_refl ltac:(lia) ltac:(rewrite V1; pows; lia) ltac:(cbn [least]; rewrite V1; pows; lia) ltac:(discriminate) x1 R1 eq_refl) as (x2 & R2 & V2 & j & Cost & G2).
    pose proof (ex_intro _ j (conj Cost (fun l m r => G2 l m (rs (T1 :: Y) (far r)))) : Go true KV x1 (fun r => rs (T1 :: T0 :: T1 :: Y) (far r)) K1 x2 (fun r => rs (T1 :: Y) (far r)) 7%Z) as G4.
    cbn [kind] in R2, V2. replace (size _ (S (S (S n)))) with (S (S n)) in R2 by (cbn; lia). unfold gives in V2. cbn [turn more plus used] in V2. rewrite p4_0 in V2.
    destruct (wake n (val K1 x2) x2 _ _ _ _ T R2 eq_refl ltac:(pows; lia)) as (x3 & R3 & V3 & G3). exists x3.
    replace (size (contact KV 1) (S (S n))) with (S n) by (cbn; lia). split; [exact R3|].
    split.
    2: { exact (go_trans _ _ _ _ _ _ _ _ _ _ G1 (go_trans _ _ _ _ _ _ _ _ _ _ G4 G3)). }
    cbn [contact taken gapOpened] in *; nums. pows. lia.
Qed.
(* THE CONTACT with a word that has one life, as a step with known values. Only the odd contact needs room at the upper end, to push its
   second digit 7 or 8. *)
Theorem contact_raw k m I N obj beh : let b := bres I in 4 <= m -> 8 <= N -> (k = KV -> b <> 0) -> (need k b <= I)%Z ->
  (k = K1 -> gapOpened k b = false -> (I + Z.of_nat b + 16 <= 2 * pow m)%Z) -> impact (gapOpened k b) obj beh N ->
  StepD true (k, m, I) obj beh (next (contact k b) (k, m, I) (Z.of_nat N)) ((if gapOpened k b then 10 else 6)+N).
Proof.
  intros b Q N8 A C U T. destruct (bres_spec I) as (d & D & B). fold b in D, B.
  apply (land true k m I (contact k b) obj beh N (if gapOpened k b then 10 else 6) (fun _ => Q)); [pose proof (need_range k b);lia|].
  intros n -> M. fold b in M |- *. exists (taken k b). split.
  { clear - B. clearbody b. unfold taken. rows k b; unfold grows, weight, half; cbn [turn more kind isV]; rewrite ?p4_0, ?p4_1; intros; lia. }
  assert (taken k b <= 6) by (unfold taken; destruct (gapOpened k b), k; lia).
  split; [lia|]. split; [left; lia|].
  apply row_contact; try assumption; lia.
Qed.
(* The opening of any stopped word. The register that wakes is d rounds
   further on. After its first round the continuation has the entire tail.
   Its gap plus the charge of the word is unchanged. *)
Theorem stopped_impact o k p G obj tail beh z : let u := train_size o p in
  1 <= u ->
  (forall r, obj r = stop_tape (isV k) (kT k) (S p) ([S0]^^G *> tail r)) ->
  (topCost 3 p <= topCost 2 p + Z.of_nat G)%Z ->
  raw_life k u (Z.of_nat G-Z.of_N (wakeNeed u p))%Z tail z beh ->
  impact o obj beh (N.to_nat z).
Proof.
  intros u Hu O Space Life. set (d:=Nat.b2n o).
  assert (Hd:d<=1) by (unfold d;destruct o;cbn;lia).
  assert (D:p=u+d) by (clear - Hu;unfold d,u;destruct o;cbn [train_size Nat.b2n] in *;lia).
  set (w:=topWord u (2+d)).
  pose proof (wake_sum p u ltac:(lia)) as Paid.
  assert (Room:(topCost (3+d) u <= 8*aL u+6+(Z.of_nat G-Z.of_N (wakeNeed u p)))%Z).
  { rewrite <- cost_split by (pose proof (Lp_ge u);lia). replace (d+u) with p by lia. lia. }
  destruct (opens k u _ _ _ _ d Hu Hd Room Life) as (G' & K & R). fold u d in K,R.
  set (Y:=enc (regD (isV k) [0] w)). set (far:=fun r=>tc (tin (isV k) (kT k) w) *> [S0]^^G *> tail r).
  assert (A:OneLife Y far beh (N.to_nat z-3*d)).
  { intros l r. exact (evstep_trans _ _ _ _ (first_round (isV k) (kT k) u d G (kT_ok k) Hd Hu G' ltac:(rewrite <-D;lia) l (tail r)) (progress_evstep _ _ _ (R l r))). }
  exists Y,far. unfold d in *. destruct o; cbn [Nat.b2n] in *.
  - split;[|exact A]. intro r. rewrite O,stopped_tape by lia. unfold fzr. replace p with (S u) by lia.
    rewrite top_front by (pose proof (Lp_ge u);lia). destruct (open_word (isV k) (kT k) _ (top_ne u 3 Hu)) as [U F]. rewrite U,F. reflexivity.
  - split;[|rewrite <- (Nat.sub_0_r (N.to_nat z));exact A]. intro r. rewrite O,stopped_tape by lia. replace p with u by lia. reflexivity.
Qed.
(* The ordinary life spends the need of the word and exposes a train. *)
Theorem word_impact o k p g obj : let u := train_size o p in 1 <= u ->
  (forall r, obj r = stop_tape (isV k) (kT k) (S p) ([S0]^^(N.to_nat (wakeNeed u p) + g) *> r)) -> impact o obj (train (endBy k) u g) (6 * Lp u).
Proof.
  intros u Hu O. replace (6*Lp u) with (N.to_nat (6*LpN u)) by lia.
  refine (stopped_impact o k p (N.to_nat (wakeNeed u p)+g) obj (fun r => r) _ _ Hu O _ _); fold u.
  - pose proof (size_near o p : p-1<=u<=p). pose proof (wake_sum p u ltac:(lia)) as W.
    pose proof (Lp_ge u). pose proof (cost_range 3 p). lia.
  - replace (Z.of_nat (N.to_nat (wakeNeed u p)+g)-Z.of_N (wakeNeed u p))%Z with (Z.of_nat g) by lia.
    exact (dies_raw k u g Hu).
Qed.

(** ** wake_frozen: A register that has used up its gap wakes the frozen word in front of it. *)
Local Open Scope Z_scope.
(* On waking a word, a head digit becomes one pair or a new head digit appears.
   The next price is twice what remains of the full width W after paying
   the incoming value I and the size of the word, 4^(p+1). *)
Theorem wakes_frozen h q I p g Y : (h <= 1)%nat -> (2 <= q)%nat -> (1 <= p)%nat ->
  let W := 4 * (Z.of_nat h + 1) * p4 q in -1 <= I ->
  Y = 2 * (W - I - p4 (S p)) ->
  StepD true (atSize KE h q I) (fun r => WOv (S p) *> [S0]^^(N.to_nat (wakeNeed p p) + g) *> r) (train Short p g)
    (atSize KE (1-h) (h+q) (Y - 2)) (6+6*Lp p)%nat.
Proof.
  intros H Q P W V0 E. pose proof (Lp_ge p) as L. pose proof (Lp_Z p) as Len.
  replace (atSize KE (1-h) (h+q) (Y-2)) with (next (contact KE (bres I)) (atSize KE h q I) (Z.of_nat (6*Lp p))).
  - refine (contact_raw KE (2*q+1+h) I (6*Lp p) _ _ ltac:(lia) ltac:(lia) ltac:(discriminate) V0 ltac:(discriminate) _).
    exact (word_impact false KE p g _ P (fun r => eq_sym (stop_cells tE (S p) _))).
  - unfold next, atSize, valueOf, size. cbn [zl contact kind more turn plus].
    change (p4 1) with 4. rewrite pow_dig by exact H. unfold W in E. f_equal; [f_equal|]; lia.
Qed.

(** ** child_cost: What an overflowed parent of size P takes from its child: the blanks with which its word wakes. By debc_gen and wake_sum they are
   the cells of the sweep over it and the toll. *)
Theorem room_next P u : (1<=P<=S u)%nat ->
  Z.of_N (wakeNeed u P) + Tthr (S P) = 8 * aL u + 6.
Proof.
  intros (H & U). rewrite wake_sum by exact U. unfold Tthr. pose proof (Lp_ge P).
  assert (E:topCost 1 (S P)=topCost 2 P) by exact (cost_split P 1 1 ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem debc_K ka : debc (P0K ka) = 4%nat.
Proof. destruct (P0K_words ka) as (_ & A & B). pose proof (debc_gen (P0K ka) ltac:(unfold P0K; lia)). lia. Qed.
(* THE FEE OF THE PARENT: the need of its wake and 4, less the price at which the register of the child would bring the amount 0.
   A child brings its gap less this fee and its own price (leaves_child). *)
Definition parentFee P := Z.of_N (wakeNeed P P) + 4 - priceOf (2 * P + 2) 0.
Lemma parentFee_wake P : Z.of_N (wakeNeed P P) <= parentFee P.
Proof. unfold parentFee,priceOf. pose proof (bias_bounds (2*P+2)). lia. Qed.

(** ** child_behind_parent: The price and token that a child takes from the train of the frozen word. *)
Definition FF (P : nat) : Z := p4 (P + 2).
Lemma FF_LpN P : FF P = 3 * aL (S P) + 1.
Proof. unfold FF. rewrite (Lp_Z (S P)). replace (P + 2)%nat with (S (S P)) by lia. ring. Qed.
(* At the first marker the price is 6·4^(P+1)−2y. The short word behind
   the train takes the resulting price to the price of the child. *)
Definition childPrice P y := 16 * afterValue P (6 * p4 (S P) - 2 * y) - 18.
Definition childToken P a y := childPrice P y - y + a + 2 * aL (S P) + 9.
Lemma child_price P y : 15 * childPrice P y = 22 * FF P * FF P - 30 * FF P * y - 142.
Proof.
  pose proof (fall_price P (6 * p4 (S P) - 2 * y)).
  unfold childPrice, FF. replace (P + 2)%nat with (S (S P)) by lia. rewrite !fourS in *. lia.
Qed.
(* Changing the child's value changes its price by two scales per unit. *)
Lemma child_shift P y z : childPrice P y=childPrice P z+2*FF P*(z-y).
Proof. pose proof (child_price P y). pose proof (child_price P z). lia. Qed.
(* Both a pair and a row pay this price. The next scale is X squared,
   so an interval on 352X-120y bounds the price in both scales. *)
Lemma child_bounds p y a b c : let X:=p4 (S p) in let q:=p4 (2*p+2) in
 let r:=childPrice p y in a*X+b<=352*X-120*y<=c*X ->
 a*q+b*X<=15*r+142<=c*q /\ r mod 16=14.
Proof.
 intros X q r (L & U). split;[|unfold r,childPrice;lia].
 pose proof (child_price p y) as E. unfold FF in E. replace (p+2)%nat with (S (S p)) in E by lia.
 rewrite fourS in E. fold X r in E. unfold q. replace (2*p+2)%nat with (S p+S p)%nat by lia. rewrite p4plus. fold X.
 apply (Z.mul_le_mono_nonneg_l _ _ X (Z.lt_le_incl _ _ (four_pos _))) in L,U. split;lia.
Qed.

(** ** child_lives: Every child of an overflowed parent lives if the value with which it arrives is not too large. *)
(* Every child of an overflowed parent lives if its value Y at the parent satisfies 15 Y < 44 * 4^(P+1) and -1 <= Y, for 1 <= P (leaves_child).
   The child touches the frozen word behind the parent like every other register (wakes_frozen), which leaves the train of gaps 6 Lp P, ...,
     6 Lp 1, 6.
   It falls through this train by the same theorem as a merge (fall_word), only with the tail tE: its price at the first gap is 6 * 4^(P+1) - 2 Y. *)
(* THE CHILD. It arrives at a frozen word with Y = V + 4 - g and the gap G behind this word covers the fee of the parent, which wakes the word. The first gap
   leaves the price 6 * 4^(P+1) - 2 Y in front of the train. The train ends in Short at KE, so any gap may be left behind it, and this rest buys the amount of
   the child. As at a marker, a register in front of an object with a gap behind it gives the next register. *)
Theorem leaves_child {P V A g l R c} (G : nat) : (1 <= P)%nat ->
  let Y := V + 4 - Z.of_N g in let T := childToken P A Y in let r := Z.of_nat G - parentFee P - childPrice P Y in
  -1 <= Y -> 15 * Y < 44 * p4 (S P) -> parentFee P <= Z.of_nat G ->
  leaves (S P) V A g l (WOv (S P) *> [S0]^^G *> R) c -> exists d, c -[tm]->+ d /\ brings (2 * P + 2) r (Z.to_N T) l R d.
Proof.
  intros HP Y T r Y0 Y1 Rest (c1 & B & Come & H & Units). fold Y in H, Units.
  pose proof (Z.le_trans _ _ _ (parentFee_wake P) Rest) as Room.
  set (gs := (G - N.to_nat (wakeNeed P P))%nat). set (Y2 := 6 * p4 (S P) - 2 * Y). pose proof (fourS P).
  assert (EG : G = (N.to_nat (wakeNeed P P) + gs)%nat) by (unfold gs; lia). rewrite EG in H.
  assert (Ev : (2 | Y2)) by (exists (3 * p4 (S P) - Y); unfold Y2; ring).
  pose proof (wakes_frozen 0%nat (S P) Y P gs Y2 (Nat.le_0_l _) ltac:(lia) HP Y0 ltac:(unfold Y2; lia)) as Wake.
  pose proof (fall_word KE P (S P) Y2 Short _ gs ltac:(discriminate) Ev ltac:(unfold Y2; lia) HP ltac:(lia) eq_refl ltac:(cbn [fee]; lia)) as Fall.
  destruct (pass_word (step_join Wake Fall) H) as (d & Run & D).
  exists d. split; [exact (evstep_progress_trans _ _ _ _ Come Run)|].
  assert (E : next (Row K1 false 2 16) (priced KE (P + S P) (afterValue P Y2)) (Z.of_nat gs) = priced K1 (S (2 * P + 2)) (priceOf (2 * P + 2) r)).
  { rewrite priceOf_sub. unfold r, parentFee, childPrice. fold Y2. unfold priced, atSize, next, valueOf, size.
    cbn [turn kind more plus zl]. change (p4 2) with 16. f_equal; [f_equal|]; lia. }
  rewrite E in D. pose proof (token_low D) as Low. eexists. split; [exact D|].
  pose proof (wake_width P) as W. rewrite priceOf_sub in *. clear - Low Units W EG. unfold T, r, childToken, parentFee in *.
 change (length (cells Short)) with 14%nat in *. cbn [Lp tofs] in *. lia.
Qed.

(** ** row_constants: The costs of a row depend only on its size and its fresh word. *)
Lemma p4_lin n : (5 <= n)%nat -> 100 * Z.of_nat n <= p4 n.
Proof. intro H. destruct (line_below 100 0 5 n ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) H) as [_ L]. lia. Qed.
(* The value of a merge in closed form, at every size. It is a multiple of four. *)
Theorem merge_value P x : let a:=p4 P in 15*mergeValue P x=4096*(a*a)+1920*(a*(x+bias P))-76 /\ mergeValue P x mod 4=0.
Proof.
 intro a. split;[|unfold mergeValue,exitV,shortE;lia].
 pose proof (exitV_15 P (S P) (24*p4 P-4*(x+bias P))) as E.
 change (S (S P+P))%nat with (2+(P+P))%nat in E. rewrite !p4plus in E. unfold mergeValue. fold a in E |- *. change (p4 2) with 16 in E. lia.
Qed.
(* The child starts at the scale of the merge and reaches the square
   of that scale in the next row. These identities hold at every size. *)
Lemma child_scale P : let X:=p4 (PEof P) in
 X=256*(p4 P*p4 P) /\ FF (2*P+3)=4*X /\ p4 (Pnx P)=X*X.
Proof.
 intro X. unfold X,FF. split.
 - replace (PEof P) with (4+(P+P))%nat by (unfold PEof;lia). rewrite !p4plus. reflexivity.
 - replace (2*P+3+2)%nat with (S (PEof P)) by (unfold PEof;lia).
   replace (Pnx P) with (PEof P+PEof P)%nat by (unfold Pnx,PEof;lia). rewrite fourS,p4plus. split;reflexivity.
Qed.
(* The leading coefficient is 4096/15. From size 240 on the digit sum fits between the same consecutive integers. *)
Theorem merge_bounds P x : (N.to_nat 240<=P)%nat -> let a:=p4 P in 273*(a*a)+128*(a*x)<=mergeValue P x<=274*(a*a)+128*(a*x).
Proof.
 intros H a. pose proof (proj1 (merge_value P x)) as E. cbv zeta in E. pose proof (A_big _ H) as B. fold a in E,B. clearbody a.
 pose proof (bias_bounds P). assert (0<=1000000*(a*bias P)<=a*a) by (clear - B H H0;nia). lia.
Qed.

(** ** price_charge_at: The charge 4(x+bias P) of a price x at the size P, and what a call can cost. *)
Definition chargeAt P x := 4*(x+bias P).
(* What a call can cost at most. Up to this price the child is sent whole and the gap that comes back is large, paid or not. *)
Definition callable P x := 15*chargeAt P x<=352*p4 P.
(* The borders of a price at a positive size. A call can take every price up to four times the width and none above AP. Three times
   any price that it cannot take pays the toll, which lies between AP and twice AP and is at most 12 times the width. *)
Lemma call_window P x : (1<=P)%nat -> (x<=4*p4 P -> callable P x) /\ (callable P x -> x<=AP P) /\ (15*chargeAt P x<=352*p4 P \/ tollL P<=3*x) /\
 AP P<tollL P<=2*AP P /\ tollL P<=12*p4 P.
Proof. intro H. pose proof (bias_bounds P). pose proof (L_A P). pose proof (pow4_lin P). unfold callable,tollL,AP,chargeAt. lia. Qed.

(** ** merge_fee: The child that a merge starts, in a row or at the root: its value, its price, and the token that it sends back. *)
(* What the price x and the gap g leave for the child: its value. *)
Definition hitValue P x g := mergeValue P x+4-g.
(* A fee made at the prices b and c, and the value that it leaves at the price d. Both only need quarter charges. *)
Lemma train_price P b c : (N.to_nat 240<=P)%nat -> 0<=b -> 0<=c -> let X:=p4 P in let B:=b+bias P in let C:=c+bias P in
 15*Z.of_N (train_cost P b c)=4096*(X*X)+1920*(X*B)-480*X+15*B+60*C+74.
Proof.
 intros R B C. pose proof (proj1 (merge_value P b)) as E. pose proof (merge_bounds P b R) as O. pose proof (A_big P R) as A. pose proof (L_A P) as L. pose proof (bias_bounds P).
 assert (0<=p4 P*b) by (apply Z.mul_nonneg_nonneg;[pose proof (four_pos P);lia|exact B]). cbv zeta in *.
 unfold train_cost,hold,middleFee,pastGap,mergeToken,tollL. rewrite (Z2N.id (_+14)) by lia. rewrite Z2N.id by lia. lia.
Qed.
Lemma hit_closed P b c d : (N.to_nat 240<=P)%nat -> 0<=b -> 0<=c ->
 hitValue P d (Z.of_N (train_cost P b c))=128*p4 P*(d-b)+32*p4 P-6-(b+bias P)-4*(c+bias P).
Proof. intros R B C. pose proof (train_price P b c R B C) as E. pose proof (proj1 (merge_value P d)). cbv zeta in *. unfold hitValue. lia. Qed.
(* The token that the child sends back. *)
Definition token P x g := childToken (2*P+3) (mergeToken P x) (hitValue P x (Z.of_N g)).
(* A call must return a large odd gap. *)
Definition richToken P v := 12288*(p4 P*p4 P)<=v<=32*p4 (Pnx P) /\ v mod 2=1.
(* Merging a fee made at b,c. The charge of x alone leaves 480 scales
   spare in the child's value. The lower bound needs b<=x. The token
   needs no ordering, and only the parity of b+x matters. *)
Theorem token_line P b c x : let A:=p4 P in (N.to_nat 240<=P)%nat -> 0<=b -> 0<=c ->
 let y:=hitValue P x (Z.of_N (train_cost P b c)) in
 (forall k n,0<k -> k*chargeAt P x<=n*A -> 8*k*(y+480*A)<n*p4 (PEof P)) /\
 (b<=x -> b+4*c<=31*A -> 3<=y) /\
 (128<=44*p4 (PEof P)-15*y<=48*p4 (PEof P) -> 0<=x<=AP P+1 -> (b+x) mod 2=0 ->
  richToken P (token P x (train_cost P b c))).
Proof.
 intros A L B C y. pose proof (A_big P L) as (A1 & A2). fold A in A1,A2.
 pose proof (hit_closed P b c x L B C) as E. fold A y in E.
 pose proof (bias_bounds P) as H0.
 destruct (child_scale P) as (Scale & F1 & F2). fold A in Scale.
 split.
 { intros k n K H. assert (Bound:8*(y+480*A)<256*A*chargeAt P x).
   { pose proof (Z.mul_le_mono_nonneg_l 4 (b+bias P) A ltac:(lia) ltac:(lia)).
     unfold chargeAt. lia. }
   rewrite Scale.
   apply (Z.mul_lt_mono_pos_l k _ _ K) in Bound. apply (Z.mul_le_mono_nonneg_l _ _ (256*A) ltac:(lia)) in H. lia. }
 split;[intros M T;pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) M);lia|].
 intros Window X D. unfold AP in X. fold A in X.
 pose proof (proj2 (merge_value P x)) as Od. pose proof (bias_four P ltac:(lia)). pose proof (merge_bounds P x L) as O. pose proof (L_A P). cbv zeta in O. fold A in O,H1.
 assert (Ax:0<=A*x<=8*(A*A)) by (clear - X A1 H0;nia).
 destruct (child_bounds (2*P+3) y 0 1024 384 ltac:(fold (PEof P);lia)) as (Price & Digit).
 replace (2*(2*P+3)+2)%nat with (Pnx P) in Price by (unfold Pnx;lia). fold (PEof P) in Price.
 pose proof (FF_LpN (2*P+3)) as F.
 unfold richToken,token,childToken,mergeToken. fold A y. split;lia.
Qed.
(* What the gap gf behind an overflowed word leaves over the fee of that parent, *)
Definition thirdGap (P:nat) (gf:N) := Z.of_N gf-parentFee (2*P+3).
(* What the child sends on: this rest, less its price. *)
Definition further P x g gf := thirdGap P gf-childPrice (2*P+3) (hitValue P x (Z.of_N g)).
(* The gap that its token leaves in the row. *)
Definition returnGap P x g := Z.to_N (token P x g).

(** ** merge_full: A contact merges with the train in front of it whenever its price leaves 8/15 of a train (merges_at). Neither the digits of the register nor
   its bank matter. The register falls through the train and settles in the first blanks behind it (long_fall). *)
Theorem merges_at P x g m l R c : (2<=P)%nat -> Lands P x -> callable P x -> 4<=Z.of_N g ->
  brings P x m l (trailR [(6 * LpN P)%N] (train Long P (N.to_nat g) R)) c -> merges P x g (pushMark l m) R c.
Proof.
  intros Big L Max Hg B. destruct (meet (H := (6 * LpN P)%N) Big L (N.le_refl _) B) as (c' & Run & St). unfold callable in Max.
  pose proof (Lp_Z P) as F1. rewrite !fourS in F1.
  (* At the contact the register has itself the price 24X - A, for the charge A of x. *)
  set (y := 24 * p4 P - chargeAt P x) in *.
  replace (priceOf P _) with y in St by (unfold y, chargeAt, priceOf, pastGap, tollL, AP; lia).
  assert (Even : (2 | y)) by (exists (2 * (6 * p4 P - bias P - x)); unfold y, chargeAt; ring).
  destruct (long_fall P P y _ g _ R c' ltac:(lia) Even ltac:(unfold y; lia) Hg St) as (d & B0 & Go & H & C).
  unfold merges. change (mergeValue P x) with (exitV P (S P) y). exists d, B0. split; [exact (evstep_trans _ _ _ _ Run Go)|]. replace (PEof P) with (S P + P + 3)%nat by (unfold PEof; lia). split; [exact H|].
  rewrite C. unfold mergeToken. change (mergeValue P x) with (exitV P (S P) y). set (V := exitV P (S P) y). unfold y, chargeAt, markGap, tollL.
  pose proof (bias_bounds P) as BB. clear - F1 Big L BB. destruct L as (_ & _ & L1). unfold AP in L1. lia.
Qed.

(** ** merge_token: A merge from its token, debt and gap: the register it leaves and the counter it adds. *)
Local Open Scope nat_scope.
Local Open Scope sym_scope.
Definition sizeM ka := PEof (PK ka).
Local Open Scope Z_scope.
(* At the end of a row the outgoing register is K1 with a head digit.
   After a loose row it is KE without one. Both have a margin to cross. *)
Definition middle (a:bool) q D := if a then 2*p4 q<=D<=6*p4 q else p4 q<=2*D<3*p4 q.
Definition rowStop (a:bool) q (l r:side) c := exists D B,
 middle a q D /\ Z.of_nat B<=(if a then 8 else 256)*p4 q /\
 holding (atSize (if a then K1 else KE) (if a then 1 else 0)%nat q D) B l r c.
(* Behind h blanks the word of a small price r is such a register. *)
Lemma merged_holds {P r g l R c} : (N.to_nat 240<=P)%nat -> 0<=r -> 4*r<=p4 P -> 2*Z.of_N g<=p4 (PEof P) -> merges P r g l R c ->
 exists d, c -[tm]->* d /\ rowStop false (PEof P) l R d.
Proof.
 intros S0 R0 U Hh (d & B & Run & Hold & N). pose proof (A_big P S0).
 pose proof (proj1 (child_scale P)) as W. cbv zeta in W. pose proof (merge_bounds P r S0) as O. cbv zeta in O. pose proof (L_A P). pose proof (bias_bounds P).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 P) ltac:(lia) U).
 pose proof (Z.mul_nonneg_nonneg (p4 P) r ltac:(lia) R0).
 exists d. split;[exact Run|]. do 2 eexists. split;[|split;[|exact Hold]];
 unfold middle,mergeToken,PEof in *;lia.
Qed.

(** ** margin_rate: A register's margin: the value it has in reserve, that every reading keeps it, and when it can grow in scale. *)
(* The reserve is at least one part in 2r of the half-width z.
   A register with r+1 in place of r releases 1/(2r(r+1)) of z. *)
Definition margin_held r (z M:Z) := z<=2*Z.of_nat r*M.
(* The rate of every register that comes back at the end of a level, a child's or its parent's. The child needs nearly all of it: the
   price of its first marker is only known to be at most AP, and 1024 X of width stand against 40 X - 32 X. *)
Definition entry := 128%nat.
(* No register of a level gets a larger r. *)
Definition top := 256%nat.
Definition margin r X k m b s := (exists I, s = (k,m,I) /\ b = bres I) /\ margin_held r (zl s) (reserve s-keep k X).
(* Nonnegative costs and positive range widths *)

Lemma keep_nn k X : 0<=X -> 0<=keep k X.
Proof. intro H. unfold keep. destruct (isV k);lia. Qed.
Lemma zl_pos s : 0 < zl s.
Proof. destruct s as [[k m] V]. unfold zl. apply Z.pow_pos_nonneg; lia. Qed.
(* At a known value. *)
Lemma born r X k m V : margin_held r (zl (k,m,V)) (reserve (k,m,V)-keep k X) -> margin r X k m (bres V) (k,m,V).
Proof. intro B. split;[exists V;split;reflexivity|exact B]. Qed.
Lemma held_pos r s M : margin_held r (zl s) M -> 0<M.
Proof. unfold margin_held. intro H. pose proof (zl_pos s). nia. Qed.
(* one step at the same reserve: the form every law `margin r .. s -> exists d, .. /\ margin r .. d` ends with *)
Lemma lin a b r z z' M M' : 0<a -> 0<=b -> a*z'=b*z -> b*M<=a*M' -> margin_held r z M -> margin_held r z' M'.
Proof.
 unfold margin_held. intros A B E L H. nia.
Qed.
(* Lowering the fixed charge or asking for a smaller fraction uses the same surplus. *)
Lemma relax r r' X Y k m b s : (r<=r')%nat -> Y<=X -> margin r X k m b s -> margin r' Y k m b s.
Proof.
 intros R L [F H]. split;[exact F|].
 assert (keep k Y<=keep k X) by (unfold keep;destruct (isV k);lia).
 pose proof (held_pos _ _ _ H). unfold margin_held in *. nia.
Qed.

(** ** margin_law: Every reading of an object keeps the margin: the law for one row of the table of contacts, for a marker, and for the blanks that are left
   behind an object. *)
Local Open Scope nat_scope.

(* A margin pays for a row of any length. A short row costs less than the
   reserve, and the range of a long one is far larger than its cost. *)
Lemma open_any r X k m b s : (1<=X)%Z -> margin r X k m b s ->
 exists I,let V:=(I+Z.of_nat (bres I))%Z in
 s=(k,m,I) /\ b = bres I /\ 4<=m /\ (24<=V /\ V+16<=2*pow m)%Z /\
 (margin_held r (zl s) (reserve s-keep k X))%Z.
Proof.
 intros A [(I & -> & J) B].
 pose proof (held_pos _ _ _ B) as Cap.
 assert (K:(32*X<=keep k X)%Z) by (unfold keep;destruct (isV k);lia).
 exists I. split; [reflexivity|]. split; [exact J|]. split; [|split;[|exact B]].
 - unfold reserve,zl in Cap. destruct (le_lt_dec 4 m); [assumption|].
   assert (pow m<=8)%Z by (change 8%Z with (pow 3); apply Z.pow_le_mono_r;lia). lia.
 - destruct (bres_spec I) as (_ & _ & Lt). unfold reserve,center,zl in Cap. lia.
Qed.
(* A missed visit consumes four times the deficit plus twelve. The rest
   keeps the residue of the gap. *)
Lemma gap_res (g:N) (x:Z) : (0<=Z.of_N g-4*x-12)%Z -> rN (Z.to_N (Z.of_N g-4*x-12))=rN g.
Proof.
 intro H. unfold rN. f_equal. apply N2Z.inj. rewrite !N2Z.inj_mod,Z2N.id by lia.
 replace (Z.of_N g-4*x-12)%Z with (Z.of_N g+(-x-3)*4)%Z by lia. apply Z_mod_plus_full.
Qed.
(* A register that keeps its margin keeps it over every word: one step appends `more` digits, so value, range and margin grow by the same factor. *)
(* A reflected marker on KV determines only the parity. Every other
   ordinary row determines the whole residue. *)
Definition residue (partial:bool) g c : Prop :=
 if partial then (Z.of_nat c mod 2=Z.of_nat (rN g) mod 2)%Z else c=rN g.
Definition restOf (e : row) g := residue (turn e && Nat.eqb (more e) 0) g.
Lemma res4 V g : ((V + Z.of_N g) mod 4 = 0)%Z -> bres V = rN g.
Proof. unfold bres, rN. intro H. lia. Qed.
Lemma read_rest e I g m : 2<=m ->
  (if turn e then 2 <= more e /\ (plus e mod 8 = 0)%Z \/ more e = 0 /\ bres I = 1 /\ plus e = 3%Z else ((p4 (more e) * Z.of_nat (bres I) - plus e) mod 4 = 0)%Z) ->
  restOf e g (bres (valueOf e (2 * pow m) I (Z.of_N g))).
Proof.
  intros Q F. destruct (bres_spec I) as (d & Ed & _). unfold restOf, valueOf. destruct (turn e).
  - destruct F as [[M P]|(M & B1 & P)].
    + destruct (more e) as [|[|n]]; [lia|lia|]. apply res4. rewrite !fourS, <- !Z.mul_assoc. set (T := (p4 n * (2 * pow m - I))%Z). lia.
    + rewrite M,P,p4_0. destruct m;[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
      rewrite B1 in Ed. cbn [residue andb Nat.eqb]. unfold bres,rN. lia.
  - apply res4. set (b := Z.of_nat (bres I)) in *.
    replace (p4 (more e) * I)%Z with (- (p4 (more e) * d) * 4 - p4 (more e) * b)%Z by (replace I with (- (4 * d + b))%Z by lia; ring). lia.
Qed.

Theorem next_margin r X e k m Iv g c : 2 <= m ->
  pays k e X g ->
  (margin_held r (zl (k,m,Iv)) (reserve (k,m,Iv) - keep k X))%Z -> c = bres (valueOf e (2 * pow m) Iv g) ->
  margin r X (kind e) (size e m) c (next e (k, m, Iv) g).
Proof.
  intros Q2 U D F. destruct (next_laws e k m Iv g ltac:(lia)) as (W & N).
  split; [eexists;split;[reflexivity|exact F]|]. pose proof (four_pos (more e)).
  refine (lin (half e) (p4 (more e)) r _ _ _ _ _ _ W _ D); [unfold half; destruct (turn e); lia|lia|].
  unfold pays in U. rewrite !Z.mul_sub_distr_l. lia.
Qed.
Definition after (K : regState nat) (w : word) (g : N) :=
  let '(k, m, b) := K in
  match reads k w b with Some e => Some (kind e, size e m, restOf e g) | None => None end.
(* Every ordinary row gives the new kind, length and constraint on the last digit. *)
Theorem read_margin r X k m b s w g k' m' P T : (1 <= X)%Z -> margin r X k m b s ->
  (fee k w b <= Z.of_N g <= 96 * X)%Z -> after (k,m,b) w g = Some (k',m',P) ->
  reads_to s (cells w *> [S0]^^(N.to_nat g) *> T) T (fun d => exists c, margin r X k' m' c d /\ P c).
Proof.
  intros A F [G U] Row. destruct (open_any r X _ _ _ _ A F) as (Iv & -> & -> & Q2 & (V0 & V1) & D).
  unfold after in Row. destruct (reads k w (bres Iv)) as [e|] eqn:H; [|discriminate Row].
  injection Row as <- <- <-. destruct (bres_spec Iv) as (_ & _ & Hb).
  destruct (row_fact _ _ _ _ Hb H) as (_ & Gap & _ & Dig). pose proof (asks k w _ Hb) as (_ & Lo).
  refine (reads_step T _ (read_raw k m Iv w g e H _) _).
  - unfold Room, zl. split; [exact G|]. split; [lia|]. split; [intros _; exact Q2|lia].
  - eexists. split; [exact (next_margin r X e k m Iv _ _ ltac:(lia) (Gap X _ A (conj (N2Z.is_nonneg g) U)) D eq_refl)|].
    exact (read_rest e Iv g m ltac:(lia) Dig).
Qed.
(* in the middle of its range the register reads any marker, and its value moves by the marker *)
Lemma mark_K1 q I g : (24 <= I <= 8 * p4 q - 12)%Z -> (4 <= Z.of_N g)%Z ->
  exists c, (4 <= c <= 28)%Z /\ (c mod 4 = 0)%Z /\ Read (atSize K1 1 q I) Mark g (atSize K1 1 (S q) (4 * I + c - Z.of_N g)%Z).
Proof.
  intros B G. pose proof (pow_dig q 1 (le_n _)). unfold atSize. replace (2 * S q + 1 + 1) with (S (S (2 * q + 1 + 1))) by lia.
  pose proof (marker K1 (2 * q + 1 + 1) I g ltac:(discriminate) ltac:(split; [left|right];lia) ltac:(intros _;lia)) as R.
  exists (markPlus K1 I). split; [|split; [|exact R]]; unfold markPlus; destruct (Z.odd I); [lia|lia|reflexivity..].
Qed.
Fixpoint endRes (b : nat) (gs : list N) : nat := match gs with [] => b | g :: t => endRes (rN g) t end.

(** ** train_step: A register with a margin crosses a train, or wakes a frozen word and crosses it. *)
(* The digit counts of KE, K1 and KV differ by constants at a given width.
   A marker adds two digits to this common scale, a contact adds one. *)
Definition width x w := 2*w+(1-x).
Definition frontDigits fr n := n+match fr with KE=>2 | K1=>1 | KV=>4 end.
Definition frontAt r Y fr n c s := margin r Y fr (frontDigits fr n) c s.
(* One more in the rate releases enough for a new scale A. With r+1 at most 2^d it costs d sizes. An extra three digits on KV pay
   for its eightfold fixed reserve. *)
Lemma raise d A r P fr n b s : S r<=2^d -> 2*(A+d)+5<=n -> frontAt r (p4 P) fr n b s -> frontAt (S r) (p4 A) fr n b s.
Proof.
 intros R L [F H]. split;[exact F|].
 destruct F as (I & -> & _). pose proof (keep_nn fr (p4 P) ltac:(pose proof (four_pos P);lia)) as U.
 assert (Sq:(Z.of_nat r*(Z.of_nat r+1)*(32*p4 A)<=2^Z.of_nat n)%Z).
 { assert (B:(Z.of_nat r+1<=2^Z.of_nat d)%Z) by (change 2%Z with (Z.of_nat 2);rewrite <-Nat2Z.inj_pow;lia).
   refine (Z.le_trans _ (2^Z.of_nat d*2^Z.of_nat d*(32*p4 A)) _ _ _).
   - pose proof (four_pos A). apply Z.mul_le_mono_nonneg_r;[lia|nia].
   - rewrite p4_eq. change 4%Z with (2^2)%Z. change 32%Z with (2^5)%Z.
     rewrite <-Z.pow_mul_r,<- !Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 assert (Due:(2*Z.of_nat r*(Z.of_nat r+1)*keep fr (p4 A)<=2^Z.of_nat (frontDigits fr n))%Z).
 { unfold frontDigits,keep. rewrite Nat2Z.inj_add,Z.pow_add_r by lia.
   destruct fr;cbn [isV];nia. }
 pose proof (zl_pos (fr,frontDigits fr n,I)) as Z0. clear - U H Due Z0.
 unfold zl,margin_held in *. rewrite Nat2Z.inj_succ. destruct r;[cbn [Z.of_nat] in H;lia|nia].
Qed.
(* One marker, one cell. On KE and K1 the front stays. On KV the last digit b decides: 0 keeps the front, 2 and 3 lead to KE, and 1 leads to K1,
   where only the parity of the next digit is known. *)
Definition markFront fr b := match fr,b with KV,0=>KV | KV,1=>K1 | KV,_=>KE | _,_=>fr end.
Definition markRes fr b g := residue (match fr,b with KV,1=>true | _,_=>false end) g.
Theorem mark_read fr r X n b g s T : (4<=Z.of_N g<=64*X)%Z -> frontAt r X fr n b s ->
 reads_to s (trailR [g] T) T (fun d=>exists c,frontAt r X (markFront fr b) (S (S n)) c d /\ markRes fr b g c).
Proof.
 intros G H. refine (read_margin r X _ _ _ _ Mark g _ _ _ T ltac:(lia) H _ _).
 - destruct fr,b as [|[|b]];cbn [fee];lia.
 - destruct fr,b as [|[|[|b]]];unfold after,size;cbn [reads kind turn more restOf markFront];do 3 f_equal;unfold frontDigits;lia.
Qed.
(* On KE and K1 any list of paid markers stays on the same front. *)
Theorem train_low r X k gs T : k<>KV -> Forall (fun g=>(4<=Z.of_N g<=64*X)%Z) gs ->
 forall n b s,frontAt r X k n b s -> reads_to s (trailR gs T) T (frontAt r X k (2*length gs+n) (endRes b gs)).
Proof.
 intros K U. induction U as [|g gs G U IH];intros n b s M;[exact (reads_here s T _ M)|].
 refine (reads_bind (mark_read k r X n b g s (trailR gs T) G M) _). intros a (c & Ma & C).
 assert (c=rN g) as -> by (destruct k;[exact C..|contradiction]). cbn [length endRes].
 replace (2*S (length gs)+n) with (2*length gs+S (S n)) by lia. exact (IH _ _ a ltac:(destruct k;[exact Ma..|contradiction])).
Qed.
(* A whole train, from any front with any last digit. Its first markers bring KV to KE, or to K1 from the last digit 1; then the front stays. A train of one
   marker does this only from the last digits 2 and 3. *)
Definition trainFront fr b := match fr,b with K1,_ | KV,1 => K1 | _,_ => KE end.
Theorem train_front r P T K : forall fr n b s,1<=K<=S (S P) -> (fr=KV -> b<2 -> 2<=K) -> frontAt r (p4 P) fr n b s ->
 reads_to s (trailR (dtsN K) T) T (frontAt r (p4 P) (trainFront fr b) (n+2*K) 2).
Proof.
 induction K as [|K IH];intros fr n b s Kb B H;[lia|].
 refine (reads_bind (mark_read fr r (p4 P) n b _ s (trailR (dtsN K) T) (six_bound K P ltac:(lia)) H) _). intros a (c & M & C).
 assert (D:c=2 \/ fr=KV /\ b=1) by (unfold markRes,residue in C;rewrite six_res in C;destruct fr,b as [|[|b]];auto).
 replace (n+2*S K) with (S (S n)+2*K) by lia. destruct K as [|K].
 - rewrite Nat.add_0_r. apply reads_here. destruct D as [->|(-> & ->)];[|specialize (B eq_refl);lia].
   destruct fr;[exact M..|]. specialize (B eq_refl). destruct b as [|[|b]];[lia|lia|exact M].
 - replace (trainFront fr b) with (trainFront (markFront fr b) c) by (destruct D as [->|(-> & ->)];[destruct fr,b as [|[|b]]|];reflexivity).
   apply IH;[lia| |exact M]. destruct D as [->|(-> & ->)];[intros _;lia|discriminate].
Qed.
(* THE CONTACT with a frozen word, whatever its life leaves: the row gives the front, and every contact adds one to the common width. *)
Theorem contact_reads r X k n b s N obj beh T :
 frontAt r X k n b s -> 8<=N -> (Z.of_nat N+(if isV k then 0 else 29)<=(if isV k then 96 else 32)*X)%Z -> (k=KV -> b<>0) ->
 impact (gapOpened k b) obj beh N -> reads_to s (obj T) (beh T) (fun a=>exists c,frontAt r X (kind (contact k b)) (S n) c a).
Proof.
 intros F L U C Im. unfold frontAt in *.
 set (m:=frontDigits k n) in *.
 destruct (open_any r X _ _ _ _ ltac:(destruct (isV k);lia) F) as (I & -> & -> & Q & V & D).
 destruct (bres_spec I) as (_ & _ & B). refine (reads_step T _ (contact_raw k m I N _ _ Q L C ltac:(pose proof (need_range k (bres I));lia) ltac:(intros;lia) Im) _).
 eexists. replace (frontDigits (kind (contact k (bres I))) (S n)) with (size (contact k (bres I)) m)
   by (unfold m,size,frontDigits;clear;generalize (bres I) as b;intro b;rows k b;cbn [turn more kind];lia).
 refine (next_margin r X (contact k (bres I)) _ m I _ _ ltac:(lia) _ D eq_refl).
 clear - U L. generalize (bres I) as b. intro b. rows k b; try unfold pays, keep; cbn [half turn more plus kind isV] in *; rewrite ?p4_0, ?p4_1; lia.
Qed.
(* The end of a train acts on the front and adds its own width. *)
Definition frontBehind f j := match j,f with KV,_=>f | KE,KE | K1,KV=>K1 | KE,K1 | K1,KE=>KV | _,_=>KE end.
Definition endGrowth f j := match j,f with K1,_=>4 | KE,KE=>5 | _,_=>3 end.
Lemma end_row f j n g : f<>KV -> let f':=frontBehind f j in
 after (f,frontDigits f n,2) (endBy j) g=Some (f',frontDigits f' (n+endGrowth f j),residue false g).
Proof.
 intros N. destruct f;[| |contradiction];destruct j;cbn [endBy frontBehind endGrowth after reads kind restOf turn more];
   do 3 f_equal;unfold size,frontDigits;cbn [turn more];lia.
Qed.
(* A train including its last word. The last marker leaves residue two.
   We can change the margin there, before the gap g is used. *)
Theorem train_step r r' P Y fr n b s p j g T : let f:=trainFront fr b in
 1<=p<=S (S P) ->
 (fr=KV -> b<2 -> 2<=p) -> frontAt r (p4 P) fr n b s ->
 (forall a,frontAt r (p4 P) f (n+2*p) 2 a -> frontAt r' Y f (n+2*p) 2 a) ->
 (fee f (endBy j) 2<=Z.of_nat g<96*Y)%Z ->
 reads_to s (train (endBy j) p g T) T (frontAt r' Y (frontBehind f j) (n+2*p+endGrowth f j) (rN (N.of_nat g))).
Proof.
 intros f K B H Up G. refine (reads_bind (train_front r P _ p fr n b s K B H) _). intros a A.
 assert (F:f<>KV) by (unfold f;destruct fr,b as [|[|b]];discriminate).
 pose proof (read_margin r' Y _ _ 2 a (endBy j) (N.of_nat g) _ _ _ T ltac:(lia) (Up _ A)
   ltac:(rewrite nat_N_Z;lia) (end_row f j (n+2*p) (N.of_nat g) F)) as End. rewrite Nat2N.id in End.
 refine (reads_bind End _). intros d (c & M & ->). exact (reads_here d T _ M).
Qed.
(* THE WORD OF A STOPPED REGISTER of any kind j, for a register with a margin: the contact, the train that the word leaves, and its end word with g more blanks.
   The row of the contact and the row of the end word give everything. The reserve may be raised, and the scale changed, before the gap is read (Up). *)
Theorem read_left r r' P Y k j p n b s g T : let u:=train_size (gapOpened k b) p in let f:=kind (contact k b) in let v:=S n+2*u in
 1<=u<=P ->
 (4<=Z.of_nat g<=64*Y)%Z -> (k=KV -> b<>0) -> frontAt r (p4 P) k n b s ->
 (forall a,frontAt r (p4 P) f v 2 a -> frontAt r' Y f v 2 a) ->
 reads_to s (stop_tape (isV j) (kT j) (S p) ([S0]^^(N.to_nat (wakeNeed u p)+g) *> T)) T
   (frontAt r' Y (frontBehind f j) (v+endGrowth f j) (rN (N.of_nat g))).
Proof.
 intros u f v U G Acc M Up.
 pose proof (compare_p4 u P (proj2 U)). pose proof (six_LZ u) as Sc.
 assert (Rm:8<=6*Lp u) by (pose proof (Lp_ge u);lia).
 refine (reads_bind (contact_reads r _ k n b s _ _ _ T M Rm ltac:(destruct (isV k);lia) Acc (word_impact _ j p g _ (proj1 U) (fun _=>eq_refl))) _). intros a (c & Ma).
 assert (F:trainFront f c=f) by (unfold f;rows k b;reflexivity).
 pose proof (train_step r r' P Y f (S n) c a u j g T ltac:(lia)
   ltac:(unfold f;rows k b;discriminate) Ma) as Run. rewrite F in Run.
 exact (Run Up ltac:(pose proof (asks f (endBy j) 2 ltac:(lia));lia)).
Qed.
(* A frozen word of size p is read from any front in three steps: the contact, a row of the reading table, the train that it leaves, and the gap
   behind. The row gives everything: where it leaves the register, and how many cells it adds to the width. The last digit at the entry has to be one that
   the row accepts, and that at the exit is the one of the gap. The reserve may be raised, and the scale changed, before the gap is read (Up). *)
Definition leaveF k b := frontBehind (kind (contact k b)) KE.
Definition growF k b := match k,b with K1,_ | KV,(0|1) => 2 | _,_ => 3 end.
Theorem read_frozen r r' P Y k v b p s g T : let u:=train_size (gapOpened k b) p in let n:=wakeNeed u p in let f:=kind (contact k b) in let z:=S v+2*u in
 1<=u<=P -> (4<=Z.of_N (g-n)<=64*Y)%Z -> (k=KV -> b<>0) ->
 (forall a,frontAt r (p4 P) f z 2 a -> frontAt r' Y f z 2 a) ->
 frontAt r (p4 P) k v b s ->
 reads_to s (WOv (S p) *> [S0]^^(N.to_nat g) *> T) T (frontAt r' Y (leaveF k b) (v+2*(p+growF k b)) (rN (g-n))).
Proof.
 intros u n f z U Gp C Up H.
 pose proof (read_left r r' P Y k KE p v b s (N.to_nat (g-n)) T U ltac:(rewrite N_nat_Z;exact Gp) C H Up) as Read. fold u n f z in Read.
 replace (N.to_nat n+N.to_nat (g-n)) with (N.to_nat g) in Read by lia. rewrite N2Nat.id in Read.
 replace (v+2*(p+growF k b)) with (z+endGrowth f KE) by (clear - U;unfold z,f,u in *;rows k b;cbn [train_size kind endGrowth growF] in *;lia).
 cbn [isV kT] in Read. rewrite (stop_cells tE) in Read. exact Read.
Qed.

(** ** frozen_v_pure: Close behind a V register a frozen word is simply the rest of its own digits: one more row of the law of readings, as long as the word. *)
(* The cells of the word: its pairs, its letters and the terminal digit. *)
Definition fzcore p := 6*p + letters (topWord p 2) + 3.
(* The letters of the word behind the first digits, and the row that they are. *)
Definition rest p := pC :: pA :: topWord p 2.
Definition restRow p := Row K1 false (S (S p)) (Ew (rest p)).
Theorem joins p n v : 1 <= p -> (0 <= p4 (S (S p)) * v + Ew (rest p))%Z ->
  Step false KV (restRow p) 0 0 (stop_tape false t1 (S p)) (fun r => r) (S n) v (fzcore p + 15).
Proof.
  intros Hp V x (Hlo & L & I) HV. subst v. set (T := rest p) in *. destruct x as [B lo]. unfold val, dig, cfgD in *. cbn [isV bodyD tipD fst snd kT] in *.
  replace (B ++ [lo; 0]) with ((B ++ [lo]) ++ [0]) in * by (rewrite <- app_assoc; reflexivity). rewrite (rev_app_distr _ [0]) in I. destruct I as [_ I].
  assert (LT : length T = S (S p)) by (unfold T, rest; cbn [length]; rewrite top_len; reflexivity).
  destruct (as_digits T _ I) as [OK F].
  { unfold worth. rewrite LT, fourS. rewrite final_zero in V. lia. }
  exists (B ++ [lo] ++ dg T ++ [0], 0). unfold size, gives, Raw, val, dig. cbn [restRow turn more plus kind]. fold T.
  cbn [isV bodyD fst snd]. rewrite (app_assoc B [lo]).
  split; [split; [lia|split]|split].
  - rewrite !length_app, dg_len', LT in *. cbn [length] in *. lia.
  - exact OK.
  - rewrite F, final_zero. unfold worth. rewrite LT, fourS. lia.
  - apply (go_append _ _ _ _ _ ([0;1;0] ++ dg (topWord p 2) ++ [0]) _).
    { unfold dig. cbn [isV kind bodyD restRow fst snd]. rewrite <- !app_assoc. reflexivity. }
    { unfold fzcore. rewrite !length_app,!dsum_app,dg_sum,dg_len',top_len.
      cbn [length dsum tofs kind restRow]. lia. }
    intros l m r. rewrite stop_cells. unfold cfgD; cbn [isV bodyD tipD fst snd kT]; unfold cfgR, CHr. do 2 f_equal. rewrite (stopped_word p _ Hp). change (fzr false p) with (T0 :: enc (dg (topWord p 2) ++ [0])). unfold T, rest.
    assert (C : tc (tailOf lo) *> [S1]^^7 *> rs (T1 :: T0 :: enc (dg (topWord p 2) ++ [0])) ([S1] *> r) = rs (enc [lo; 0; 0])
      (rs (T1 :: T0 :: enc (dg (topWord p 2) ++ [0])) ([S1] *> r))) by (destruct lo as [|[|[|lo]]]; [reflexivity|reflexivity|reflexivity|lia]).
    change (tc t1 *> r) with ([S1] *> r). rewrite C.
    change (rs (T1 :: T0 :: enc (dg (topWord p 2) ++ [0])) ([S1] *> r)) with (rs (enc [1; 0]) (rs (enc (dg (topWord p 2) ++ [0])) ([S1] *> r))).
    cbn [dg pdig]. rewrite <- !app_assoc. cbn [app].
    change (2 :: B ++ lo :: 0 :: 0 :: 1 :: 0 :: dg (topWord p 2) ++ [0]) with ((2 :: B) ++ [lo; 0; 0] ++ [1; 0] ++ dg (topWord p 2) ++ [0]).
    rewrite !enc_app, !rs_app. reflexivity.
Qed.
(* A V register whose value is 0 modulo 4 reads the word like any other, at once, and keeps its margin over the gap behind it. *)
Theorem next_digits r X p m s g T : (1 <= X /\ Z.of_nat g <= 64*X)%Z -> 1 <= p -> margin r X KV m 0 s ->
  reads_to s (stop_tape false t1 (S p) ([S0]^^g *> T)) T (margin r X K1 (2 * S (S p) + m) (rN (N.of_nat g))).
Proof.
  intros (A & G) Hp F. destruct (open_any r X _ _ _ _ A F) as (I & -> & B0 & Q & (V0 & _) & D). clear F.
  symmetry in B0.
  assert (LT : length (rest p) = S (S p)) by (unfold rest; cbn [length]; rewrite top_len; reflexivity).
  destruct (Ew_range (rest p)) as [Lo Up]. destruct (Ew_mod4 (rest p)) as (e4 & E4). rewrite LT, fourS in Lo, Up.
  rewrite B0, Z.add_0_r in V0. set (u := p4 (S (S p))) in *.
  refine (reads_step T _ (_ : StepOKL _ (fun r => stop_tape false t1 (S p) ([S0]^^g *> r)) (fzcore p + 15 + g) (next (restRow p) (KV, m, I) (Z.of_nat g))) _).
  - pose proof (land false KV m I (restRow p) (fun r => stop_tape false t1 (S p) ([S0]^^g *> r)) (fun r => r) g (fzcore p+15) ltac:(discriminate)) as Run.
    cbv zeta in Run. rewrite B0, Z.add_0_r in Run. apply Run; [lia|].
    intros n _ _. exists 0. split.
    + assert (W : fzcore p <= 9*p+3) by (pose proof (cost_range 2 p); unfold fzcore, topCost in *; lia). pose proof (pow4_lin (S (S p))).
      unfold grows, weight, half. cbn [restRow kind turn plus more isV]. fold u. intros. nia.
    + split; [lia|]. split.
      * right. cbn [restRow turn more plus]. rewrite E4. lia.
      * rewrite Nat.sub_0_r. refine (step_rest _ _ _ _ _ _ _ _ _ _ g (joins p (S n) I Hp _)). fold u. pose proof (Z.mul_le_mono_nonneg_l _ _ u ltac:(lia) V0). lia.
  - apply (next_margin r X (restRow p) KV m I (Z.of_nat g) _ ltac:(lia)); try unfold pays, keep; cbn [restRow turn half more plus kind isV]; fold u; [ |exact D|].
    + pose proof (Z.mul_le_mono_nonneg_l _ _ u ltac:(lia) A). pose proof (Z.mul_le_mono_nonneg_r 1 u X ltac:(lia) ltac:(lia)). lia.
    + symmetry. pose proof (read_rest (restRow p) I (N.of_nat g) m ltac:(lia)) as R. rewrite nat_N_Z in R. apply R. cbn [restRow turn more plus]. rewrite B0. lia.
Qed.

(** ** rung_step: A short word in front of an older one, with too little room to wake: it loses sizes until it stops on a rung, and both words have one life. *)
(* When the short word p opens at size z, it stands on rung w if its gap g pays for its first round, and the value left there is one of a fresh register. *)
Definition rungValue z p w (g:N) := (Z.of_N (wakeNeed z p) - Z.of_N g - 2*aL w - 6)%Z.
Definition onRung z p w (g:N) : Prop :=
  2<=w<=z /\ (topCost 3 p <= topCost 2 p + Z.of_N g /\ -1 <= rungValue z p w g <= AP w)%Z.
(* ONE LIFE ON A RUNG. With too little room the short word loses sizes down to the rung q. As the fresh register of this size and the value I it wakes the
   older word, reads none of its train and freezes in front of it. So both words together have one life at this contact. It leaves a gap for each size from the
   top to the rung, the word on the rung, a gap G, which pays for the next wake of that word too, and the train of the older word. *)
Theorem rung_impact o p P1 q g1 g2 : let top:=train_size o p in let g:=N.to_nat (g2-wakeNeed P1 P1) in
  p<P1 -> (wakeNeed P1 P1<=g2)%N -> onRung top p q g1 -> exists z ms G,
  length ms=top-q /\ Forall (fun y=>8<=N.to_nat y<=18*Lp top+5) (z::ms) /\ (4*aL q-4<=Z.of_nat G-Z.of_N (wakeNeed q q)<=6*aL P1)%Z /\
  impact o (tapeOf [Word p g1;Word P1 g2]) (fun r=>trailR ms (WOv (S q) *> [S0]^^G *> train Short P1 g r)) (N.to_nat z).
Proof.
  intros top g Lt Gap ((Hq & Hp) & Space & B). set (I:=rungValue top p q g1) in *. pose proof (size_near o p : p-1<=top<=p) as Near. assert (HP:q<P1) by lia.
  assert (EI:(Z.of_nat (N.to_nat g1)-Z.of_N (wakeNeed top p)=-2*aL q-6-I)%Z) by (unfold I,rungValue;lia).
  assert (Eg:N.to_nat g2=N.to_nat (wakeNeed P1 P1)+g) by (unfold g;lia). clearbody I g. clear Gap.
  pose proof (L_A q) as Sq. pose proof (Lp_Z q) as P4. rewrite fourS in P4. pose proof (cost_range 3 q) as Bed.
  pose proof (Lp_mono (S q) P1 HP) as M. rewrite Lp_S in M. pose proof (room_next q q ltac:(lia)) as Next. unfold AP,bias in B.
  set (V:=(2*(6*aL q-I)-6*aL P1)%Z). set (G:=Z.to_nat (-endNeed 0 (S q) V)).
  assert (EG:(Z.of_nat G=6*aL P1-2*(6*aL q-I)-2-Tthr (S q))%Z) by (clear - M Next B Sq P4 Bed;unfold G,endNeed,V;lia).
  pose proof (wakes_frozen 1 q I P1 g (V+2) (le_n _) Hq ltac:(lia) (proj1 B) ltac:(pose proof (Lp_Z P1);unfold V;lia)) as Wake.
  replace (V+2-2)%Z with V in Wake by lia. change (1-1) with 0 in Wake. change (1+q) with (S q) in Wake.
  pose proof (own_life (Y:=train Short P1 g) 0 (Z.to_N (3*(6*aL q-I)+2)) Wake (Nat.le_0_l _) ltac:(lia)
    ltac:(unfold endNeed,V;lia) ltac:(unfold endGap,V;cbn [tofs];lia)) as Life.
  destruct (descends KE q (-2*aL q-6-I)%Z _ (Z.to_N (3*(6*aL q-I)+2)) _ (top-q) ltac:(lia) ltac:(lia) ltac:(lia) Life) as (z & ms & Len & F & Deep).
  replace (q+(top-q)) with top in * by lia. exists z,ms,G. split;[exact Len|]. split;[exact F|]. split;[clear - EG Next M B Sq P4 Bed;lia|].
  refine (stopped_impact o KE p (N.to_nat g1) _ (fun r=>WOv (S P1) *> [S0]^^(N.to_nat g2) *> r) _ _ ltac:(fold top;lia) _ ltac:(lia) _).
  - intro r. cbn [tapeOf fold_right objTape]. rewrite stop_cells. reflexivity.
  - fold top. rewrite EI,Eg.
    unfold leftBy in Deep. cbn [isV] in Deep. intros x H R l n r. destruct (Deep x H R l n r) as (y & Run & Y). rewrite stop_cells in Run. exact (ex_intro _ y (conj Run Y)).
Qed.

(** ** strip_search: A shorter child: the remaining price is multiplied by four at each marker, and the first negative one stops it. *)
Local Open Scope Z_scope.
Definition marginSize P := 5*Z.of_nat (2*P+1)+16.
(* The clock of a fall behind its first contact: t markers of the train are passed and n are left. Each contact multiplies the distance
   to a crossing by four, and each lost size takes 30 times its scale. *)
Definition offset P y := 15*(y+bias P)-128*p4 P.
Definition distance n T := 8*p4 n-15*T.
Definition clock p y (t n q:nat) T := let V:=distance n T in
 (t+n=p)%nat /\ 0<V /\ V=p4 (S t)*offset p y+40*p4 (S q).
(* THE LAST DIGITS of a price y at the size P keep it away from every border at which a register turns in another way. Integers only.
   With the floor f, fifteen times the quarter charge y+bias P is -B modulo 4^(f+3), for a small B. The floor is so high that 4 P^2 <= 4^f, and still
   below P/3. So y is odd, and everything that a fall asks of the size and of the last digits is read from this. *)
Definition floorOf P f := (N.to_nat 240<=P /\ 6<=f /\ 3*f+4<=P)%nat /\ 900*Z.of_nat P<=p4 f /\ 4*(Z.of_nat P*Z.of_nat P)<=p4 f.
Definition adicAt f P y := floorOf P f /\ exists B,let p:=Z.of_nat P in
 (p4 (f+3) | 15*(y+bias P)+B) /\ B mod 6=3 /\ 15*p-60<=B /\ B+30*p+60<=16*(p*p).
Lemma odd_digits f P y : adicAt f P y -> y mod 2=1.
Proof.
 intros (((R & _) & _) & B & (a & A) & B3 & _). rewrite p4plus in A. change (p4 3) with 64 in A.
 pose proof (bias_four P ltac:(lia)). lia.
Qed.
Lemma four_mod3 n : p4 n mod 3=1.
Proof. destruct n as [|n];[reflexivity|]. pose proof (Lp_Z n). lia. Qed.
(* Compare an exact multiple of 4^e with zero or one or two times 4^n. *)
Lemma apart e z R c : (p4 e | R) -> R<>0 -> R<>c*z -> c=1 \/ c=2 ->
 z=0 \/ (exists n,z=p4 n) -> R+p4 e<=c*z \/ (4-c)*p4 e<=4*(R-c*z) /\ (z=0 -> p4 e<=R).
Proof.
 intros Dr N0 N1 C Zp. assert (Far:forall x,(p4 e | x) -> x<>0 -> p4 e<=Z.abs x) by
   (intros x Dx Nx;apply Z.divide_pos_le;[lia|apply Z.divide_abs_r;exact Dx]).
 destruct Zp as [->|(n & ->)];[pose proof (Far _ Dr N0);destruct C as [-> | ->];lia|].
 pose proof (four_pos n). destruct (le_lt_dec e n) as [L|L].
 - pose proof (Far _ (Z.divide_sub_r _ _ _ Dr (Z.divide_mul_r _ c _ (p4_div e n L))) ltac:(lia)). destruct C as [-> | ->];lia.
 - pose proof (Far _ Dr N0). pose proof (compare_p4 (S n) e L) as M. rewrite fourS in M. destruct C as [-> | ->];lia.
Qed.
(* The toll tests r, the active register tests r+40 times its scale.
   A train still ahead shifts both tests by twice a power of four. *)
Theorem borders f R z : (p4 (f+3) | R) -> R<>0 -> R<>2*z ->
 z=0 \/ (exists n,z=p4 n) -> let r:=R-2*z in
 (r<= -64*p4 f \/ 32*p4 f<=r /\ (z=0 -> 64*p4 f<=r)) /\
 forall e q,(e<=f+1)%nat -> (e<=S q)%nat -> 0<r+40*p4 (S q) -> 6*p4 e<=r+40*p4 (S q).
Proof.
 intros D N0 N1 Zp r. unfold r. split.
 - pose proof (apart _ _ _ _ D N0 N1 (or_intror eq_refl) Zp) as A. rewrite p4plus in A. change (p4 3) with 64 in A. lia.
 - intros e q E Q Pos. set (a:=R+40*p4 (S q)).
   assert (Da:(p4 (e+2) | 2*a)).
   { unfold a. replace (2*(_+_)) with (2*R+5*p4 (S (S (S q)))) by (rewrite !fourS;lia).
     apply Z.divide_add_r;apply Z.divide_mul_r;[exact (Z.divide_trans _ _ _ (p4_div (e+2) (f+3) ltac:(lia)) D)|apply p4_div;lia]. }
   assert (Z4:0<=z /\ (4*z=0 \/ exists n,4*z=p4 n)).
   { destruct Zp as [->|(n & ->)];[lia|]. split;[pose proof (four_pos n);lia|right;exists (S n);rewrite fourS;lia]. }
   pose proof (apart _ (4*z) _ 1 Da ltac:(unfold a;lia) ltac:(unfold a;lia) (or_introl eq_refl) (proj2 Z4)) as G.
   unfold a in G. rewrite p4plus in G. change (p4 2) with 16 in G. lia.
Qed.
Section Price.
Variables (f P:nat) (y:Z).
Hypothesis Ad:adicAt f P y.
Local Notation X := (p4 P).
Lemma clear_of_zero t n q T : offset P y<=32*X -> (f+t<=q)%nat -> clock P y t n q T ->
 (T< -marginSize P /\ (4<= -T-8*aL q-6 \/ (f+t<q)%nat) \/ 0<T /\ (f+1<n)%nat) /\ T mod 4=0.
Proof.
 intros Top Q (J & Pos & E). unfold distance in Pos,E. split;[|rewrite (fourS t),(fourS q) in E;lia].
 destruct Ad as (((P5 & F6 & F3) & M & Sq) & B & Dv & Db & Bb).
 assert (Size:10*Z.of_nat P<=B<=4*p4 f) by lia.
 set (u:=S t) in *. set (R:=offset P y+B). assert (Dr:(p4 (f+u+3) | p4 u*R)).
 { replace (f+u+3)%nat with (u+(f+3))%nat by lia. rewrite p4plus. apply Z.mul_divide_mono_l.
   replace R with (15*(y+bias P)+B-128*X) by (unfold R,offset;ring). apply Z.divide_sub_r;[exact Dv|apply Z.divide_mul_r,p4_div;lia]. }
 assert (M3:(p4 u*R) mod 3=1).
 { rewrite Z.mul_mod,four_mod3 by lia. pose proof (four_mod3 P). replace (R mod 3) with 1 by (unfold R,offset;lia). reflexivity. }
 pose proof (four_mod3 (S n)). destruct (borders (f+u) _ (p4 (S n)) Dr ltac:(lia) ltac:(lia) (or_intror (ex_intro _ _ eq_refl))) as (Far & Pay).
 clear Dv Db Bb Sq Dr M3. set (r:=p4 u*R-2*p4 (S n)) in Far,Pay.
 assert (V:15*T=p4 u*B-(r+40*p4 (S q))) by (unfold r,R;rewrite Z.mul_add_distr_l,(fourS n);lia).
 pose proof (four_pos u). clear E.
 destruct (Z_lt_ge_dec 0 (r+40*p4 (S q))) as [L|L].
 2:{ right. split;[pose proof (Z.mul_le_mono_nonneg_r 1 (p4 u) B ltac:(lia) ltac:(lia));lia|].
   destruct (Nat.le_gt_cases u n);[lia|]. pose proof (compare_p4 (S n) u ltac:(lia)) as K.
   pose proof (Z.mul_le_mono_nonneg_l 3 B (p4 u) ltac:(lia) ltac:(lia)). rewrite fourS in K. lia. }
 assert (Hi:p4 u*B<=4*p4 (f+u)).
 { rewrite Nat.add_comm,p4plus. replace (4*(p4 u*p4 f)) with (p4 u*(4*p4 f)) by ring. apply Z.mul_le_mono_nonneg_l;lia. }
 pose proof (compare_p4 f (f+u) ltac:(lia)). left. split.
 - specialize (Pay (f+u)%nat q ltac:(lia) ltac:(lia) L). unfold marginSize. lia.
 - destruct Far as [Under|(Over & _)].
   + right. destruct (Nat.eq_dec (S q) (f+u)) as [Eq|Ne];[rewrite Eq in L|];lia.
   + left. pose proof (Lp_Z q). lia.
Qed.
End Price.
Lemma next_clock p y t n q T : clock p y t (S n) q T ->
 clock p y (S t) n (S q) (4*T-2*p4 (S n)).
Proof.
 intros (P & Pos & E). unfold clock,distance in *. rewrite (fourS n) in Pos,E |- *.
 rewrite (fourS (S t)),(fourS (S q)). repeat split;lia.
Qed.
(* The modulus disappears from the final value. The remaining height
   and the price determine both the value and the token. *)
(* Passing a marker preserves this balance. Dropping one spends its
   mark v. At a short stop the child adds its own value in place of v. *)
Definition balance n T v := v-T+2*aL n+6.
Definition shortToken n T := balance n T (shortE n T).
(* Only the remaining train and the distance to a crossing matter. *)
Theorem even_value n T : 15*shortE n T=32*p4 n*distance n T-76.
Proof. unfold shortE,distance. pose proof (fall_price n T). lia. Qed.
(* Two banks of q digits in the price cancel the head of the shorter register. *)
Lemma short_exit n q T : exitV n q (T+2*p4 (S q))=shortE n T.
Proof.
 unfold exitV. f_equal. lia.
Qed.
Definition shortCost q n T := shortE n T+Tthr (S (q+n+2))+2.
(* At the first negative price the remaining balance pays for the token. *)
Definition stripHalted f p q n T :=
 (f<n<=p /\ f+p<=q+n<=2*p)%nat /\ 6<=priceOf q T /\
 6<=balance n T 0<=64*p4 p /\ T mod 4=0.

(** ** fall_early_word: The word of a register that has fallen through a train of an early level, and the pass that it makes over the next marker. *)
Local Open Scope nat_scope.
(* A row stays on the left of the woken word. Its digits, count and
   width are those of the next KE register. *)
Definition wokenRow (q w : nat) (V B : Z) (st : list nat) : Prop := exists x n,
  st = stkL (rev (fst x)) ++ [0;n] /\ Z.of_nat (n+cellsD KE x+1) = B /\
  Raw KE (2*q+1+w) x /\ val KE x = V.
(* A register meets a frozen word. Stop after the first round, leaving
   the very same row as a contact that runs the whole life. *)
Theorem collision h q V p x G n : let s := atSize KE h q V in h <= 1 -> Rep s x G -> (-1 <= V)%Z -> 1 <= p ->
  {st | wokenRow (h + q) (1 - h) (2 * (Z.of_nat h + 1) * p4 (S q) - 4 - 2 * V) (Z.of_nat (n + clS s x + N.to_nat G + 7)) st /\ forall l r,
    cfgS s x l n ([S0]^^(N.to_nat G) *> WOv (S p) *> [S0]^^(debc p) *> r) -[tm]->+ launch p (ls l st) r}.
Proof.
  intros s H (Q & M & R & HV) A P. set (b:=bres V). set (a:=N.to_nat G-b).
  assert (Room:N.to_nat G=a+b /\ b<=3 /\ ((V+Z.of_nat b) mod 4=0)%Z) by (unfold a,b,bres;lia).
  destruct Room as (EG & B & E).
  set (u:=2*q+1+h-2). assert (L:S (S u)=2*q+1+h) by (unfold u;lia). rewrite <- L in R.
  destruct (eats (S u) a _ (proj2 (proj2 R)) (proj1 (proj2 R)) ltac:(unfold val in HV;lia) ltac:(unfold val in HV;lia))
    as (j & D & T & I & _ & F). unfold val in HV.
  destruct (at_stack KE u x j a D R T I ltac:(lia)) as (i & c & K & St & Cost & Run).
  set (y:=(rev K ++ wakeTip KE b c,0)). exists (stkL (rev (fst y)) ++ [0;3*i+n]). split.
  - destruct (wake_digits KE b u (2*fs D) eq_refl ltac:(lia) ltac:(lia) ltac:(cbn [need];lia)
      ltac:(discriminate) c K St) as (Price & RawY & Value). fold y in Price,RawY,Value.
    exists y, (3*i+n). split; [reflexivity|]. split.
    + specialize (Cost _ _ _ Price). change (clS s x) with (cellsD KE x). cbn [taken gapOpened contact kind] in Cost. lia.
    + unfold gives, size in *. cbn [contact turn kind more taken gapOpened plus] in RawY,Value.
      split; [replace (2*(h+q)+1+(1-h)) with (2*1+S (S u)-1) by lia; exact RawY|].
      rewrite L, pow_dig, p4_1 in Value by exact H. rewrite fourS. lia.
  - intros l r. rewrite EG. eapply progress_evstep_trans; [exact (Run b ltac:(lia) l n _)|].
    destruct (enter KE b c K l (3*i+n) eq_refl B (proj2 (proj2 (proj2 St)))) as (X & E0 & Open & _).
    rewrite (stopped_word p _ P), ls_append. eapply evstep_trans; [apply Open|]. rewrite E0 by discriminate.
    apply (first_round false tE p 0 (debc p) (or_introl eq_refl) (Nat.le_0_l _) P 0).
    change (3+0) with 3. rewrite Nat.add_0_r. pose proof (debc_gen p P). lia.
Qed.
(* A ROW IS A REGISTER. The head walks back over the digits, leaving all X blanks in the gap. *)
Theorem row_rep q w V B st X : 1 <= q -> w <= 1 -> wokenRow q w V B st -> 2 <= X ->
  comes (atSize KE w q (V - Z.of_nat X)%Z) (B - 1 + Z.of_nat X)%Z (fun l r => ready (ls l st) ([S0]^^X *> r)).
Proof.
  intros Q W (x & n & -> & Price & R & <-) HX. exists x,(N.of_nat X),n. split; [|split].
  - unfold atSize, Rep, val. split; [lia|]. split; [lia|]. split; [exact R|lia].
  - change (clS _ x) with (cellsD KE x). lia.
  - intros l r. rewrite Nat2N.id,ls_append. apply walk_digits.
Qed.
Local Open Scope N_scope.
(* THE STOP. A register that comes with the value Y to a frozen word leaves a row with this value.
   Its digits depend on nothing behind the word or on the left. *)
Theorem stops p {q Y B C} : (1 <= p)%nat -> comes (atSize KE 0%nat q Y) B C -> (0 <= Y)%Z ->
  exists st, wokenRow q 1 (2 * p4 (S q) - 4 - 2 * Y) (B + 7) st /\ forall l r,
    C l (WOv (S p) *> [S0]^^(debc p) *> r) -[tm]->+ launch p (ls l st) r.
Proof.
  intros P R HY. destruct R as (x & G & n & R & <- & Come).
  destruct (collision 0%nat q Y p x G n (Nat.le_0_l _) R ltac:(lia) P) as (st & Rw & Go). exists st. split.
  - match type of Rw with wokenRow _ _ _ ?b _ => replace (Z.of_nat (n + clS (atSize KE 0%nat q Y) x + N.to_nat G) + 7)%Z with b by lia end. exact Rw.
  - intros l r. exact (evstep_progress_trans _ _ _ _ (Come l _) (Go l r)).
Qed.

(** ** list_read: A register walks over the list of gaps of a level and leaves one word at each gap; the words fall into pairs. *)
Local Open Scope Z_scope.
(* THE GAPS OF THE LIST. Gap i is linear in the price of visit i of the counter, in the unit P = 4 ^ p of the level.
   The price stands first, so that conversion stops at its index and does not start to compute P. *)
Definition GK (ka i : nat) : Z := let P := p4 (lp (ka-2)) in let a := aL (ka-2) in
  visitY (ka-2) i * (1920*P + 12) - (30720*a + 10016) * P - 596*a - 196.
Section Kappa.
Variable ka : nat.
Local Notation a := (aL (ka-2)).
Local Notation P := (p4 (lp (ka-2))).
(* Each gap is 16 times the one before and dK more. *)
Lemma GK_S i : GK ka (S i) = 16 * GK ka i + dK ka.
Proof. unfold GK,dK. rewrite visitY_S. ring. Qed.
Theorem GK_form i : 15 * GK ka i + dK ka = (160 * P + 1) * (12 * growth (ka-2) i).
Proof. replace (growth (ka-2) i) with (15 * visitY (ka-2) i - 240*a - 78) by (pose proof (visitY_15 (ka-2) i);lia). unfold GK,dK. ring. Qed.
(* The two sizes of a pair in this unit. *)
Lemma pair_scale : p4 (S (P0K ka)) = 256 * (P * P) /\ p4 (PK ka) = 65536 * (P * P * P * P).
Proof.
  unfold PK. replace (S (P0K ka)) with (4 + (lp (ka-2) + lp (ka-2)))%nat by (unfold P0K; lia).
  replace (2 * P0K ka + 2)%nat with (8 + (lp (ka-2) + lp (ka-2) + (lp (ka-2) + lp (ka-2))))%nat by (unfold P0K; lia).
  rewrite !p4plus. change (p4 4) with 256. change (p4 8) with 65536. split; ring.
Qed.
Lemma GK_low i : 0 < 8000 * P <= GK ka i.
Proof.
  pose proof (unit_big (ka-2)). pose proof (lev_am (ka-2)). pose proof (Z.mul_le_mono_nonneg_l _ _ (1920*P+12) ltac:(lia) (visitY_pos (ka-2) i)) as Y.
  unfold startY in Y. pose proof (Z.mul_nonneg_nonneg a P ltac:(lia) ltac:(lia)). unfold GK. lia.
Qed.
End Kappa.
(* THE ROOM OF A GAP. A gap that is d places before one that fits is smaller by 16 ^ d. *)
Theorem GK_room ka i d : (i + d <= listEnd ka)%nat -> 16 ^ Z.of_nat d * GK ka i <= p4 (S (P0K ka)).
Proof.
  intro F. set (m:=(ka-2)%nat). set (P:=p4 (lp m)). pose proof (GK_form ka i) as G. rewrite (proj1 (pair_scale ka)). fold m P in G|-*.
  pose proof (visit_scale ka (i+d) F) as S. fold m P in S.
  replace (growth m (i+d)) with (16^Z.of_nat d*growth m i) in S by (unfold growth; rewrite Nat2Z.inj_add,Z.pow_add_r by lia; ring).
  pose proof (unit_big m) as Big. pose proof (lev_am m). fold P in Big. pose proof (Z.mul_le_mono_nonneg_l _ _ (160*P+1) ltac:(lia) S).
  pose proof (Z.mul_le_mono_nonneg_r 1 P P ltac:(lia) ltac:(lia)).
  assert (0 <= 16^Z.of_nat d*dK ka) by (apply Z.mul_nonneg_nonneg; unfold dK; fold m; lia).
  apply (f_equal (Z.mul (16^Z.of_nat d))) in G. lia.
Qed.
(* So every gap of the list fits below the next scale of the pair. *)
Lemma GK_cap ka i : (i <= listEnd ka)%nat -> GK ka i <= p4 (S (P0K ka)).
Proof. intro F. pose proof (GK_room ka i 0 ltac:(lia)) as R. change (16 ^ Z.of_nat 0) with 1 in R. lia. Qed.
(* The value that the woken register of the gap i has with the cells it takes. *)
Definition strength ka i : Z := 2 * GK ka i + 6 * Z.of_nat (P0K ka) + 18.
(* THE BLOCK that the register leaves for the gap i: its value, its width, and the way it is made. Its digits are never read. *)
Definition list_pushed ka i st : Prop := let P := P0K ka in wokenRow (S P) 0 (strength ka i) (GK ka i + 7 * Z.of_nat P + 21) st /\
  forall l r, launch P l ([S0]^^(Z.to_nat (GK ka i)) *> WOv (S P) *> [S0]^^(debc P) *> r) -[tm]->+
    launch P (ls l st) r.
Theorem list_block ka i : {st | (i <= listEnd ka)%nat -> list_pushed ka i st}.
Proof.
  destruct (le_dec i (listEnd ka)) as [F|N]; [|exists (nil (A := nat)); intro F; destruct (N F)].
  set (P := P0K ka). pose proof (GK_low ka i) as Low.
  assert (P1 : (1 <= P)%nat) by (unfold P, P0K; lia).
  destruct (P0K_words ka) as (_ & _ & K3). fold P in K3.
  pose proof (GK_cap ka i F) as Top. fold P in Top. pose proof (pow4_lin P). pose proof (Lp_Z P) as L3. pose proof (Lp_ge P).
  destruct (top_rep KE P 3 (6*aL P-topCost 3 P-GK ka i) (Z.to_nat (GK ka i)) P1
    ltac:(lia) ltac:(lia)) as (x & Rx & At & Cx).
  cbn [tofs] in Cx.
  destruct (collision 1%nat P _ P x _ 2 (le_n 1) Rx ltac:(lia) P1) as (st & R & Run). exists st. intros _. unfold list_pushed. fold P. split.
  - match type of R with wokenRow _ _ ?v ?b _ => replace (strength ka i) with v by (unfold strength; fold P; lia); replace (GK ka i + 7 * Z.of_nat P + 21) with b by (cbn [length]; lia) end. exact R.
  - intros l r. specialize (Run l r). rewrite At, Nat2N.id in Run. exact Run.
Qed.
Definition chk ka i : list nat := proj1_sig (list_block ka i).
Definition list_push ka i : (i <= listEnd ka)%nat -> list_pushed ka i (chk ka i) := proj2_sig (list_block ka i).
(* In front of a wide gap a block is a register again. *)
Theorem list_wake ka i g l R : (i <= listEnd ka)%nat -> 4 <= Z.of_N g ->
  leaves (PbK ka) (strength ka i - 4) (3 * GK ka i + 9 * Z.of_nat (P0K ka) + 29) g l R (ready (ls l (chk ka i)) ([S0]^^(N.to_nat g) *> R)).
Proof.
  intros F Hg. destruct (list_push ka i F) as (H & _).
  destruct (comes_holds l R (row_rep (PbK ka) 0 _ _ _ (N.to_nat g) ltac:(unfold PbK; lia) (Nat.le_0_l _) H ltac:(lia))) as (c & M & Run & E & Hold).
  exists c, M. split; [exact Run|]. replace (strength ka i - 4 + 4 - Z.of_N g) with (strength ka i - Z.of_nat (N.to_nat g)) by lia.
  split; [exact Hold|]. unfold PbK, strength in *; lia.
Qed.
(* So it ends there like every register (gap_end), and what it leaves depends only on the gap that made it. *)
Theorem list_ends ka i g : (i <= listEnd ka)%nat -> forall l r, let P := P0K ka in let G := Z.to_nat (GK ka i) in
  ready (ls l (chk ka i)) ([S0]^^(2 * G + 9 * P + 25 + g) *> r) -[tm]->+ ready l ([S0]^^(3 * G + 9 * P + 29) *> WOv (S P) *> [S0]^^g *> r).
Proof.
  intros F l r P G. pose proof (GK_low ka i) as Low. assert (EG : Z.of_nat G = GK ka i) by (unfold G; lia). clearbody G.
  destruct (list_wake ka i (N.of_nat (2 * G + 9 * P + 25 + g)) l r F ltac:(lia)) as (c & B & Run & Hold & Cells). rewrite Nat2N.id in Run.
  destruct (P0K_words ka) as (K1 & _). change (PbK ka) with (S P) in Hold, Cells. fold P in K1.
  match type of Hold with holding (atSize _ _ _ ?v) _ _ _ _ => assert (Need : endNeed 0 (S P) v = - Z.of_nat g)
    by (unfold endNeed, Tthr, strength; fold P; rewrite K1; lia) end.
  destruct (gap_end l 0 r Hold (Nat.le_0_l _) ltac:(lia) ltac:(rewrite Need; lia)) as (y & Y & End).
  rewrite Need in End. unfold strength, endGap in *. fold P in Y, Cells. cbn [tofs] in Y. replace y with (3 * G + 9 * P + 29)%nat in End by lia.
  replace (Z.to_nat (Z.of_nat 0 - - Z.of_nat g)) with g in End by lia. unfold leftBy in End. cbn [isV kT] in End. rewrite stop_cells in End.
  exact (evstep_progress_trans _ _ _ _ Run End).
Qed.
Local Open Scope nat_scope.
(* The r blocks from the index a on, left of l, and all blocks from a to the end of the list. *)
Definition residual ka a r l := fold_right (fun i L => ls L (chk ka i)) l (seq a r).
Definition leftFrom ka a l := residual ka a (S (listEnd ka)-a) l.
Lemma residual_app ka a p q l : residual ka a (p + q) l = residual ka a p (residual ka (a + p) q l).
Proof. unfold residual. rewrite seq_app, fold_right_app. reflexivity. Qed.
(* The words of stopped registers, c blanks behind each, with the gaps gs in front of them. *)
Fixpoint memR (P c : nat) (gs : list nat) (R : side) : side :=
  match gs with [] => R | g :: gs' => [S0]^^g *> WOv (S P) *> [S0]^^c *> memR P c gs' R end.
(* The register writes one block for every gap of the list. *)
Theorem visit_loop ka a j : a+j <= S (listEnd ka) -> forall l R, let P := P0K ka in
  launch P l (memR P 4 (map (fun i => Z.to_nat (GK ka i)) (rev (seq a j))) R) -[tm]->*
  launch P (residual ka a j l) R.
Proof.
  induction j as [|j IH]; intros A l R P; [apply evstep_refl|].
  rewrite seq_S, rev_app_distr. cbn [rev app map memR]. replace (S j) with (j + 1) by lia. rewrite residual_app.
  destruct (list_push ka (a + j) ltac:(lia)) as (_ & Go). fold P in Go.
  pose proof (debc_K ka) as D4. fold P in D4. rewrite D4 in Go.
  set (Rest := memR P 4 _ R). specialize (Go l Rest).
  eapply evstep_trans; [exact (progress_evstep _ _ _ Go)|exact (IH ltac:(lia) _ R)].
Qed.
Lemma left_end ka a n l : a+n=S (listEnd ka) -> leftFrom ka a l=residual ka a n l.
Proof. intro E. unfold leftFrom. f_equal. lia. Qed.
(* Every visit takes two blocks. *)
Lemma left_pair ka i l : S i<=listEnd ka -> leftFrom ka i l=residual ka i 2 (leftFrom ka (i+2) l).
Proof. intro F. unfold leftFrom. rewrite <-residual_app. f_equal. lia. Qed.
Local Open Scope Z_scope.
Lemma FF_pair ka : FF (P0K ka) = 4 * p4 (S (P0K ka)).
Proof. unfold FF. rewrite Nat.add_comm. exact (fourS _). Qed.

(** * 3. Rows *)
(* Gaps between markers store numbers. A visit rewrites them by one linear rule, and every fourth visit sends a register on to the next row. When a number has
   grown too large the row makes at most one visit of a new form; after that it only takes registers in, until a large one reads it for good. *)

(** ** mass_growth: The mass (l-1)x+k of a price x, and the growth of the factor l from one row to the next. *)
Definition vL (lam kap r : Z) : Z := (lam - 1) * r + kap.
Definition muL (lam : Z) : Z := 4 * lam - 3.
Definition lamNext (lam : Z) : Z := (lam * muL lam) ^ 2.
Lemma lamNext_ge lam : 50 <= lam -> 50 <= lamNext lam.
Proof. intro H. unfold lamNext, muL. nia. Qed.
(* A row of growth l and shift k. A visit takes the price r to scG r, or one marker further to reG r.
   Its mass vL l k r is multiplied by l or by muL l. *)
Definition reG (l k r : Z) : Z := muL l * r + 4 * k.
Definition scG (l k r : Z) : Z := l * r + k.
Lemma vL_reG l k r : vL l k (reG l k r) = muL l * vL l k r.
Proof. unfold vL, reG, muL. ring. Qed.
Lemma vL_scG l k r : vL l k (scG l k r) = l * vL l k r.
Proof. unfold vL, scG. ring. Qed.
Definition spread l := (4*l+1)*(l*muL l+1).
Lemma spread_split l : lamNext l-1=(l-1)*spread l.
Proof. unfold lamNext,spread,muL. ring. Qed.
Lemma iter_mass l k f m : (forall x,vL l k (f x)=m*vL l k x) -> forall n x,vL l k (Nat.iter n f x)=m^Z.of_nat n*vL l k x.
Proof.
 intros F n x. induction n as [|n IH];[symmetry;apply Z.mul_1_l|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-Z.mul_assoc,<-IH by lia. apply F.
Qed.
Definition gainAt l u j := muL l^Z.of_nat j*l^Z.of_nat (u-j).
(* In powers of four: if l is at most 4^e, a visit costs e of them, and every marker passed costs one more. *)
Lemma gain_cap l e u j : 1<=l<=p4 e -> (j<=u)%nat -> 0<=gainAt l u j<=p4 (e*u+j).
Proof.
 intros L J. unfold gainAt. replace (e*u+j)%nat with (S e*j+e*(u-j))%nat by nia.
 rewrite p4plus,!p4_eq,!Nat2Z.inj_mul,!Z.pow_mul_r,<-!p4_eq,fourS by lia.
 split;[apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold muL;lia|].
 apply Z.mul_le_mono_nonneg;try apply Z.pow_nonneg;try apply Z.pow_le_mono_l;unfold muL;lia.
Qed.
Lemma next_cap l e : 1<=l<=p4 e -> lamNext l<=p4 (4*e+2).
Proof.
 intro L. unfold lamNext,muL. replace (4*e+2)%nat with ((e+S e)+(e+S e))%nat by lia. rewrite (p4plus (e+S e)),(p4plus e),fourS.
 rewrite Z.pow_2_r. apply Z.mul_le_mono_nonneg;try apply Z.mul_le_mono_nonneg;nia.
Qed.

(** ** token_formula: The token that a visit gives to its child, as a formula in the index of the pair and the index of the visit. *)
(* The value of the child that the pair i starts, and what the two blocks and the parent of the child take of the gap. *)
Definition price_at ka i :=
  29 * GK ka i + 2 * dK ka - 3 * pK ka - 11.
Definition room_at ka i :=
  2 * GK ka i + 9 * pK ka + 25 + parentFee (P0K ka).
Definition tok1 (ka i : nat) := childToken (P0K ka) (3 * (16 * GK ka i + dK ka) + 9 * pK ka + 29) (price_at ka i).
(* What a pair costs: this, and the price of the child. *)
Definition pairCost ka i := room_at ka i + childPrice (P0K ka) (price_at ka i).
Lemma pair_fee_val ka : parentFee (P0K ka) = 8 * aL (P0K ka) + 3 * pK ka + 21.
Proof.
  destruct (P0K_words ka) as (_ & C & _). pose proof (bias_PK ka) as D. unfold parentFee, priceOf. fold (PK ka).
  rewrite wake_sum, C by lia. unfold PK in *. lia.
Qed.
(* The outgoing token pays it back, with the two gaps and five extra blanks. *)
Lemma pair_bill ka i : tok1 ka i = pairCost ka i + GK ka i + GK ka (S i) + 5.
Proof.
  unfold pairCost,tok1,childToken,room_at. rewrite GK_S,pair_fee_val,Lp_S.
  unfold price_at at 2. lia.
Qed.
(* THE PRICE OF A PAIR. The pair i pays its first child from the first
   token of the pair before it. *)
Definition firstK ka i := tok1 ka (i-2) - pairCost ka i.
(* The two child values differ by 29 times the distance between the gaps.
   Since GK(i+2)-GK(i)=17(15GK(i)+d), this gives the factor 493. *)
Lemma first_mass k i : (2<=i)%nat -> vL 256 (crK k) (firstK k i) =
  17*493*(15*GK k (i-2)+dK k)*(30*FF (P0K k)-1).
Proof.
  intro H. replace i with (i-2+2)%nat at 1 by lia. set (n:=(i-2)%nat).
  unfold firstK. pose proof (pair_bill k (n+2)) as Bill. replace (pairCost k (n+2)) with (tok1 k (n+2)-GK k (n+2)-GK k (S (n+2))-5) by lia. clear Bill.
  unfold tok1,childToken. rewrite Nat.add_sub,(child_shift _ (price_at k n) (price_at k (n+2))).
  unfold vL,crK,price_at. rewrite (Nat.add_comm n 2). cbn [Nat.add]. rewrite !GK_S. unfold dK. lia.
Qed.
Lemma firstK_next k i : (2<=i)%nat -> firstK k (i+2)=scG 256 (crK k) (firstK k i).
Proof.
  intro E. pose proof (first_mass k i E) as L. pose proof (first_mass k (i+2) ltac:(lia)) as R.
  replace (i+2-2)%nat with (S (S (i-2))) in R by lia.
  rewrite !GK_S in R. unfold vL,scG in *. lia.
Qed.
(* Relative to growth by 1024, eight steps cost at most one bit and
   up to seven more cost less than a fifth. *)
Lemma step_cost t : 0<=t -> 4*2^(10*t-t/8)<=5*1021^t.
Proof.
  intro T. set (q:=t/8). set (r:=t mod 8). assert (R:0<=r<8 /\ 0<=q /\ t=8*q+r) by (unfold q,r;lia). clearbody q r.
  destruct R as (R & Q & ->). replace (10*(8*q+r)-q) with (79*q+10*r) by lia. rewrite !Z.pow_add_r,!Z.pow_mul_r by lia.
  assert (Block:(2^79)^q<=(1021^8)^q) by (apply Z.pow_le_mono_l;lia).
  assert (Rest:0<=4*(2^10)^r<=5*1021^r).
  { assert (E:r=0\/r=1\/r=2\/r=3\/r=4\/r=5\/r=6\/r=7) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];split;apply Z.leb_le;reflexivity. }
  pose proof (Z.mul_le_mono_nonneg _ _ _ _ (Z.pow_nonneg (2^79) q ltac:(lia)) Block (proj1 Rest) (proj2 Rest)). lia.
Qed.
(* So visits by 16 and 256 and contacts by 1021, from a start at 4^k, are a power of two up to this loss. *)
Lemma growth_bits k i d t : 0<=k -> 0<=i -> 0<=d -> 0<=t -> let w:=16^i*(256^d*1021^t) in let n:=2*k+19+4*i+8*d+10*t in
 0<w /\ 2^19*4^k*w<=2^n /\ 4*2^(n-t/8)<=5*(2^19*4^k*w).
Proof.
  intros K I D T w n. pose proof (step_cost t T) as Cost. assert (Z:0<=t/8<=t) by lia. unfold n. set (z:=t/8) in *. clearbody z. clear n.
  set (e:=2*k+19+4*i+8*d). assert (E:0<=e) by (unfold e;lia).
  assert (S:2^19*4^k*w=2^e*1021^t).
  { unfold w,e. replace (4^k) with ((2^2)^k) by reflexivity. replace (16^i) with ((2^4)^i) by reflexivity. replace (256^d) with ((2^8)^d) by reflexivity.
    rewrite <-!Z.pow_mul_r,!Z.pow_add_r by lia. ring. }
  rewrite S. clear S. split;[unfold w;repeat apply Z.mul_pos_pos;apply Z.pow_pos_nonneg;lia|]. clearbody e. clear - E T Z Cost.
  pose proof (Z.pow_nonneg 2 e ltac:(lia)) as P. rewrite <-Z.add_sub_assoc,(Z.pow_add_r 2 e (10*t)),(Z.pow_add_r 2 e (10*t-z)) by lia. split.
  - rewrite Z.pow_mul_r by lia. apply Z.mul_le_mono_nonneg_l;[exact P|apply Z.pow_le_mono_l;lia].
  - rewrite !(Z.mul_comm _ (2^e*_)),<-!Z.mul_assoc,(Z.mul_comm _ 4),(Z.mul_comm _ 5). exact (Z.mul_le_mono_nonneg_l _ _ _ P Cost).
Qed.

(** ** row_table: The table of a level: size, factor and offset of every row. *)
(* In units of a quarter charge, the constant of a transfer is 5-64X. *)
Definition linkOffset P := 5-64*p4 P+10*bias P-bias (Pnx P).
(* The shift of the row above. *)
Definition kapLv l k P := spread l*((l-1)*(-linkOffset P)+10*k).
(* Each visit has a size, a factor and an offset. The trail at position
   zero supplies the root, and every further call uses the same transfer. *)
Record ldat : Type := Entry { dP:nat; dlam:Z; dkap:Z }.
Definition nextRow d := Entry (Pnx (dP d)) (lamNext (dlam d)) (kapLv (dlam d) (dkap d) (dP d)).
Fixpoint levelRow k i := match i with O=>Entry (PK k) 256 (crK k) | S j=>nextRow (levelRow k j) end.
Lemma row_size k i : dP (levelRow k i)=PL k i.
Proof. induction i;[reflexivity|cbn [levelRow nextRow dP PL];rewrite IHi;reflexivity]. Qed.
(* Correct the charge divided by four. The terms in the size cancel
   from this recurrence when the next row has size 4P+8. *)
Definition correction k i := Nat.iter i (fun b=>10*b-75) (3840*aL (k-2)+1353).
Theorem res_tower k i h : (2*h<=P0K k)%nat ->
 let d:=levelRow k i in let B:=correction k i in let p:=Z.of_nat (PL k i) in
 B mod 6=3 /\ (15*p-60<=B /\ B+30*p+60<=16*(p*p)) /\
 (p4 h | 15*dkap d-(dlam d-1)*(B+15*bias (PL k i))).
Proof.
 intro H. induction i as [|i IH];cbv zeta.
 - pose proof (pK_l k). pose proof (lev_am (k-2)).
   change (correction k 0) with (3840*aL (k-2)+1353). cbn [levelRow dkap dlam PL]. rewrite (bias_PK k). unfold PK. split;[lia|]. split.
   + nia.
   + replace (15*crK k-(256-1)*_) with ((255*240)*p4 (S (lp (k-2)))) by (rewrite fourS;unfold crK,dK;lia).
     apply Z.divide_mul_r,p4_div. unfold P0K in H. lia.
 - cbv zeta in IH. set (d:=levelRow k i) in *. set (B:=correction k i) in *.
   change (levelRow k (S i)) with (nextRow d). pose proof (row_size k i) as P. fold d in P.
   assert (Height:(PK k<=PL k i)%nat) by (clear;induction i;cbn [PL];unfold Pnx;lia).
   destruct IH as (Mod & Size & Div). change (correction k (S i)) with (10*B-75). cbn [PL dlam dkap nextRow]. split;[lia|]. split.
   + pose proof (PK_large k). unfold Pnx. lia.
   + rewrite P,spread_split. unfold kapLv,linkOffset.
     replace (15*_-_*_) with
       (10*spread (dlam d)*(15*dkap d-(dlam d-1)*(B+15*bias (PL k i)))+960*spread (dlam d)*(dlam d-1)*p4 (PL k i)) by ring.
     apply Z.divide_add_r;apply Z.divide_mul_r;[exact Div|apply p4_div;unfold PK in Height;lia].
Qed.
(* What every row satisfies: its size is at least 240, its factor is even and at least 50, and its offset is odd and not negative. *)
Definition LvD d := (N.to_nat 240<=dP d)%nat /\ 50<=dlam d /\ 0<=dkap d /\ dlam d mod 2=0 /\ dkap d mod 2=1.

(** ** row_target: The powers of four in the factor of a row: after t visits row i has gained at least 4*2^i*t of them. *)
Definition speed i := (4*2^i)%nat.
Lemma scale_age k i t h :
 (h<=speed i*t)%nat -> (p4 h | dlam (levelRow k i)^Z.of_nat t).
Proof.
 revert t. induction i as [|i IH];intros t H.
 - change (p4 h | p4 4^Z.of_nat t). rewrite !p4_eq,<-Z.pow_mul_r by lia.
   apply pow_divide. change (speed 0) with 4%nat in H. lia.
 - cbn [levelRow dlam nextRow]. unfold lamNext. rewrite <-Z.pow_mul_r,Z.pow_mul_l by lia.
   apply Z.divide_mul_l. replace (2*Z.of_nat t) with (Z.of_nat (2*t)) by lia.
   apply IH. unfold speed in *. rewrite Nat.pow_succ_r in H by lia. nia.
Qed.

(** ** row_ledger: The markers on the tape of a row after each visit, as a list that every visit rewrites. *)
(* The marker j of the row d at the date Q, if the row starts with the price r: it aged Q-j times and was then passed j times. *)
Definition valueAt d r Q j := Nat.iter j (reG (dlam d) (dkap d)) (Nat.iter (Q-j) (scG (dlam d) (dkap d)) r).
(* The first m markers as the visit before the date Q wrote them. *)
Definition saved d r Q m := map (valueAt d r (pred Q)) (seq 0 m).
Definition capital d r := vL (dlam d) (dkap d) r.
Lemma aged_mark d r v i : (i<=v)%nat -> valueAt d r (S v) i=dlam d*valueAt d r v i+dkap d.
Proof.
 intro J. unfold valueAt. rewrite Nat.sub_succ_l by exact J. symmetry.
 apply (Nat.iter_swap_gen _ _ (scG (dlam d) (dkap d))). intro x. unfold scG,reG,muL. ring.
Qed.
Lemma advance_marker d r u j : (j<u)%nat -> valueAt d r u (S j)=4*valueAt d r u j-3*valueAt d r (pred u) j.
Proof.
 intro J. destruct u as [|q];[lia|]. change (valueAt d r (S q) (S j)) with (reG (dlam d) (dkap d) (valueAt d r q j)).
 rewrite aged_mark by lia. cbn [pred]. unfold reG,muL. ring.
Qed.

(** ** visit_slot: One visit of a row: what it asks of the prices, the slot that it leaves, and the balance for the child. *)
(* The gap belongs either to a single marker or to a whole train. A saved word may follow either. *)
Inductive front := WithTrain (g:N) | Bare (g:N).
Definition slot := (front*option N)%type.
Definition phaseR (v:slot) : nat :=
 match v with (Bare _,None)=>0 | (WithTrain _,None)=>1 | (Bare _,Some _)=>2 | (WithTrain _,Some _)=>3 end.
(* A pair, a visit and a child each leave at least the four blanks
   needed by a merge. The fee g is within 64 scales of its gap G. *)
Definition placed P G g := Z.max 4 (Z.of_N G-64*p4 P)<=Z.of_N g<=Z.of_N G.
(* Every train of width P starts with the same gap. Only its fee needs recording. *)
Definition sixGap P := (6*LpN P)%N.
Definition slotHead P (v:slot) := match fst v with Bare g=>g | WithTrain _=>sixGap P end.
Definition slotTail P (v:slot) := let l:=older P (snd v) in match fst v with Bare _=>l | WithTrain y=>Trn P y::l end.
Definition slotList P v := gapMark (slotHead P v)::slotTail P v.

(** ** visit_step: What one visit does to the slot of a row, and the mass that it sends on to the next row. *)
(* The slot after any visit, from the price x alone. A bare gap is crossed and
   holds a fee. A fee without a word is merged into a word. A fee
   with a word pays for the call above, and one gap comes back. *)
Definition nextSlot P x (v:slot) : slot :=
 match v with
 | (Bare G,b)=>(WithTrain (hold P G x),b)
 | (WithTrain g,None)=>(Bare (middleFee P x),Some (wordGap P g x))
 | (WithTrain g,Some _)=>(Bare (returnGap P x g),None)
 end.
(* A bare gap takes one more marker; a fee gives one up. *)
Definition added (v:slot) : nat := match fst v with Bare _=>1 | WithTrain _=>0 end.
(* Saving a word needs 3000*16^P blanks. A fee in front of a saved word comes from a merge and has 256*16^P. *)
Definition slotFloor P (b:option N) := match b with None=>3000*(p4 P*p4 P) | Some _=>256*(p4 P*p4 P)+p4 P end.
Definition roomy P (v:slot) := match v with
 | (Bare G,b)=>slotFloor P b+64*p4 P<=Z.of_N G | (WithTrain g,b)=>slotFloor P b<=Z.of_N g end.
(* The two bounds of the child law on the value that the price x and the gap g leave for the child. *)
Definition slotReady P x g :=
 let y:=hitValue P x (Z.of_N g) in -1<=y /\ 15*y<44*p4 (PEof P).
Local Open Scope nat_scope.
Local Open Scope Z_scope.
(* The same adjustment occurs at growth l and at growth l*mu. *)
Definition adjusted (w a:Z) := w*(a-1)-1.
Lemma adjustment w a : 0<=w -> 2<=a -> w-1<=adjusted w a<=w*a.
Proof. unfold adjusted. intros. nia. Qed.
Definition pairGain (l X:Z) := spread l*adjusted (128*X) l*adjusted (2048*X^2) (l*muL l).
(* The multiplier of the mass sent at each call. Beyond the next factor it costs at most
   the sixth power of the parent's factor and 3P+13 powers of four. *)
Definition factor P l := spread l*(muL l*pairGain l (p4 P)).
Lemma factor_size P l : 2<=l ->
 384*p4 P*l<=muL l*pairGain l (p4 P) /\ factor P l<=lamNext l*p4 (3*P+13)*l^6.
Proof.
 intro L. unfold factor,pairGain,lamNext. replace (3*P+13)%nat with (P+(P+(P+13)))%nat by lia. rewrite !p4plus. set (X:=p4 P).
 assert (H:1<=X) by (pose proof (four_pos P);unfold X;lia).
 assert (S:1<=spread l<=16*l^3) by (unfold spread,muL;nia).
 assert (M:l<=muL l) by (unfold muL;lia).
 pose proof (adjustment (128*X) l ltac:(lia) L) as A. pose proof (adjustment (2048*X^2) (l*muL l) ltac:(nia) ltac:(nia)) as B.
 replace ((l*muL l)^2*(X*(X*(X*p4 13)))*l^6) with (16*l^3*(muL l*(16*l^3*(128*X*l)*(2048*X^2*(l*muL l))))) by (change (p4 13) with (2^26);ring).
 split.
 - replace (384*X*l) with (l*(1*X*384)) by ring.
   repeat first [lia|apply Z.mul_le_mono_nonneg].
 - repeat first [lia|apply Z.mul_nonneg_nonneg|apply Z.mul_le_mono_nonneg].
Qed.

(** ** visit_threshold: The next row inherits what this row satisfies, and a price that lands in this row sends one that lands there. *)
(* A child inherits all the conditions on its row. *)
Lemma next_valid d : LvD d -> LvD (nextRow d).
Proof.
 intros (R & L & K & E & _). unfold LvD. cbn [nextRow dP dlam dkap].
 split;[unfold Pnx;lia|]. split;[apply lamNext_ge;exact L|]. unfold kapLv,linkOffset.
 set (P:=dP d) in *. split.
 - apply Z.mul_nonneg_nonneg;[clear - L;unfold spread,muL;nia|].
   apply Z.add_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|]|lia].
   pose proof (bias_bounds P). pose proof (bias_bounds (Pnx P)). pose proof (pow4_lin P). lia.
 - pose proof (bias_four (Pnx P) ltac:(unfold Pnx;lia)).
   apply Z.mod_divide in E;[|discriminate]. destruct E as [z E]. rewrite E. unfold lamNext,spread. split;lia.
Qed.
(* A price that lands sends one that lands, at every size. *)
Lemma link_floor l k P a x : 2<=l -> 0<=k -> 6<=a ->
 vL (lamNext l) (kapLv l k P) x=factor P l*vL l k a -> 6<=x.
Proof.
 intros L K A E. unfold vL in E. rewrite spread_split in E. unfold kapLv,factor in E. set (m:=muL l*pairGain l (p4 P)) in *.
 assert (M:384*p4 P<=m) by (pose proof (proj1 (factor_size P l L));pose proof (four_pos P);unfold m;nia).
 assert (R:6-linkOffset P<=m).
 { unfold linkOffset. pose proof (pow4_lin P). pose proof (bias_bounds P). pose proof (bias_bounds (Pnx P)). unfold Pnx in *. lia. }
 replace (_*x+_) with (spread l*((l-1)*(x-linkOffset P)+10*k)) in E by ring.
 rewrite <-Z.mul_assoc in E. apply Z.mul_cancel_l in E;[|unfold spread,muL;nia].
 pose proof (pow4_lin P). pose proof (Z.mul_le_mono_nonneg_r 10 m k K ltac:(lia)).
 pose proof (Z.mul_le_mono_nonneg_l 1 a ((l-1)*m) ltac:(nia) ltac:(lia)).
 apply (Z.mul_le_mono_pos_l _ _ (l-1) ltac:(lia)). pose proof (Z.mul_le_mono_nonneg_l _ _ (l-1) ltac:(lia) R). lia.
Qed.

(** ** row_turns: Four visits of a row make one visit of the next: the slots, the gaps and the gate to the next row. *)
Local Open Scope nat_scope.
(* A block begins at an odd date with a bare gap. The first block starts with a saved markers,
   two for a row of the table, one or none for the trail. *)
Definition localDate a h := 1+2*a+4*h.
(* The price at which a register enters the row, and the one at its slot: the first and the last marker. *)
Definition rowIn d r h := valueAt d r h 0.
Definition rowPrice d r h := valueAt d r h (h/2).
(* A row at the date u puts j saved markers and the list l in front of the tape T of the rows before it. *)
Definition passGaps d r u j := gapsOf (dP d) (saved d r u j).
Definition rowTape d r u j l (T:side) := trailR (passGaps d r u j) (tapeOf l T).
(* Until its first unpaid visit it has all its markers, so the date and the slot v say everything.
   A bare gap stands there at the odd dates, a fee at the even ones. *)
Definition rowAt d r h (v:slot) := rowTape d r h (h/2) (slotList (dP d) v).
Definition onDate h v := h mod 2=added v.
(* A new marker appears exactly at odd dates. *)
Lemma next_count d r h u : h mod 2=u -> map (valueAt d r h) (seq 0 (u+h/2))=saved d r (S h) (S h/2).
Proof.
 intro H. unfold saved. cbn [pred]. do 2 f_equal. pose proof (Nat.div_mod_eq h 2). pose proof (Nat.mod_upper_bound h 2 ltac:(lia)).
 apply (Nat.div_unique _ _ _ (1-u));lia.
Qed.
(* The slot n visits after the date h, from the prices of the row. *)
Fixpoint advanceFields d r h n v :=
 match n with
 | 0=>v
 | S a=>advanceFields d r (S h) a (nextSlot (dP d) (rowPrice d r h) v)
 end.
Definition feeAt d r h := train_cost (dP d) (rowPrice d r (S h)) (rowPrice d r (S (S h))).
Definition sentAt d r h G :=
 further (dP d) (rowPrice d r (h+3)) (feeAt d r h) (wordGap (dP d) (hold (dP d) G (rowPrice d r h)) (rowPrice d r (S h))).
Definition keptAt d r h := returnGap (dP d) (rowPrice d r (h+3)) (feeAt d r h).
(* The date at which the block h begins: three quiet visits, then the call. *)
(* The gap that the block h leaves, and what the next block sends up from it. *)
Definition rowGap d r a h := keptAt d r (localDate a h).
(* The slot between the last call and the cut. *)
Definition returnFields d r a j m :=
 let h:=localDate a (S j) in advanceFields d r h (m-h) (Bare (rowGap d r a j),None).
Definition rowSend d r a h := sentAt d r (localDate a (S h)) (rowGap d r a h).
(* A visit at an odd date also goes one marker further. The next one only ages the marker. *)
Lemma two_dates d r m : let l:=dlam d in let k:=dkap d in
 rowPrice d r (S m*2)=reG l k (rowPrice d r (S (m*2))) /\ rowPrice d r (S (S m*2))=scG l k (rowPrice d r (S m*2)).
Proof.
 intros l k. unfold rowPrice. rewrite Nat.div_mul,<-(Nat.div_unique (S (m*2)) 2 m 1),<-(Nat.div_unique (S (S m*2)) 2 (S m) 1) by lia.
 split;[reflexivity|apply aged_mark;lia].
Qed.
(* At date zero a row is its slot alone, with the gap left after payment. *)
Definition singleton P g := slotList P (WithTrain g,None).
Fixpoint boundary_at (ok:nat->bool) (m:nat) :=
 match m with 0=>0 | S j=>let i:=boundary_at ok j in if ok i then S i else i end.
Lemma boundary_spec ok m :
 let u:=boundary_at ok m in u<=m /\ (u=m \/ ok u=false) /\
 forall i,i<u -> ok i=true.
Proof.
 induction m as [|m IH];[cbn;split;[lia|split;[left;reflexivity|intros;lia]]|].
 cbn [boundary_at]. destruct IH as (L & E & H).
 destruct (ok (boundary_at ok m)) eqn:G.
 - split;[lia|]. split;[destruct E;[left;lia|discriminate]|].
   intros i I. destruct (Nat.eq_dec i (boundary_at ok m)) as [->|N];[exact G|apply H;lia].
 - split;[lia|]. exact (conj (or_intror G) H).
Qed.

(** ** row_merge: A register passes one marker, or merges at the last one. *)
Local Open Scope sym_scope.
(* It lands on the marker, and the marker takes the gap of this price. *)
Lemma pass {P r g A} : (2 <= P)%nat -> Lands P r -> (6 * LpN P <= g)%N ->
  passesTo P r (trailR [g] A) [markGap P r] P (pastGap P g r) A.
Proof. intros HP L Big m l c B. exact (meet HP L Big B). Qed.
(* THE WALK OVER A ROW. The markers hold the gaps of the old prices a, and the register comes with the new price b j to the marker j. Each price is four
   times the one before less three times the old price there. The register passes m markers if the old prices are at most AP, which leaves the gap of
   six words that a landing needs, and if the new prices land. No table, no window and no residue enters. *)
Definition walked P (a b : nat -> Z) j m := forall i, (j <= i < j + m)%nat -> (a i <= AP P /\ Lands P (b i) /\ b (S i) = 4 * b i - 3 * a i)%Z.
Theorem row_passes P a b A : (2 <= P)%nat -> forall m j, walked P a b j m ->
  passesTo P (b j) (trailR (gapsOf P (map a (seq j m))) A) (gapsOf P (map b (seq j m))) P (b (j + m)%nat) A.
Proof.
  intros HP. induction m as [|m IH]; intros j W; [rewrite Nat.add_0_r; apply passes_nil|]. destruct (W j ltac:(lia)) as (Y & L & E).
  pose proof (L_A P). unfold AP in Y. rewrite Nat.add_succ_r.
  pose proof (pass (g := markGap P (a j)) (A := trailR (gapsOf P (map a (seq (S j) m))) A) HP L ltac:(unfold markGap,tollL;lia)) as Mark.
  replace (pastGap P _ (b j)) with (b (S j)) in Mark by (unfold pastGap,markGap,tollL; lia). exact (passes_app Mark (IH (S j) (fun i I => W i ltac:(lia)))).
Qed.

(** ** slot_law: The slot of a row: what a visit does to the amounts in it. An amount has a size, measured in the square of the scale A=4^P, and a last digit.
   A visit gains a gap, holds a fee in one, or saves a word in one, and a call returns one. Each of the four keeps size and digit in the range that
   the next visit needs, so a slot stays readable (slot_next). A call returns one too (call_rich). *)
Local Open Scope Z_scope.
(* A contact with a frozen word of size p takes cells from the gap g behind it, more or less as the word is opened (o) or not. This is what it leaves. *)
Definition wordRest o p g := (g-wakeNeed (train_size o p) p)%N.
(* What a contact with the older word of a row P, which has the size 2P+3, asks of the gap g: the rest has a range and a last digit other than 0. *)
Definition paid o P g := ranged (Pnx P) (wordRest o (2*P+3) g) /\ rN (wordRest o (2*P+3) g)<>0%nat.
Section Law.
Variable P:nat.
Local Notation A := (p4 P).
(* A gap G that holds a fee at the price a loses at most 64 A and keeps its nonzero last digit. *)
Lemma hold_law G a : 64*A<=Z.of_N G -> 0<=a<=8*A -> let g:=hold P G a in
 Z.of_N g=Z.of_N G-12-4*(tollL P-a) /\ placed P G g /\ (rN G<>0%nat -> rN g<>0%nat).
Proof.
 intros Lo B g. rewrite !rN_not. pose proof (L_A P). pose proof (bias_bounds P). pose proof (pow4_lin P).
 unfold placed,g,hold,pastGap,tollL. rewrite Z2N.id by lia. split;[ring|split;lia].
Qed.
Hypothesis L:(N.to_nat 240<=P)%nat.
Let Scale := A_big P L.
(* The gap gained at the price x. Its last digit is not 0 if x is odd. *)
Lemma gain_law x : 0<=x -> let g:=middleFee P x in 256*(A*A)+65*A<=Z.of_N g /\ (x<=11*A -> Z.of_N g<=3072*(A*A)) /\ (x mod 2=1 -> rN g<>0%nat).
Proof.
 intro B. cbv zeta. rewrite rN_not. pose proof (merge_bounds P x L) as O. cbv zeta in O. pose proof (proj2 (merge_value P x)) as Dg.
 pose proof (bias_four P ltac:(lia)). pose proof (L_A P). pose proof (bias_bounds P). unfold middleFee,mergeToken.
 assert (0<=A*x) by (apply Z.mul_nonneg_nonneg;lia). rewrite Z2N.id by lia. repeat split;[lia| |lia].
 intro U. pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) U). lia.
Qed.
(* A word saved in a large gap keeps enough for the child. The remaining gap is shorter.
   A bound and a last digit on the original gap pay for the wake from every front. *)
Lemma word_law g x : x<=11*A -> 3000*(A*A)<=Z.of_N g -> let w:=wordGap P g x in
 mergeValue P x+spill (PEof P)<=Z.of_N g /\ 0<=thirdGap P w /\
 thirdGap P w=Z.of_N g-mergeValue P x-8*aL (2*P+3)-bias (Pnx P)-22 /\ (0<=x -> Z.of_N g-2400*(A*A)<=thirdGap P w<Z.of_N g /\
 (Z.of_N g<=64*p4 (Pnx P) -> rN g<>0%nat -> forall t,paid t P w)).
Proof.
 intros H Z0 w. set (p:=(2*P+3)%nat). pose proof (merge_bounds P x L) as V0. cbv zeta in V0. pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) H) as Ax.
 pose proof (Tthr_range (PEof P)) as Th. assert (E:PEof P=S p) by (unfold PEof,p;lia). rewrite E in *. pose proof (room_next p p ltac:(unfold p;lia)) as Own.
 pose proof (Lp_Z p) as Lp. rewrite <-E,(proj1 (child_scale P)) in Lp. pose proof (bias_bounds (Pnx P)) as Bn.
 assert (Spent:Z.of_N w=Z.of_N g-mergeValue P x-Tthr (S p)-6) by (unfold w,wordGap;rewrite E;unfold spill;rewrite Z2N.id;lia).
 assert (Rest:thirdGap P w=Z.of_N g-mergeValue P x-8*aL p-bias (Pnx P)-22).
 { unfold thirdGap,parentFee,priceOf. fold p. replace (2*p+2)%nat with (Pnx P) by (unfold Pnx,p;lia). clear - Spent Own. lia. }
 split;[clear - Spent;unfold spill;lia|]. split;[rewrite Rest;unfold Pnx in Bn|-*;lia|]. split;[exact Rest|]. intro B.
 pose proof (Z.mul_nonneg_nonneg A x ltac:(lia) B) as Ax0. split;[rewrite Rest;unfold Pnx in Bn|-*;lia|]. intros Cap V t.
 (* With B = w + T(p+1) - 6 every front spends exactly 8 L(u), where u is the size of the train that it leaves. *)
 destruct (size_near t p) as (Ge & Le). pose proof (room_next p (train_size t p) ltac:(lia)) as Need.
 pose proof (Lp_mono _ _ Le).
 assert (Digit:(Z.of_N w+Tthr (S p)-6) mod 4<>0).
 { apply rN_not in V. pose proof (proj2 (merge_value P x)) as Pe. rewrite Spent. clear - V Pe. lia. }
 unfold paid. fold p. unfold ranged,wordRest. rewrite rN_not. split;[clear - Cap Spent Need Own Lp Ax V0 Ax0 Z0 H0|clear - Digit Spent Need Own Lp Ax V0 Ax0 Z0 H0];lia.
Qed.
End Law.
Local Open Scope nat_scope.
(* An older word b, if there is one, behind a gap g. The last digit of g is not 0, and the word is paid from every front. *)
Definition oldAt P g (b:option N) := rN g<>0 /\ match b with None=>True | Some w=>forall t,paid t P w end.
(* THE LAW OF A SLOT. It has room for a visit (roomy), its last gap is no longer than a fee, and the last digit of that gap is not 0. An older
   word is paid. A visit keeps this (slot_next) and needs no fact about the row. *)
Definition slotEndGap (v:slot) := match fst v with Bare g | WithTrain g=>g end.
(* In front of an older word the fee already fits the train of size 2P+3.
   A slot without that word may need the width of the next row. *)
Definition slotSize P (b:option N) := match b with Some _=>2*P+3 | None=>Pnx P end.
Definition readBounds P (v:slot) := ranged (slotSize P (snd v)) (slotEndGap v) /\ oldAt P (slotEndGap v) (snd v).
Definition slotOK P v := roomy P v /\ readBounds P v.
Lemma unit_low P b : (4<=slotFloor P b)%Z.
Proof. pose proof (four_pos P). destruct b;cbn [slotFloor];nia. Qed.
(* Follow the starting gap G. A fee is within 64 scales of it. Once a word is saved the child can settle, and what
   is left for it is below G, by at most 2401 times the square of the scale. *)
Definition budget P (v:slot) G :=
 match v with
 | (Bare g,None)=>g=G
 | (WithTrain g,None)=>placed P G g
 | (_,Some w)=>(0<=thirdGap P w)%Z /\ (Z.of_N G-2401*(p4 P*p4 P)<=thirdGap P w<Z.of_N G)%Z
 end.
Definition keeps P v w := roomy P w /\ (readBounds P v -> readBounds P w) /\ forall G,budget P v G -> budget P w G.
(* One step keeps these bounds for every odd price in range. From six on the price lands.
   A merge also needs the usual bound on its charge. *)
Theorem slot_next P x v : (N.to_nat 240<=P)%nat -> (0<=x<=AP P+1)%Z -> (x mod 2=1)%Z ->
 phaseR v<>3 -> roomy P v -> keeps P v (nextSlot P x v) /\
 ((6<=x)%Z -> (phaseR v=1 -> callable P x) ->
 forall T,turnsTo P x (tapeOf (slotList P v) T) (trailR (match v with (Bare _,_)=>[markGap P x] | _=>[] end) (tapeOf (slotList P (nextSlot P x v)) T))).
Proof.
 intros R X M N. assert (Land:(6<=x)%Z -> Lands P x) by (intro B;exact (conj B (conj M (proj2 X)))).
 unfold AP in X. pose proof (bias_bounds P) as Bound.
 unfold keeps,readBounds,ranged,budget. destruct v as [[g|G] b].
 - destruct b as [w|];[destruct (N eq_refl)|]. destruct (A_big P R) as [_ Big]. cbn [roomy snd fst slotEndGap nextSlot slotFloor oldAt slotSize]. intro F.
   destruct (gain_law P R x (proj1 X)) as (J & C & Gd). specialize (C ltac:(clear - X Bound;lia)).
   destruct (word_law P R g x ltac:(clear - X Bound;lia) F) as (Spent & Room & More). destruct More as (_ & More). destruct (More (proj1 X)) as (Less & Paid).
   split.
   + assert (Sq:(p4 (2*P+3)=64*(p4 P*p4 P))%Z) by (replace (2*P+3) with (3+(P+P)) by lia;rewrite !p4plus;reflexivity).
     split;[clear - J;lia|]. split;[|intros m B;split;[exact Room|clear - B Less Big;unfold placed in B;lia]]. intros (Cap & Dig & _).
     split;[clear - Sq C J X Bound;lia|exact (conj (Gd M) (Paid (proj2 Cap) Dig))].
   + (* The price becomes a word behind the marker of the slot. *)
     intros B Ch T. apply (turn_at P x _ (middleFee P x)). intros m l c At0.
     pose proof (merges_at P x g m l _ c ltac:(lia) (Land B) (Ch eq_refl) ltac:(pose proof (Z.mul_pos_pos _ _ (four_pos P) (four_pos P)) as U;clear - F U;lia) At0) as At.
     unfold middleFee. rewrite Z_N_nat. exact (proj2 (leaves_walk (N.to_nat (wordGap P g x)) At ltac:(unfold wordGap;lia))).
 - cbn [roomy snd fst slotEndGap nextSlot]. intro Wide. pose proof (unit_low P b) as Floor. pose proof (A_big P R) as Big.
   destruct (hold_law P G x ltac:(clear - Wide Floor Big;lia) ltac:(clear - X Bound;lia)) as (Spent & H1 & H2). unfold placed in H1. split.
   + split;[clear - Wide H1;lia|]. split;[|destruct b;[auto|intros m <-;exact H1]]. intros (Cap & Dig).
     split;[clear - H1 Cap;lia|exact (conj (H2 (proj1 Dig)) (proj2 Dig))].
   + intros B _ T. pose proof (L_A P) as LP.
     apply (passes_turn (pass (P:=P) (g:=G) (A:=(tapeOf (older P b) T)) ltac:(clear - R;lia) (Land B) ltac:(clear - LP Floor Big Wide;lia))). apply toll_turn;[clear - R;lia|]. clear - Spent. unfold pastGap. lia.
Qed.

(** ** row_order: The prices of a row in order of marker and visit, and one turn of a row that keeps its prices. *)
Lemma mass_mark d r h j :
 (capital d (valueAt d r h j)=gainAt (dlam d) h j*capital d r)%Z.
Proof.
 unfold gainAt,capital,valueAt. rewrite <-Z.mul_assoc,(iter_mass _ _ _ _ (vL_reG _ _)),(iter_mass _ _ _ _ (vL_scG _ _)). reflexivity.
Qed.
(* Four visits multiply the mass of the price as one visit of the next row does. *)
Lemma block_mass d r u n : (capital d (rowPrice d r (4*n+u))=lamNext (dlam d)^Z.of_nat n*capital d (rowPrice d r u))%Z.
Proof.
 pose proof (Nat.Div0.mul_div_le u 2). unfold rowPrice. replace (4*n+u) with (u+2*n*2) by lia.
 rewrite Nat.div_add,!mass_mark by lia. unfold gainAt,lamNext. replace (u+2*n*2-(u/2+2*n)) with ((u-u/2)+2*n) by lia.
 rewrite <-Z.pow_mul_r,Z.pow_mul_l,!Nat2Z.inj_add,!Nat2Z.inj_mul,!Z.pow_add_r by lia. change (Z.of_nat 2) with 2%Z. ring.
Qed.
(* A row that starts with an odd number of at least six, where a register can land. *)
Definition viable d r := LvD d /\ (6<=r /\ r mod 2=1)%Z.
Lemma viable_size d r : viable d r -> (N.to_nat 240<=dP d)%nat.
Proof. exact (fun V=>proj1 (proj1 V)). Qed.
(* Both moves of a marker preserve its floor and its odd residue. *)
Lemma marker_band d r u j : viable d r -> (6<=valueAt d r u j /\ valueAt d r u j mod 2=1)%Z.
Proof.
 intros ((_ & A & B & L & K) & R). unfold valueAt.
 apply Nat.iter_invariant; [|apply Nat.iter_invariant; [|exact R]];
  intros x (X & O); unfold reG,scG,muL.
 all: split; [clear L K O;nia|rewrite Z.add_mod,Z.mul_mod,O by discriminate;lia].
Qed.
Lemma capital_pos d r : viable d r -> (0<=capital d r)%Z.
Proof. intros ((_ & L & K & _) & R & _). unfold capital,vL. nia. Qed.
(* A number grows at least fifty times from one date to the next, and at most four times from one marker to the next. *)
Lemma mark_grows d r u j : viable d r -> j<=u -> (0<=50*valueAt d r u j<=valueAt d r (S u) j)%Z.
Proof.
 intros V J. rewrite aged_mark by exact J. pose proof (proj1 (marker_band d r u j V)). destruct V as ((_ & L & K & _) & _). nia.
Qed.
Lemma next_mark d r u j : viable d r -> j<u -> (3*valueAt d r u j<=valueAt d r u (S j)<=4*valueAt d r u j)%Z.
Proof.
 intros V J. rewrite advance_marker by exact J. pose proof (mark_grows d r (pred u) j V ltac:(lia)) as G. replace (S (pred u)) with u in G by lia. lia.
Qed.
(* One date gains a factor of 50, two markers cost at most 16.
   Even after paying for two markers every strict step triples the price. *)
Theorem mark_order d r u j v m :
 viable d r -> j<=u -> u<=v -> m<=v -> j<=m+2*(v-u) ->
 let x:=valueAt d r u j in let y:=valueAt d r v m in (x<=y /\ ((u<v \/ j<m)%nat -> 3*x<=y))%Z.
Proof.
 intros V J U. replace v with (v-u+u) by lia. rewrite Nat.add_sub. generalize (v-u) as n. intro n. clear v U. revert u j J. induction n as [|n IH];intros u j J M D.
 - cbn [Nat.add] in *. induction m as [|m I];[replace j with 0 by lia;lia|].
   destruct (Nat.eq_dec j (S m)) as [->|N];[lia|]. specialize (I ltac:(lia) ltac:(lia)). pose proof (next_mark d r u m V ltac:(lia)). lia.
 - replace (S n+u) with (n+S u) by lia. pose proof (proj1 (IH (S u) (j-2) ltac:(lia) ltac:(lia) ltac:(lia))).
   pose proof (mark_grows d r u (j-2) V ltac:(lia)) as G.
   destruct j as [|[|j]];cbn [Nat.sub] in *;[lia|pose proof (next_mark d r u 0 V ltac:(lia));lia|]. rewrite Nat.sub_0_r in *.
   pose proof (next_mark d r u j V ltac:(lia)). pose proof (next_mark d r u (S j) V ltac:(lia)). lia.
Qed.
(* At any later date the last price has grown at least fiftyfold,
   even across a change in the number of markers. *)
Lemma price_grows d r u v : viable d r -> u<v -> (0<=50*rowPrice d r u<=rowPrice d r v)%Z.
Proof.
 intros V L. pose proof (Nat.Div0.mul_div_le u 2). pose proof (Nat.Div0.mul_div_le v 2). pose proof (Nat.Div0.div_le_mono u v 2 ltac:(lia)).
 destruct (mark_grows d r u (u/2) V ltac:(lia)) as (Lo & Hi).
 split;[exact Lo|]. eapply Z.le_trans;[exact Hi|]. exact (proj1 (mark_order d r (S u) (u/2) v (v/2) V ltac:(lia) L ltac:(lia) ltac:(lia))).
Qed.
Definition wideMarker d r u :=
 boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2).
Lemma price_nonneg d r u : viable d r -> (0<=rowPrice d r u)%Z.
Proof.
 intro V. pose proof (marker_band d r u (u/2) V). unfold rowPrice. lia.
Qed.
Lemma usable d r u :
 let h:=wideMarker d r u in h<=u/2 /\ (h=u/2 \/ (AP (dP d)<valueAt d r u h)%Z) /\
 (forall i,i<h -> (valueAt d r u i<=AP (dP d))%Z).
Proof.
 intro h. destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (J & E & G).
 split;[exact J|]. split;[destruct E;[left;assumption|right;apply Z.leb_gt;assumption]|].
 exact (fun i I=>proj1 (Z.leb_le _ _) (G i I)).
Qed.
Definition gapAt d r u i := markGap (dP d) (valueAt d r (pred u) i).
Lemma reached_bar d r u j :
 j<=u/2 -> (AP (dP d)<valueAt d r u j)%Z ->
 (AP (dP d)<valueAt d r u (wideMarker d r u))%Z /\ wideMarker d r u<=j.
Proof.
 intros J X. destruct (usable d r u) as (L & E & Good).
 destruct (le_dec (wideMarker d r u) j) as [M|N];[|pose proof (Good j ltac:(lia));lia].
 split;[|exact M]. destruct E as [E|E];[replace (wideMarker d r u) with j by lia;exact X|exact E].
Qed.
Lemma cut_row d r u m j : j<=m -> passGaps d r u m=passGaps d r u j++skipn j (passGaps d r u m).
Proof.
 intro J. rewrite <-(firstn_skipn j (passGaps d r u m)) at 1. f_equal.
 unfold passGaps,gapsOf,saved. rewrite !firstn_map. replace m with (j+(m-j)) by lia.
 rewrite seq_app,firstn_app,seq_length,Nat.sub_diag,firstn_all2 by (rewrite seq_length;lia). now rewrite app_nil_r.
Qed.
Lemma pass_more d r u h :
 passGaps d r u (S h)=passGaps d r u h++[gapAt d r u h].
Proof.
 unfold passGaps,saved,gapsOf.
 rewrite seq_S,!map_app. reflexivity.
Qed.

(** ** row_toll: A row whose price pays the toll, and the size at which a smaller price lands. *)
Local Open Scope Z_scope.
Theorem toll_rest n : tollL n - AP n = 2 * aL n + 6.
Proof. pose proof (L_A n). unfold tollL,AP. lia. Qed.
Lemma toll_up n : tollL n <= tollL (S n).
Proof. pose proof (bias_bounds n). pose proof (bias_bounds (S n)). unfold tollL. rewrite Lp_S. pose proof (Lp_ge n). lia. Qed.
(* An odd number that passes the sizes from P down to K lands at K when the price there reaches it: a toll is a multiple of 4. *)
Lemma drop_lands P K r : (1 <= P)%nat -> (1 <= K)%nat -> r mod 2 = 1 -> let x := r - tollL P + tollL K in 6 <= x <= AP K + 1 -> Lands K x.
Proof. intros HP HK O x Hx. pose proof (bias_four K HK). pose proof (bias_four P HP). split; [lia|]. split; [unfold x, tollL; lia|lia]. Qed.
(* An amount B rests at the floor f if fifteen times B is -K modulo 4^(f+3), for a small K divisible by three: a price at its toll, or what a short visit
   leaves of a fee. From size n descend while 15 (8 L(w) - d) + K stays positive.
   Every such balance is at least 24 times 4^f, enough to pay the fresh word.
   The first nonpositive one certifies the preceding size. *)
Definition restsAt f p B := exists K,(p4 (f+3) | 15*B+K) /\ K mod 3=0 /\ 120<=K /\ K+75*Z.of_nat p+120<=20*p4 f.
Theorem stop_size f p n B : (2<=f /\ f+2<=n<=p)%nat -> restsAt f p B ->
 let d:=8*aL n-B in 2*p4 f<= -d \/
 4*p4 f<=d /\ (-8<B -> exists w, (f<=w<=n)%nat /\ 0<=d-2*aL w-6<=AP w-6).
Proof.
 intros F (K & Ds & K3 & K0 & Small) d.
 assert (Div:(p4 (f+3)|K-40-15*d)).
 { replace (K-40-15*d) with (15*B+K-40*p4 (S n)) by (unfold d;pose proof (Lp_Z n);lia).
   apply Z.divide_sub_r;[exact Ds|apply Z.divide_mul_r,p4_div;lia]. }
 destruct (borders f _ 0 Div ltac:(lia) ltac:(lia) (or_introl eq_refl)) as (Gap & Test).
 destruct Gap as [Due|(_ & Paid)];[right|left;lia]. split;[lia|intro Top].
 assert (Pos:0<15*(8*aL n-d)+K) by (unfold d;lia).
 assert (NF:(2<=f<=n/\n<=p)%nat) by lia. clearbody d. clear Top Ds F B.
 induction n as [|n IH];[lia|].
 assert (Pay:24*p4 f<=15*(8*aL (S n)-d)+K).
 { specialize (Test (S f) (S n) ltac:(lia) ltac:(lia) ltac:(pose proof (Lp_Z (S n));lia)).
   rewrite (fourS f) in Test. pose proof (Lp_Z (S n)). lia. }
 destruct (Z_lt_ge_dec 0 (15*(8*aL n-d)+K)) as [More|Stop].
 - destruct (Nat.eq_dec f (S n)) as [->|Ne];[pose proof (Lp_Z n);lia|].
   destruct (IH More ltac:(lia)) as (w & W & Hold). exists w. split;[lia|exact Hold].
 - exists (S n). split;[lia|]. pose proof (room_bounds (S n)). rewrite Lp_S in *. lia.
Qed.

(** ** root_last_turn: Which markers a row can leave, and where its prices land. *)
Local Open Scope nat_scope.
Local Open Scope sym_scope.
(* Every number of the row that is in range lands. *)
Lemma row_lands d r u j : viable d r -> (valueAt d r u j<=AP (dP d))%Z -> Lands (dP d) (valueAt d r u j).
Proof. intros V B. destruct (marker_band d r u j V) as (F & O). repeat split;lia. Qed.
Definition pricesFit d r u m :=
 length (passGaps d r u m)=m /\ Forall (ranged (dP d)) (passGaps d r u m).
Definition turn_crosses d r u n := forall A,passesTo (dP d) (rowIn d r u) (trailR (passGaps d r u n) A)
 (passGaps d r (S u) n) (dP d) (valueAt d r u n) A.
(* Any paid prefix leaves gaps in range. The register can cross all the
   old markers in that prefix, even when one new marker joins them. *)
Theorem paid_prefix d r u m n : viable d r -> n<=u -> n<=m ->
 (forall i,i<m -> (valueAt d r u i<=AP (dP d))%Z) ->
 pricesFit d r (S u) m /\ turn_crosses d r u n.
Proof.
 intros V N M H. split.
 - unfold pricesFit,passGaps,gapsOf,saved. cbn [pred].
   split;[rewrite !length_map,length_seq;reflexivity|].
   rewrite !Forall_map. apply Forall_forall. intros i I. apply in_seq in I.
   pose proof (marker_band d r u i V).
   pose proof (bias_bounds (dP d)). pose proof (L_A (dP d)). specialize (H i ltac:(lia)). unfold ranged,markGap,tollL,AP in *. lia.
 - intro A. refine (row_passes (dP d) (valueAt d r (pred u)) (valueAt d r u) A ltac:(pose proof (viable_size _ _ V);lia) n 0 _).
   intros i I. split;[|split;[exact (row_lands d r u i V (H i ltac:(lia)))|apply advance_marker;lia]].
   exact (Z.le_trans _ _ _ (proj1 (mark_order d r (pred u) i u i V ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))) (H i ltac:(lia))).
Qed.
Theorem emitted_tags d r u : viable d r -> let h:=wideMarker d r u in
 pricesFit d r (S u) h /\ turn_crosses d r u h.
Proof.
 intro V. destruct (usable d r u) as (L & _ & H). pose proof (Nat.Div0.mul_div_le u 2).
 apply paid_prefix;[exact V|lia|apply le_n|exact H].
Qed.

(** ** root_turn: The credit of the opening and the budget of the root. *)
(* It begins with a marker, however it was left. *)
Lemma right_marker k q : 1<=q -> exists X,farWord false k q=mk6 *> X.
Proof. intro Q. destruct q as [|q];[lia|]. destruct k;[|eexists;reflexivity|];eexists;exact (train_S _ _ _ _). Qed.
(* What stands behind the rows, for both origins (o: a line), is what the last register beyond them left: a stopped or a
   dead one of a kind that alternates between the two contacts of a level. behind o r true stands there after a contact of
   a loose row, behind o r false after a turn at the last row; g is the gap that is left, and r the word behind it. *)
Definition rearKind (o a:bool) := if a then (if o then K1 else KE) else (if o then KE else KV).
Definition rearHead (o a:bool) := exitHead (if o then 0 else 1) (rearKind o a).
Definition behind o r a p g := leftBy (rearKind o a) (rearHead o a) p ([S0]^^g *> r).
(* The opening gap G pays every crossing. At height h all the crossings
   together have spent at most 64 times 4^h. *)
Definition kept G (Rear:bool->nat->nat->side) (a:bool) h R :=
 exists g,(Z.of_nat G-64*p4 h<=Z.of_nat g<=Z.of_nat G)%Z /\ Rear a h g=R.
(* On the scale of a level each fact about its size is linear. *)
Lemma level_scale k i : k=i+2 -> N.to_nat 368*4^i=3*P0K k+11.
Proof.
 intros ->. pose proof (uK_l (i+2) ltac:(lia)) as U. pose proof (pK_l (i+2)).
 assert (E:p4 (i+2)=(16*Z.of_nat (4^i))%Z) by (rewrite Nat.add_comm,p4plus,Nat2Z.inj_pow;reflexivity). lia.
Qed.
Local Open Scope Z_scope.
(* The last date that is surely paid for a row with a rows above it, the
   contact row included. A row makes nine visits before the first visit of
   the next row, and four for each of its visits. *)
Fixpoint bound_age a := match a with O=>9%nat | S b=>(4*bound_age b+12)%nat end.
Lemma bound_exact a : (bound_age a+4=13*4^a /\ 3*a+1<=4^a)%nat.
Proof. induction a as [|a IH];[split;reflexivity|]. cbn [bound_age]. rewrite Nat.pow_succ_r'. lia. Qed.

(** ** level_number: Level n+2 starts the counter at index n. *)
Local Open Scope nat_scope.
Local Open Scope sym_scope.
Definition level n := n+2.
(* A level n+2 with n = 2 modulo 4 ends with a child, and the next level then starts as a line. *)
Definition childAt n := n mod 4 =? 2.
(* On a line the list and its trail start one pair later, and with one marker less. *)
Definition origin (line:bool) := (if line then 1 else 0)%nat.

(** ** pair_turn: A pair is popped, its child is started, and the token of the child is known from its fee and value. *)
Local Open Scope Z_scope.
Section K.
Variable ka : nat.
Local Notation P0 := (P0K ka).
(* The pair starts the child at between 29 and 30 times its first gap. *)
Lemma child_value i : 64*pK ka+100 <= GK ka i /\ 29*GK ka i <= price_at ka i <= 30*GK ka i.
Proof.
  pose proof (unit_big (ka-2)). pose proof (GK_low ka i). pose proof (lev_am (ka-2)). pose proof (pK_l ka).
  unfold price_at,dK. lia.
Qed.
(* The total cost fits in the outgoing token. Even the last complete
   pair covers the lower edge of the opening range, eight scales. *)
Lemma pair_fee i : (S i <= listEnd ka)%nat -> let X := p4 (PK ka) in
  (127*X <= 15*pairCost ka i /\ pairCost ka i <= tok1 ka i <= 24*X) /\ tok1 ka i mod 4 = 1 /\
  2^23*p4 P0 <= X /\ 0 <= room_at ka i <= 3*p4 (S P0).
Proof.
  intros R X. destruct (child_value i) as (Lo & Q0 & Qs).
  pose proof (GK_room ka i 1 ltac:(lia)) as Qu. change (16^Z.of_nat 1) with 16 in Qu.
  destruct (child_bounds P0 (price_at ka i) 127 0 352 ltac:(lia)) as (C & Digit). fold (PK ka) X in C.
  pose proof (L_A P0) as L. rewrite fourS in Qu|-*.
  pose proof (scale_p4 12 P0 (PK ka) ltac:(unfold PK;pose proof (P0_min ka);lia)) as Big. change (4^Z.of_nat 12) with 16777216 in Big. fold X in Big.
  pose proof (pair_bill ka i) as B. unfold pairCost,room_at in *. rewrite GK_S,(pair_fee_val ka) in *. pose proof Qs as D. unfold price_at in D.
  split;[assert (0<=dK ka) by (pose proof (lev_am (ka-2));pose proof (four_pos (lp (ka-2)));unfold dK;lia);lia|]. split;[|clear - Big Qu Lo L;lia].
  clear - B Digit. pose proof (GK_form ka i) as Form. lia.
Qed.
(* A pair is popped and its child started. The child brings what its gap leaves of the fee of the pair, and the first token of its list. A gap
   paying the fixed cost of the pair always suffices. *)
Theorem pair_turn i : (S i <= listEnd ka)%nat -> forall n l R,
  room_at ka i <= Z.of_nat n ->
  exists c, ready (leftFrom ka i l) ([S0]^^n *> R) -[tm]->+ c /\ brings (PK ka) (Z.of_nat n-pairCost ka i) (Z.to_N (tok1 ka i)) (leftFrom ka (i+2) l) R c.
Proof.
  intro F. set (P := P0K ka). destruct (child_value i) as (Lo & Price). pose proof (GK_room ka i 1 ltac:(lia)) as Cap.
  change (16^Z.of_nat 1) with 16 in Cap. unfold price_at in Price. fold P in Lo,Price,Cap.
  pose proof (GK_S ka i) as Gi. pose proof (P0_min ka) as P9. fold P in P9. assert (Q : PbK ka = S P) by reflexivity.
  set (G := (3 * Z.to_nat (GK ka i) + 9 * P + 29)%nat).
  pose proof (fun l R => list_wake ka (S i) (N.of_nat G) l R F ltac:(unfold G;lia)) as M. fold P in M. rewrite Q in M. unfold strength in M. fold P in M.
  pose proof (fun g l R Room Y0 Y1 => leaves_child (P:=P) g ltac:(lia) Y0 Y1 Room (M l (WOv (S P) *> [S0]^^g *> R))) as Child.
  match type of Child with context [childPrice P ?y] => replace y with (price_at ka i) in * by (unfold price_at, G; fold P; lia) end.
  match type of Child with context [childToken P ?a _] => replace a with (3 * (16 * GK ka i + dK ka) + 9 * pK ka + 29) in * by (fold P; lia) end.
  fold (tok1 ka i) in Child. set (f := childPrice P (price_at ka i)) in *.
  intros n l0 Z Room. rewrite (left_pair ka i l0 F). set (l := leftFrom ka (i+2) l0). set (v := Z.of_nat n).
  set (g := Z.to_nat (v - 2 * GK ka i - 9 * Z.of_nat P - 25)). replace (2 * P + 2)%nat with (PK ka) in Child by (unfold PK, P; lia).
  assert (Eg : Z.of_nat g = v - 2 * GK ka i - 9 * Z.of_nat P - 25) by (unfold g; unfold room_at in Room; fold P in Room; pose proof (parentFee_wake P); clear - Room H; unfold v; lia).
  assert (R1 : Z.of_nat g - parentFee P - f = v-pairCost ka i) by (unfold pairCost,room_at;fold P f;clear - Eg;lia).
  destruct (Child g l Z ltac:(unfold room_at in Room; fold P in Room; clear - Eg Room; unfold v in Eg; lia) ltac:(unfold price_at; fold P; lia) ltac:(unfold price_at; fold P; lia)) as (c & Run & B).
  rewrite R1 in B. exists c. split; [|exact B]. replace n with (2 * Z.to_nat (GK ka i) + 9 * P + 25 + g)%nat by (clear - Eg Lo; unfold v in Eg; lia).
  eapply progress_trans; [exact (list_ends ka i _ ltac:(lia) _ Z)|]. fold P G. rewrite Nat2N.id in Run. exact Run.
Qed.
End K.

(** ** pair_first: The number of pairs of a level, and how the start of a level opens its first pair. *)
Local Open Scope nat_scope.
Local Open Scope sym_scope.
(* The word that the head leaves on the left when it opens a pair of width p: a row of digits, with a value V near the lower end of
   its range, and a count. *)
Definition opening_data p st := exists V B, (0<V<=p4 (p-2))%Z /\ wokenRow (S p) 1 (2*p4 (S (S p))-4-2*V)%Z B st /\ (B<=p4 (S (S p)))%Z.
(* The first block of a pair overflows. The second one wakes in front of the word that this leaves. *)
Theorem open_pair ka i : i+3<=listEnd ka ->
 let p:=P0K ka in exists st G, opening_data p st /\ first_gap p G /\
 forall l r, ready (leftFrom ka i l) ([S0]^^(N.to_nat (6*LpN p)) *> r) -[tm]->+ launch p (ls (leftFrom ka (i+2) l) st) ([S0]^^G *> r).
Proof.
 intros I p. pose proof (fun g=>list_ends ka i g ltac:(lia)) as Ends. cbv zeta in Ends.
 destruct (child_value ka i) as (Lo & Price). pose proof (GK_room ka i 3 I) as Cap.
 change (16^Z.of_nat 3)%Z with 4096%Z in Cap. unfold price_at in Price. pose proof (GK_S ka i) as Next.
 destruct (Z_of_nat_complete (GK ka i) ltac:(lia)) as (a & Ea). rewrite Ea,Nat2Z.id in Ends. remember (3*a+9*P0K ka+29) as g eqn:Eg.
 assert (P:3<=P0K ka) by (pose proof (P0_min ka);lia).
 pose proof (p4plus 3 (P0K ka-2)) as Low. replace (3+(P0K ka-2)) with (S (P0K ka)) in Low by lia. change (p4 3) with 64%Z in Low.
 set (V:=(strength ka (S i)-Z.of_nat g)%Z). assert (V0:(0<V<=p4 (P0K ka-2))%Z) by (unfold V,strength in *;lia).
 destruct (stops (P0K ka) ltac:(lia) (row_rep (PbK ka) 0 _ _ _ g ltac:(unfold PbK;lia) (Nat.le_0_l _) (proj1 (list_push ka (S i) ltac:(lia))) ltac:(lia)) ltac:(fold V;lia)) as (st & D & C). fold V in D.
 pose proof (Lp_Z p) as Lz. fold p in Lo,Cap,Price,P,Low. set (G:=6*Lp p-(2*a+9*p+29)).
 exists st,G. split;[|split].
 - do 2 eexists. split;[exact V0|]. split;[exact D|]. fold p. rewrite fourS. unfold V,PbK,strength. fold p. lia.
 - unfold first_gap,G. lia.
 - intros l0 r. rewrite (left_pair ka i l0) by lia. set (l:=leftFrom ka (i+2) l0). replace (N.to_nat (6*LpN p)) with (2*a+9*P0K ka+25+(4+G)) by (unfold G;fold p;lia).
   eapply progress_trans;[exact (Ends _ _ r)|].
   pose proof (debc_K ka) as D4. specialize (C l ([S0]^^G *> r)). rewrite D4,lpow_add' in C. exact C.
Qed.
Definition wide p := 2*p+1.

(** ** pair_start: A level starts: the register opens its pair, reads the train and dies, and its size at the exit. *)
(* The size that the register of the first pair leaves: it starts with the size 2p+3, and reads the train of p+2 markers, a marker and the 2p markers of the
   rear. *)
Definition next_size p := (5*p+10)%nat.
Local Open Scope Z_scope.
(* A stop has a margin at rate 3 on any scale four sizes lower.
   The odd register, including that of the first pair, needs only three. *)
Lemma stop_margin (a:bool) q p D : (p+(if a then 3 else 4)<=q)%nat -> middle a q D ->
 frontAt 3 (p4 p) (if a then K1 else KE) (width 0 (if a then q else q-1)) (bres D)
   (atSize (if a then K1 else KE) (if a then 1 else 0)%nat q D).
Proof.
 intros Room Band. unfold frontAt.
 replace (frontDigits _ _) with (2*q+1+(if a then 1 else 0))%nat by (unfold frontDigits,width;destruct a;lia).
 apply (born 3 _ _ _ D). unfold margin_held,reserve,center,zl,keep.
 destruct a;cbn [middle isV] in *;rewrite pow_dig by lia.
 - pose proof (scale_p4 3 p q ltac:(lia)). lia.
 - pose proof (scale_p4 4 p q ltac:(lia)). lia.
Qed.
(* A REGISTER STOPS if it owes an amount in the middle of its range, between 8 and 24 scales. This is the odd register of every row and of both
   openings. What stays in it pays for its own cells. *)
Theorem odd_register P r X l R c : (5<=P)%nat -> Z.of_N X<=32*p4 P ->
 8*p4 P<= - r-bias P-8<=24*p4 P -> brings P r X l R c -> rowStop true (S P) l R c.
Proof.
 intros H Cap M (B & Hold & C). exists (priceOf P r-2),B. pose proof (p4_lin P H). unfold middle,priceOf in *. rewrite fourS.
 split;[lia|]. split;[lia|exact Hold].
Qed.
Local Open Scope nat_scope.
(* Both openings read the same pair. The fee puts its odd register in
   the middle of its range, just as for the first call of a row. *)
Lemma opening ka i u : i+3<=listEnd ka -> (4*p4 (S (P0K ka))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 let p:=P0K ka in forall h l r,exists c,
 ready (leftFrom ka (i+2) l) ([S0]^^u *> train Short (S (S p)) h r) -[tm]->+ c /\
 rowStop true (2*p+3) (leftFrom ka (i+2+2) l) (train Short (S (S p)) h r) c.
Proof.
 intros K U p. set (j:=i+2).
 assert (Fits:S j<=listEnd ka) by (unfold j;lia).
 destruct (pair_fee ka j Fits) as (T & _ & Z & Low).
 assert (P:5<=p) by (unfold p;pose proof (P0_min ka);lia). pose proof (p4_lin _ P).
 assert (Q:PK ka=2*p+2) by reflexivity.
 rewrite fourS in U,Low. fold p in U,Z,Low.
 intros h l r. destruct (pair_turn ka j Fits u l (train Short (S (S p)) h r) ltac:(lia)) as (c & Go & C).
 exists c. split;[exact Go|].
 replace (2*p+3) with (S (PK ka)) by lia.
 pose proof (bias_PK ka). refine (odd_register _ _ _ _ _ _ _ _ _ C);lia.
Qed.
(* The register that the opening pair leaves is read exactly up to the word it drops. The next one starts in the middle of its range,
   crosses the train behind it and keeps a margin at rate 3. *)
Theorem first_exit p G : N.to_nat 119<=p -> first_gap p G ->
 exists s B,margin 3 (p4 (p-3)) K1 (2*(2*p+1)+1+1) 0 s /\ (Z.of_nat B mod 4=3 /\ Z.of_nat B<=16*p4 p)%Z /\
 forall l r,exists m d,(15*p4 p<=2*Z.of_N m<=20*p4 p)%Z /\ launch p l ([S0]^^G *> trailR (dtsN p) (Db *> r)) -[tm]->* d /\ holding s B (pushMark l m) r d.
Proof.
 intros P H. destruct (one_descent p G ltac:(lia) H) as (g & B0 & (Vb & Vu & V4 & EB) & Held & Fall).
 pose proof (p4_lin (p-3) ltac:(lia)) as Lin.
 assert (Z0:p4 p=(64*p4 (p-3))%Z) by (replace p with (3+(p-3)) at 1 by lia;rewrite p4plus;reflexivity).
 set (V:=(AP p-Z.of_nat g)%Z) in *. set (z:=p4 (p-3)) in *.
 set (a:=p4 (p-1)). assert (A0:p4 p=(4*a)%Z) by (unfold a;rewrite <-fourS;f_equal;lia).
 assert (A1:(0<a)%Z) by exact (four_pos _). pose proof (Z.mul_le_mono_nonneg_l 1 a a ltac:(lia) ltac:(lia)) as A2.
 pose proof (Z.mul_le_mono_nonneg_l (24*a) V a ltac:(lia) ltac:(lia)) as Low. pose proof (Z.mul_le_mono_nonneg_l V (25*a) a ltac:(lia) ltac:(lia)) as High.
 pose proof (fall_price (p-1) (V+2)) as Price. fold a in Price. set (J:=afterValue (p-1) (V+2)) in *.
 assert (J0:(0<J)%Z) by (clear - Price Low A1 A2;lia).
 pose proof (train_read KE (p-1) (2*p+1+1) (V+2) Short 0 _ ltac:(discriminate) (or_intror eq_refl) ltac:(lia) eq_refl ltac:(discriminate) ltac:(discriminate) J0) as End. fold J in End. rewrite Z.add_simpl_r in End. set (s:=next _ _ _) in End.
 assert (Ms:margin 3 z K1 (2*(2*p+1)+1+1) 0 s).
 { replace s with (K1,(2*(2*p+1)+1+1)%nat,(16*J-16)%Z).
   2:{ unfold s,next,valueOf,size. cbn [turn more plus kind]. f_equal;[f_equal;clear - P;lia|change (p4 2) with 16%Z;clear;lia]. }
   pose proof (born 3 z K1 (2*(2*p+1)+1+1) (16*J-16)) as Born. rewrite (ltac:(clear;unfold bres;lia) : bres (16*J-16)=0) in Born. apply Born.
   unfold margin_held,reserve,center,zl,keep;cbn [isV]. rewrite pow_dig by lia.
   replace (2*p+1) with (S (p+p)) by lia. rewrite fourS,p4plus,A0. clear - Price Low High Lin A0 Z0 A2 P. lia. }
 exists s. eexists. split;[exact Ms|]. split;cycle 1.
 - intros l r. replace (dtsN p) with ((6*LpN (p-1))%N::dtsN (p-1)) by (replace p with (S (p-1)) at 3 by (clear - P;lia);reflexivity).
   destruct (Fall l (trailR (dtsN (p-1)) (Db *> r))) as (m & D & T).
   destruct (pass_word (r:=r) End (Held (pushMark l m) _)) as (d & Run & Hold).
   exists m,d. exact (conj D (conj (evstep_trans _ _ _ _ T Run) Hold)).
 - pose proof (mass_formula (p-1)) as Mass. pose proof (fourS (p-1)) as F1. replace (S (p-1)) with p in F1 by (clear - P;lia).
   change (length (cells Short)) with 14.
   clear - Vb Vu V4 Mass F1 EB Z0 Lin P. lia.
Qed.
(* The parent reads the gap that the first death left in its frame, one marker and the next gap, and dies there. Its value is known. *)
Theorem back_to_parent ka st m y : opening_data (P0K ka) st -> let p:=P0K ka in
 (15*p4 p<=2*Z.of_N m<=20*p4 p)%Z -> (256*p4 (S p)<=Z.of_nat y)%Z -> forall l r, exists u h,
 (4*p4 (S p)<=Z.of_nat u<=60*p4 (S p))%Z /\ (Z.of_nat y-64*p4 (S p)<=Z.of_nat h<=Z.of_nat y)%Z /\ (Z.of_nat h mod 4=Z.of_nat y mod 4)%Z /\
 ready (pushMark (ls l st) m) ([S0]^^y *> r) -[tm]->* ready l ([S0]^^u *> train Short (S (S p)) h r).
Proof.
 intros (V & B & Vb & Rw & N10) p X Y l r. fold p in Vb,Rw,N10.
 assert (P:N.to_nat 119<=p) by exact (P0_min ka).
 pose proof (p4_lin (p-2) ltac:(lia)) as Lin.
 assert (Z0:p4 p=(16*p4 (p-2))%Z) by (replace p with (2+(p-2)) at 1 by lia;rewrite p4plus;reflexivity).
 rewrite !fourS in *. set (I0:=(32*p4 p-4-2*V-Z.of_N m)%Z).
 destruct (comes_holds l (mk6 *> [S0]^^y *> r) (row_rep (S p) 1 _ _ _ (N.to_nat m) ltac:(lia) (le_n 1) Rw ltac:(clear - X Lin Z0 P;lia))) as (c & M & Wk & Cw & Hold).
 match type of Hold with holding (atSize _ _ _ ?v) _ _ _ _ => replace v with I0 in Hold by (unfold I0;clear;lia) end.
 pose proof (exact_mark (S p) I0 0 ltac:(unfold I0;clear - Vb X Lin Z0 P;lia)) as Step.
 pose proof (Lp_Z (S p)) as Lz. rewrite !fourS in Lz.
 set (V1:=(4*I0+4-Z.of_nat 0)%Z) in Step. assert (E1:(V1=4*I0+4)%Z) by (unfold V1;clear;lia). clearbody V1. set (need:=endNeed 1%nat (S (S p)) V1).
 assert (Need:(need=V1+8*aL (S p)+8)%Z) by (unfold need,endNeed;replace (S (S p)-1) with (S p) by (clear;lia);clear;lia).
 destruct (pass_word Step Hold) as (d & Go & At). destruct (gap_end l y r At (le_n 1) ltac:(clear;lia)
  ltac:(fold need;unfold I0 in E1;clear - Need E1 Lz Vb X Y Lin Z0 P;lia)) as (u & Eu & Run).
 fold need in Run. rewrite end_train in Run. unfold endGap,atSize in Eu. unfold atSize in Cw. cbn [tofs] in Eu. unfold I0 in E1.
 exists u,(Z.to_nat (Z.of_nat y-need)).
 split;[clear - Eu E1 Cw N10 Vb X Lin Z0 P;lia|]. split;[clear - Need E1 Lz Vb X Y Lin Z0 P;lia|]. split;[clear - Need E1 Lz Vb X Y Lin Z0 P;lia|].
 eapply evstep_trans;[exact (walk_mark _ m _)|]. eapply evstep_trans;[apply Wk|].
 exact (evstep_trans _ _ _ _ Go (progress_evstep _ _ _ Run)).
Qed.

(** ** suffix_cross: A register crosses what lies at the far side, a train or a frozen word, and leaves a suffix of nearly the same size. *)
(* A contact leaves the word of a register that had no head digit as KE. The rows
   above ask only for an interval that contains its width. *)
Definition tailAt (Tail:nat->Prop) R := exists k p,farWord true k p=R /\ Tail p.
(* A register that ends with the size p and a margin of rate up to eight pays at least a ninth of its range. *)
Definition priceBand p v := (p4 p<=9*Z.of_nat (v+2) /\ Z.of_nat v<=48*p4 p)%Z.
Lemma price_room q p v : 5+q<=p -> priceBand p v -> (64*p4 q<=Z.of_nat (v+2))%Z.
Proof.
 intros L (V & _). pose proof (scale_p4 5 q p L). lia.
Qed.
Definition suffix_crosses s l src := exists k p v,s<=p<=s+2 /\ priceBand p v /\ src -[tm]->+ ready l ([S0]^^v *> farWord true k p).
(* Every register in A CROSSES the object, a word or a train. It uses a of the blanks behind it, and has then the kind k,
   h head digits, the size q and a margin of the share r on the scale X. *)
Definition passes r P (A:sst->Prop) (obj:side->side) k h q := h<=1 /\ exists a,(Z.of_nat a<=40*p4 P)%Z /\
 forall s z,A s -> reads_to s (obj ([S0]^^a *> z)) z (fun e=>exists b,margin r (p4 P) k (2*q+1+h) b e).
(* The blanks used and all that lies in front are small beside the final size. Either a long gap or a short one may follow. *)
Definition toGap r P k h q l R c := exists A s B obj,(Z.of_nat B+40*p4 P<=p4 q)%Z /\
 passes r P A obj k h q /\ A s /\ holding s B l (obj R) c.
(* Behind the object it stands in the gap g, less the blanks used. The size at arrival bounds all that it has counted together with its value. *)
Lemma arrives {r P k h q l g R c} : toGap r P k h q l ([S0]^^g *> R) c -> (40*p4 P<=Z.of_nat g)%Z ->
 exists a B b V d,h<=1 /\ (Z.of_nat a<=40*p4 P<=p4 q)%Z /\ (0<=V /\ Z.of_nat B+V<=41*p4 q)%Z /\
 margin r (p4 P) k (2*q+1+h) b (atSize k h q V) /\ holding (atSize k h q V) B l ([S0]^^(g-a) *> R) d /\ c -[tm]->* d.
Proof.
 intros (At0 & s & B & obj & Mass & (H1 & a & A & Read) & Inside & Hold) G. replace g with (a+(g-a)) in Hold by lia. rewrite <- lpow_add' in Hold.
 destruct (Read s ([S0]^^(g-a) *> R) Inside) as (len & st & Step & b & M). pose proof M as ((V & -> & _) & L). fold (atSize k h q V) in *.
 destruct (pass_word (r:=R) Step Hold) as (d & Run & At). destruct Hold as [W0 G0 n Rep _ _].
 pose proof (way_length Step Rep H1) as Way.
 pose proof (held_pos _ _ _ L) as Pos. pose proof (keep_nn k (p4 P) ltac:(pose proof (four_pos P);lia)) as K0.
 assert (V0:(0<=V)%Z) by (clear - Pos K0;unfold atSize,reserve,center in *;lia).
 exists a,(B+len),b,V,d. split;[exact H1|]. split;[lia|]. split;[lia|]. exact (conj M (conj At Run)).
Qed.
(* WHAT A REGISTER CAN LEAVE, AND HOW THE NEXT ONE CROSSES IT. A register of kind j that ends with the head digit y, counted as KE, leaves leftBy j (exitHead y
   j) p: a word if it has no head digit then, otherwise a train. The next register stands on a front with the head digit x. A word is woken first, or joined:
   this always flips the head digit, and a train is left. The end of a train of kind j flips it once more, unless j is K1, and takes the fronts KE, K1, KV on:
   KE by one step, K1 by two and KV by none, in a circle. Together the head digit becomes x + y modulo 2 (headSum). *)
(* The front, the head digit and the width in front of the end of the train, and behind it. On KV with the last digit 0 there is no blank before a word: it is
   not woken, the register grows by all of it, and the front stays until its end. Every other contact is a row of the reading table, every train and its end
   obey train_step, so one margin holds from the first contact to the last register. *)
Definition inTrain fr b j y p := match exitHead y j,fr,b with
 | 0,KV,0=>(KV,p)
 | 0,_,_=>(kind (contact fr b),train_size (gapOpened fr b) (p-1))
 | _,_,_=>(trainFront fr b,p) end.
(* The contact and the end word give a constant number of digits besides
   the markers. Its parity gives the head, the rest counts pairs. *)
Definition headSum x y := match y with 0=>x | _=>1-x end.
Definition onTrain y j n := match exitHead y j with 0=>S n | _=>n end.
Definition suffix_extra x y f j := (frontDigits (frontBehind f j) (onTrain y j (1-x)+endGrowth f j)-1)/2.
Lemma front_size x y f j w u : x<=1 -> y<=1 -> let k:=frontBehind f j in
 frontDigits k (onTrain y j (width x w)+2*u+endGrowth f j)=2*(w+u+suffix_extra x y f j)+1+exitHead (headSum x y) k.
Proof.
 intros X Y k. assert (D:frontDigits k (onTrain y j (1-x)+endGrowth f j)=2*suffix_extra x y f j+1+exitHead (headSum x y) k).
 { unfold k. destruct x as [|[|]],y as [|[|]];try lia;destruct f,j;reflexivity. }
 unfold width,onTrain,frontDigits in *. destruct (exitHead y j);lia.
Qed.
Definition crossed x fr w b j y p := let '(f,u):=inTrain fr b j y p in (frontBehind f j,w+u+suffix_extra x y f j).
Theorem cross_left r P x y fr j p w b k e : 11<=p<=S P -> x<=1 -> y<=1 -> (fr=KV -> b=0 -> exitHead y j=0 -> j=K1) ->
 crossed x fr w b j y p=(k,e) ->
 passes r P (frontAt r (p4 P) fr (width x w) b) (leftBy j (exitHead y j) p) k (exitHead (headSum x y) k) e.
Proof.
 intros Room X Y Db To. split;[clear - X;destruct k,y;cbn [exitHead headSum];lia|].
 unfold crossed in To. destruct (inTrain fr b j y p) as [f u] eqn:Path. injection To as <- <-.
 rewrite <-front_size by lia. unfold onTrain,inTrain in *.
 set (paid:=Z.to_nat (p4 P)). pose proof (compare_p4 4 P ltac:(lia)) as Big. change (p4 4) with 256%Z in Big. assert (Pay:Z.of_nat paid=p4 P) by (unfold paid;rewrite Z2Nat.id;lia).
 (* Every row takes its own blanks and then p4 P more. *)
 enough (Go:exists a,(Z.of_nat a<=39*p4 P)%Z /\ forall s z,frontAt r (p4 P) fr (width x w) b s -> reads_to s (leftBy j (exitHead y j) p ([S0]^^(a+paid) *> z)) z
   (frontAt r (p4 P) (frontBehind f j) (match exitHead y j with 0=>S (width x w) | _=>width x w end+2*u+endGrowth f j) (rN (N.of_nat paid)))).
 { destruct Go as (a & A & Go). exists (a+paid). split;[lia|]. intros s z M. refine (reads_bind (Go s z M) _). intros e Good. apply reads_here. eexists. exact Good. }
 destruct p as [|q];[lia|]. cbn [Nat.sub] in Path. rewrite Nat.sub_0_r in Path. destruct (exitHead y j) as [|z] eqn:E.
 - assert (Last:fr=KV /\ b=0 \/ (fr=KV -> b<>0)) by (destruct fr;[right;discriminate..|];destruct b;[auto|right;discriminate]).
   destruct Last as [(-> & ->)|Last].
   + rewrite (Db eq_refl eq_refl eq_refl) in *. injection Path as <- <-. exists 0. split;[lia|]. intros s z M.
     pose proof (next_digits r (p4 P) q (frontDigits KV (width x w)) s paid z ltac:(lia) ltac:(lia) M) as Good. unfold frontAt.
     replace (frontDigits (frontBehind KV K1) (S (width x w)+2*S q+endGrowth KV K1)) with (2*S (S q)+frontDigits KV (width x w)) by (unfold frontDigits;cbn [frontBehind endGrowth];lia). exact Good.
   + assert (Ht:(kind (contact fr b),train_size (gapOpened fr b) q)=(f,u)) by (rewrite <-Path;destruct fr,b;try reflexivity;specialize (Last eq_refl);lia).
     injection Ht as <- <-. set (u:=train_size (gapOpened fr b) q) in *. pose proof (size_near (gapOpened fr b) q:q-1<=u<=q) as U.
     exists (N.to_nat (wakeNeed u q)). split;[|intros s z M;exact (read_left r r P (p4 P) fr j q (width x w) b s paid z ltac:(lia) ltac:(lia) Last M (fun _ H=>H))].
     pose proof (wake_sum q u ltac:(lia)) as W. pose proof (cost_range 2 q). pose proof (Lp_Z u) as L1. pose proof (p4_lin q ltac:(lia)) as L2. pose proof (compare_p4 q P ltac:(lia)). pose proof (compare_p4 u P ltac:(lia)). rewrite fourS in L1. lia.
 - injection Path as <- <-. exists 0. split;[lia|]. intros s z0 M. cbn [leftBy Nat.add]. rewrite <-train_zeros.
   exact (train_step r r P (p4 P) fr (width x w) b s (S q) j paid z0 ltac:(lia) ltac:(lia) M (fun _ H=>H)
     ltac:(pose proof (asks (trainFront fr b) (endBy j) 2 ltac:(lia));lia)).
Qed.
(* Every margin pays for the end. One more in the rate covers the linear end cost. *)
Lemma margin_end r X k h u b st : (0<=X)%Z -> 21<=u -> h<=1 -> r<=top -> margin r X k (2*u+1+h) b st ->
 exists V,st=atSize k h u V /\ (0<=V)%Z /\
  (p4 u<=Z.of_nat (S r)*Z.min (endGap k u V) (8*p4 u-endGap k u V))%Z /\ (0<=endNeed h u V<=12*p4 u)%Z.
Proof.
 intros X0 U H1 R M. pose proof (end_small u U) as Q. pose proof (four_pos u) as Q3.
 destruct M as ((V & -> & _) & L). fold (atSize k h u V) in *. pose proof (keep_nn k X X0) as K0.
 assert (W:(2*p4 u<=zl (atSize k h u V)<=4*p4 u)%Z) by (unfold zl,atSize;rewrite pow_dig by lia;destruct h as [|[|]];lia).
 pose proof (held_pos r (atSize k h u V) _ L) as Cap. set (m:=reserve (atSize k h u V)) in *.
 exists V. split;[reflexivity|].
 assert (Lu:(8*aL (u-1)<=3*p4 u)%Z) by (pose proof (Lp_Z (u-1)) as E;replace (S (u-1)) with u in E by lia;lia).
 pose proof (Tthr_range u) as Cw.
 assert (Ts:(-4<=tofs k<=1)%Z) by (destruct k;cbn;lia).
 assert (Need:(V<=endNeed h u V<=V+4*p4 u)%Z) by (clear - Lu Cw Q U;unfold endNeed;destruct h;lia).
 set (D:=Z.min (endGap k u V) (8*p4 u-endGap k u V)) in *.
 assert (Safe:(1073741824*(m-D)<=p4 u)%Z) by (clear - W Ts Q;unfold D,m,reserve,center,atSize,endGap in *;lia).
 assert (Price:(p4 u<=Z.of_nat (S r)*D)%Z).
 { assert (Rz:(0<=Z.of_nat r<=256)%Z) by (unfold top in R;lia). rewrite Nat2Z.inj_succ. unfold margin_held in L. clear - L Rz K0 W Safe Q3.
   set (i:=Z.of_nat r) in *. set (A:=p4 u) in *. clearbody i A m D.
   pose proof (Z.mul_nonneg_nonneg i _ (proj1 Rz) K0). pose proof (Z.mul_le_mono_nonneg_l _ _ i (proj1 Rz) Safe).
   pose proof (Z.mul_le_mono_nonneg_r i 256 A ltac:(lia) (proj2 Rz)). assert (0<D)%Z by nia.
   pose proof (Z.mul_le_mono_nonneg_r i 256 D ltac:(lia) (proj2 Rz)). lia. }
 clear - W Need Price K0 Cap. unfold m,reserve,center,atSize in *. lia.
Qed.
(* A register that has crossed an object with a margin of rate up to eight can end in a long gap. Its end
   takes at most 32*4^u of the gap g behind the object, and any word r may follow. *)
Theorem margin_gap {r0 P k h u l g r c} : toGap r0 P k h u l ([S0]^^g *> r) c ->
 r0<=8 -> 21<=u -> (32*p4 u<=Z.of_nat g)%Z ->
 exists v f,priceBand u v /\ (Z.of_nat g-32*p4 u<=Z.of_nat f<=Z.of_nat g)%Z /\
  c -[tm]->+ ready l ([S0]^^v *> leftBy k h u ([S0]^^f *> r)).
Proof.
 intros Pass R U Gap. assert (Small:(40*p4 P<=p4 u)%Z) by (destruct Pass as (A & s & B & o & Mass & _);lia).
 pose proof (four_pos u). destruct (arrives Pass ltac:(lia)) as (a & B & b & V & d & H1 & A & Way & M & Hold & Run).
 destruct (margin_end r0 (p4 P) k h u b _ (Z.lt_le_incl _ _ (four_pos P)) U H1 ltac:(unfold top;lia) M) as (V' & E & _ & Price & Need).
 injection E as <-. destruct (gap_end l (g-a) r Hold H1 ltac:(lia) ltac:(lia)) as (v & Pay & Go).
 exists v. eexists. split;[|split;[|exact (evstep_progress_trans _ _ _ _ Run Go)];lia].
 assert (Nine:(p4 u<=9*Z.min (endGap k u V) (8*p4 u-endGap k u V))%Z) by (clear - Price R H;set (D:=Z.min _ _) in *;clearbody D;nia).
 clear - Nine Pay Way. assert (tofs k<=1)%Z by (destruct k;cbn;lia). unfold priceBand,endGap in *. lia.
Qed.
(* Absorbing a blanks lowers the value by a. Moving from rate five
   to eight releases 3/80 of the width for a and the new fixed charge. *)
Lemma take_blanks i X Y k m V b a B l r c : i<=5 -> (1<=X)%Z -> margin i X k m b (k,m,V) ->
 (80*(Z.of_nat a+keep k Y)<=3*pow m)%Z -> holding (k,m,V) B l ([S0]^^a *> r) c ->
 let V':=(V-Z.of_nat a)%Z in holding (k,m,V') (B+a) l r c /\ margin 8 Y k m (bres V') (k,m,V').
Proof.
 intros I X0 M G Hold V'. unfold V'. split;[exact (join_gap Hold)|]. split;[eexists;split;reflexivity|].
 destruct (relax i 5 _ _ _ _ _ _ I (Z.le_refl _) M) as [_ L].
 pose proof (keep_nn k X ltac:(lia)). unfold reserve,center,zl,margin_held in *. lia.
Qed.
(* A suffix leaves a suffix when both head digits agree. A register of
   height q leaves the size p+q+1 to p+q+3, one less on front KV. *)
Theorem cross_blank r (o:bool) j p fr q b st B l c : let x:=if o then 0 else 1 in (r<=8)%nat -> 11<=p /\ p+5<=q -> (fr=KV -> x=1) ->
 margin r (p4 (p-1)) fr (2*q+1+exitHead x fr) b st -> (Z.of_nat B<=64*p4 q)%Z ->
 holding st B l (farWord o j p) c -> suffix_crosses ((if isV fr then p else S p)+q) l c.
Proof.
 intros x R (P & Q) Db M Mass Hold. assert (X:x<=1) by (unfold x;destruct o;lia). set (n:=(if isV fr then p else S p)+q).
 set (w:=q-match fr with KE=>1-x | K1=>0 | KV=>1 end).
 replace (2*q+1+exitHead x fr) with (frontDigits fr (width x w)) in M by (unfold frontDigits,width,w;destruct fr;[| |specialize (Db eq_refl)];cbn [exitHead];lia).
 destruct (crossed x fr w b j x p) as (k & e) eqn:To.
 assert (U:n<=e<=n+2).
 { unfold n,w in *. clear - To X Db P Q. unfold crossed,inTrain in To. clearbody x. destruct fr;[| |specialize (Db eq_refl);subst x;destruct b as [|[|[|b]]]];
   try destruct x as [|[|]];try lia;destruct j;cbn in To;try destruct (Nat.even b);injection To as <- <-;cbn;lia. }
 assert (N:q+11<=n) by (unfold n;destruct (isV fr);lia).
 pose proof (compare_p4 (p-1) q ltac:(lia)). pose proof (seven_sizes q e ltac:(lia)).
 unfold farWord in Hold. fold x in Hold. rewrite <-(zeros_inf (Z.to_nat (32*p4 e))) in Hold.
 assert (Pass:toGap r (p-1) k (exitHead (headSum x x) k) e l ([S0]^^(Z.to_nat (32*p4 e)) *> 0inf) c).
 { eexists _,st,B,(leftBy j (exitHead x j) p). split;[lia|]. split;[|exact (conj M Hold)].
   refine (cross_left r (p-1) x x fr j p w b k e ltac:(lia) X X _ To). intro F. rewrite (Db F). intros _. destruct j;[discriminate|reflexivity|discriminate]. }
 destruct (margin_gap Pass R ltac:(lia) ltac:(lia)) as (v & f & Pay & _ & Run).
 rewrite zeros_inf in Run. replace (headSum x x) with 0 in Run by (unfold x;destruct o;reflexivity).
 exists k,e,v. exact (conj U (conj Pay Run)).
Qed.
(* A short gap is taken into the register before the far word. Seven
   sizes pay the new margin even for KV with its extra digit. *)
Lemma open_gap (o:bool) j p {i P k q l g c} : let x:=if o then 0 else 1 in let h:=exitHead x k in
 toGap i P k h q l ([S0]^^g *> farWord o j p) c ->
 i<=5 -> (k=KV -> x=1) -> 11<=p /\ p+5<=q -> (40*p4 P<=Z.of_nat g /\ 64*Z.of_nat g<=p4 q)%Z -> suffix_crosses ((if isV k then p else S p)+q) l c.
Proof.
 intros x h Pass Max Kind Size (Low & G). destruct (arrives Pass Low) as (a & B & b & V & d & H1 & A & Way & M & Next & Run).
 pose proof (pow_dig q h H1) as Width. pose proof (scale_p4 6 (p-1) q ltac:(lia)) as Sizes.
 assert (Pay:(80*(Z.of_nat (g-a)+keep k (p4 (p-1)))<=3*pow (2*q+1+h))%Z).
 { unfold keep. rewrite Width. clear - G Kind Sizes H1.
   unfold h,x in *. destruct k;[| |specialize (Kind eq_refl)];destruct o;cbn [isV exitHead];lia. }
 destruct (take_blanks i (p4 P) (p4 (p-1)) k _ V b (g-a) _ l _ d Max ltac:(pose proof (four_pos P);lia) M Pay Next) as (Held & Good).
 destruct (cross_blank 8 o j p k q _ _ (B+(g-a)) l d (le_n _) Size Kind Good ltac:(lia) Held)
   as (z & e & u & T & F & Go). exists z,e,u. exact (conj T (conj F (evstep_progress_trans _ _ _ _ Run Go))).
Qed.
(* The two contacts beyond the rows, for both origins: a register K1 with a head digit crosses what the contact before left,
   a register KE without one what the turn before left. Each has then the kind and the head count of the other rear. *)
Theorem cross_behind o (a:bool) {p q e l R c} : let obj:=leftBy (rearKind o a) (rearHead o a) p in
 11<=p /\ p+5<=q -> e=(if a then 3 else 1)+(q+p) -> rowStop a q l (obj R) c ->
 toGap 3 p (rearKind o (negb a)) (rearHead o (negb a)) e l R c.
Proof.
 intros obj (Small & Large) E (D & B & Mid & Cap & Hold). set (y:=if o then 0 else 1).
 pose proof (stop_margin a q p D ltac:(destruct a;lia) Mid) as M.
 pose proof (cross_left 3 p 0 y (if a then K1 else KE) (rearKind o a) p (if a then q else q-1) (bres D) (rearKind o (negb a)) e
   ltac:(lia) (Nat.le_0_l _) ltac:(destruct o;cbn;lia) ltac:(destruct a;discriminate)
   ltac:(unfold y;destruct o,a;cbn;f_equal;lia)) as Good.
 eexists _,_,B,obj. split;[|split;[|exact (conj M Hold)]].
 - pose proof (scale_p4 5 p q ltac:(lia)). pose proof (seven_sizes q e ltac:(destruct a;lia)). destruct a;lia.
 - destruct o;exact Good.
Qed.

(* At both openings a stopped register reads two trains before reaching
   the next gap. Only a stop on K1 needs the intervening residue one. *)
Theorem pair_trains (a:bool) P e {q n h l R c} :
 let y:=if a then 0 else 1 in let j:=if a then K1 else KV in let f:=rearKind false a in
 11<=n<=P /\ P+(if a then 3 else 4)<=q /\ e=(if a then 5 else 3)+(q+n+P) ->
 ((if a then 4 else 0)<=Z.of_nat h<=64*p4 P /\ (a=true -> Z.of_nat h mod 4=1))%Z ->
 rowStop a q l (train (endBy f) n h (leftBy j (exitHead y j) (if a then S P else P) R)) c ->
 toGap 3 P KE (headSum 1 y) e l R c.
Proof.
 intros y j f (N & Q & E) (G & Residue) (d & B & Mid & Cap & Hold).
 pose proof (stop_margin a q P d Q Mid) as M.
 eexists _,_,B,(fun r=>train (endBy f) n h (leftBy j (exitHead y j) (if a then S P else P) r)).
 split;[|split;[|exact (conj M Hold)]].
 { clear - N Q E Cap. pose proof (compare_p4 P q ltac:(destruct a;lia)). pose proof (seven_sizes q e ltac:(destruct a;lia)). destruct a;lia. }
 set (w:=(if a then 2 else 1)+(q+n)).
 assert (D:a=true -> rN (N.of_nat h)=1) by (clear - Residue;unfold rN;intros E1;specialize (Residue E1);lia).
 destruct (cross_left 3 P 1 y (rearKind false (negb a)) j (if a then S P else P) w (rN (N.of_nat h)) KE e
   ltac:(clear - N;destruct a;lia) (le_n 1) ltac:(unfold y;destruct a;[apply Nat.le_0_l|apply le_n]) ltac:(unfold j;destruct a;[reflexivity|discriminate])
   ltac:(clear - E D N;unfold y,j,w;destruct a;[rewrite (D eq_refl)|];cbn;f_equal;lia)) as (H1 & u & U & Read).
 split;[exact H1|]. exists u. split;[exact U|]. clear M. intros s z M.
 refine (reads_bind (train_step 3 3 P (p4 P) (if a then K1 else KE) _ (bres d) _ n f h _ ltac:(lia) ltac:(destruct a;discriminate) M (fun _ H=>H)
   ltac:(clear - G;pose proof (four_pos P);unfold f;destruct a;cbn [rearKind trainFront endBy fee];lia)) (fun e Front=>Read e z _)).
 replace (width 0 (if a then q else q-1)+2*n+endGrowth (trainFront (if a then K1 else KE) (bres d)) f)
   with (width 1 w) in Front by (clear - Q;unfold f,w,width;destruct a;cbn;lia).
 destruct a;exact Front.
Qed.

(** ** trail_end: The last visit of the trail and the pairs that remain. *)
(* Visit h of the trail starts at this pair: six pairs precede the first visit, and one more on a line. *)
Definition pairAt s h := 6+s+2*h.
(* THE COUNT OF A CONTACT at the visit h and the marker j, in bits. Against the P0K k bits of the level it says what the price there can do:
   below this size it pays for an ordinary visit, from it on it is above AP (price_index). *)
Definition bitsAt k s h j := 2*k+4*pairAt s h+11+2*j.
(* THE FOUR ENDS OF A LEVEL. At the last visit of the trail in level S m the register passes n markers. This n says which end the level takes, and every
   reader asks here.
     m mod 4   start     n   pairs left   end
        0      regular   3       1        fold
        1      regular   2       1        child, and the next level starts as a line
        2      line      3       1        fold
        3      regular   0       0        pinch
   Level two is not in the table: its register passes four markers with one pair left, a fold (start_number). *)
Definition passed m := match m mod 4 with 1=>2 | 3=>0 | _=>3 end.
Lemma trail_ends m : (passed m=0 \/ 2<=passed m<=3) /\ Nat.even m=(passed m=?3) /\ childAt (S m)=(passed m=?2).
Proof.
 pose proof (Nat.div_mod_eq m 4) as E. pose proof (Nat.mod_upper_bound m 4 ltac:(lia)).
 assert (Even:Nat.even m=Nat.even (m mod 4)) by (rewrite E at 1;rewrite Nat.even_add,Nat.even_mul;destruct (Nat.even (m mod 4));reflexivity).
 assert (Next:S m mod 4=S (m mod 4) mod 4) by (replace (S m) with (S (m mod 4)+m/4*4) by lia;apply Nat.Div0.mod_add).
 unfold passed,childAt. rewrite Even,Next. clear E Even Next.
 destruct (m mod 4) as [|[|[|[|r]]]];[..|lia];cbn;auto.
Qed.
(* The last visit that finds two blocks. *)
Notation startsAt m := (origin (childAt m)).
Definition lastVisit m := (listEnd (S m+2)-7-startsAt m)/2.
(* THE LIST WITH ITS NEXT PAIR i. In front of the blocks from i on stands the first token of the pair before, and behind it any tape A. *)
Definition listAt k i l A c := c -[tm]->* ready (leftFrom k i l) ([S0]^^(Z.to_nat (tok1 k (i-2))) *> A).
(* The list of level m+3 ends at 92·Lp(m)+26-floor(m/2), so m mod 4 gives the pairs that are left. The price at the marker n is the first above AP. *)
Theorem last_visit m : let k:=S m+2 in let s:=startsAt m in let j:=lastVisit m in let n:=passed m in
 n<=j/2 /\ pairAt s (S j)=listEnd k+(1-n) /\ bitsAt k s j n=P0K k /\ forall i,i<=j -> S (pairAt s i)<=listEnd k.
Proof.
 intros k s j n. destruct (list_count k) as (N & Len). replace (k-3) with m in Len by lia.
 pose proof (P0K_real (S m)) as C. fold k in C. unfold lp in C. cbn [Lp] in C.
 pose proof (Nat.div_mod_eq m 4) as M. pose proof (Nat.mod_upper_bound m 4 ltac:(lia)) as R. pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)).
 pose proof (Nat.div_mod_eq (listEnd k-7-s) 2) as J. pose proof (Nat.mod_upper_bound (listEnd k-7-s) 2 ltac:(lia)). change ((listEnd k-7-s)/2) with j in J.
 assert (E:pairAt s (S j)=listEnd k+(1-n) /\ bitsAt k s j n=P0K k /\ 2*n<=j).
 { unfold n,s,passed,childAt,bitsAt,pairAt in *. destruct (m mod 4) as [|[|[|[|r]]]];[..|lia];cbn [Nat.eqb origin Nat.sub] in *;lia. }
 destruct E as (End & Count & Few). split;[apply Nat.div_le_lower_bound;[discriminate|exact Few]|]. split;[exact End|]. split;[exact Count|].
 intros i I. clearbody n j s. unfold pairAt in *. lia.
Qed.

(** ** root_free: What the rows can do up to a date, as one statement that a parent hands to its child, and the requests that a far side must answer. *)
Local Open Scope sym_scope.
(* What the rows can look like at a date: the tape X stands behind the register. *)
Definition visitState := side -> nat -> Q*tape -> Prop.
(* The machine can answer at the word R, whatever stands to the left. *)
Definition answers (Stop:side->side->Q*tape->Prop) (Result:nat->side->Prop) R := forall l c,Stop l R c ->
 exists T v,Result v T /\ c -[tm]->* ready l ([S0]^^v *> T).
(* A crossing pays a gap v and leaves a tape T. Carry that very crossing
   along with what the child receives after the toll. *)
Definition payment P (Open:nat->side->Prop) v T := (64*p4 P<=Z.of_nat (v+2))%Z /\ Open v T.
(* A register arrives at A, then returns any permitted gap and any tape Y.
   The token fixes the gap during a visit. At the end of a merge the
   slot marker accepts whatever payment comes back. *)
Definition service (Stop:side->side->Q*tape->Prop) A c (Due:N->Prop) (Back:N->side->Q*tape->Prop) :=
 exists l d,c -[tm]->+ d /\ Stop l A d /\
 forall g Y,Due g -> exists dst,ready l ([S0]^^(N.to_nat g) *> Y) -[tm]->* dst /\ Back g Y dst.
Definition delivery P x A c Back := exists X,service (brings P x X) A c (eq X) (fun _=>Back).
Definition exits P r z Stop next := forall R c B,delivery P r (z R) c B ->
 service Stop R c (fun _=>True) (fun g Y=>B (next g Y)).
(* A parent or trail sends at most 64 scales at every visit. *)
Definition serves P (f:nat->Z) m (B:visitState) := forall j,j<m ->
 forall A c,B A j c -> (f j<=64*p4 P)%Z /\ delivery P (f j) A c (fun Y=>B Y (S j)).
Lemma visit {P x A c B Y} (Walk:delivery P x A c B) :
 turnsTo P x A Y -> exists dst,c -[tm]->+ dst /\ B Y dst.
Proof.
 intro Turn. destruct Walk as (X & l & d & Go & C & Back).
 destruct (Back _ Y eq_refl) as (dst & Run & End). exists dst.
 exact (conj (progress_trans _ _ _ _ Go (progress_evstep_trans _ _ _ _ (Turn X l d C) Run)) End).
Qed.
(* A ROW IS OPENED at c. The machine brings a gap v in front of a tape T, and whoever stands above the row, the list of pairs or a row,
   makes its next turn with it: it sends x, at most 25 scales less than the gap. T is what the row finds behind its first fee. *)
Definition opened P (Open:nat->side->Prop) c (B:side->Q*tape->Prop) := exists T v x,
 payment P Open v T /\ (Z.of_nat v-25*p4 P<=x<Z.of_nat v)%Z /\ delivery P x T c B.
Lemma opened_after P Open c c' B : c -[tm]->+ c' -> opened P Open c' B -> opened P Open c B.
Proof.
 intros Run (T & v & x & Pay & Send & X & l & d & Go & Back). exists T,v,x. split;[exact Pay|]. split;[exact Send|].
 exists X,l,d. exact (conj (progress_trans _ _ _ _ Run Go) Back).
Qed.
(* The opening and every visit of the trail consume the same pair of
   blocks. Their payments all leave a nonnegative amount. *)
Lemma pair_at k i n l A c : S i<=listEnd k -> (pairCost k i<=Z.of_nat n)%Z ->
 c -[tm]->* ready (leftFrom k i l) ([S0]^^n *> A) ->
 delivery (PK k) (Z.of_nat n-pairCost k i) A c (listAt k (i+2) l).
Proof.
 intros Fit Pos At. destruct (pair_fee k i Fit) as (Cost & _ & Big & Low). rewrite fourS in Low.
 destruct (pair_turn k i Fit n l A ltac:(lia)) as (dst & Go & Arr).
 do 3 eexists. split;[exact (evstep_progress_trans _ _ _ _ At Go)|]. split;[exact Arr|].
 intros g Y <-. eexists. split;[apply evstep_refl|]. unfold listAt. rewrite Z_N_nat,Nat.add_sub. apply evstep_refl.
Qed.
(* A pair and a complete block both spend at most 25 scales before the
   first toll. The resulting fee stays within 64 scales of the payment. *)
Lemma pay_first P Open c B : 1<=P -> opened P Open c B ->
 exists T v g dst,payment P Open v T /\ placed P (N.of_nat v) g /\ c -[tm]->+ dst /\ B (tapeOf (singleton P g) T) dst.
Proof.
 intros H (T & v & x & (Big & Found) & Send & Service). pose proof (L_A P). pose proof (toll_nonneg P).
 pose proof (bias_bounds P). unfold tollL in *.
 destruct (visit Service (toll_turn P x T H ltac:(unfold tollL;lia))) as (dst & Run & At).
 exists T,v,(Z.to_N (x-tollL P)),dst. split;[exact (conj Big Found)|]. split;[unfold placed,tollL;lia|exact (conj Run At)].
Qed.
(* If any gap may come back, so may the one that the register has sent. *)
Lemma deliver {P x X A c Back} : service (brings P x X) A c (fun _=>True) Back -> delivery P x A c (Back X).
Proof. intros (l & d & Go & At & B). exists X,l,d. split;[exact Go|]. split;[exact At|]. intros g Y <-. exact (B _ Y I). Qed.
(* A request that is answered: the machine comes back with the gap and the tape of the answer. *)
Lemma answered {Stop R c Back Result} : service Stop R c (fun _=>True) Back -> answers Stop Result R ->
 exists T v dst,Result v T /\ c -[tm]->+ dst /\ Back (N.of_nat v) T dst.
Proof.
 intros (l & d & Go & Done & Back0) Ans. destruct (Ans _ _ Done) as (T & v & Good & Move). destruct (Back0 (N.of_nat v) T I) as (dst & Run & End).
 rewrite Nat2N.id in Run. exists T,v,dst. exact (conj Good (conj (progress_evstep_trans _ _ _ _ Go (evstep_trans _ _ _ _ Move Run)) End)).
Qed.
(* Both registers start at least seven sizes above the old suffix. At the
   new height e the opening gap still suffices for all the crossings. *)
Theorem rear_turns o r G (a:bool) q p e R : let Kept:=kept G (behind o r) in
 11<=p /\ p+5<=q -> e=(if a then 3 else 1)+(q+p) -> (128*p4 e<=Z.of_nat G)%Z -> Kept a p R ->
 answers (rowStop a q) (fun v T=>priceBand e v /\ Kept (negb a) e T) R.
Proof.
 intros Kept Size Eq Le (g & Money & <-) l c Stop.
 pose proof (cross_behind o a Size Eq Stop) as Pass. destruct Size as (P & Q).
 (* Every crossing spends at most 32 times 4^e. The previous height
    contributes at most 16 times 4^e since it is strictly smaller. *)
 pose proof (compare_p4 (S p) e ltac:(destruct a;lia)) as Previous. rewrite fourS in Previous.
 destruct (margin_gap Pass ltac:(lia) ltac:(destruct a;lia) ltac:(lia)) as (u & f & Pay & Gap & Run).
 exists (behind o r (negb a) e f),u. split;[|exact (progress_evstep _ _ _ Run)]. split;[exact Pay|].
 exists f. split;[lia|reflexivity].
Qed.
(* A register of size q in front of the suffix of a register of size p. *)
Theorem direct_leaf s p q l c : 11<=p /\ p+5<=q -> rowStop true q l (farWord true s p) c -> suffix_crosses (S p+q) l c.
Proof.
 intros Size (I & B & M & L & Start).
 exact (cross_blank 3 true s p K1 q _ _ B l c ltac:(lia) Size ltac:(discriminate) (stop_margin true q (p-1) I ltac:(lia) M) ltac:(lia) Start).
Qed.
(* At the last crossing the gap is too small to end in. The register
   takes it in after the first train, then reads the word on the far side. *)
Theorem far_cross (o:bool) j v G q p e l T src :
 11<=p /\ p+5<=q -> e=3+(q+p) -> 11<=v /\ v+5<=e -> (128*p4 p<=Z.of_nat G /\ 64*Z.of_nat G<=p4 e)%Z -> kept G (behind o (farWord o j v)) true p T ->
 rowStop true q l T src ->
 suffix_crosses ((if o then S v else v)+e) l src.
Proof.
 intros Size Eq Far Gap (b & Money & <-) Stop.
 pose proof (cross_behind o true Size Eq Stop) as Pass.
 pose proof (compare_p4 (S (p-2)) p ltac:(destruct Size;lia)).
 replace (if o then S v else v) with (if isV (rearKind o false) then v else S v) by (destruct o;reflexivity).
 exact (open_gap o j v Pass ltac:(lia) ltac:(destruct o;[discriminate|reflexivity]) Far ltac:(lia)).
Qed.

(** ** row_prefix: The one condition on a row: it makes an ordinary visit at a date, and so at every date before it. What a row can pay, and its child. *)
Local Open Scope nat_scope.
(* What a visit that the row can make by itself asks of the price at the date u: it is at most AP, and at an even date, where a fee waits in the slot,
   a merge can take it. *)
Definition within d r u := let x:=rowPrice d r u in
 if u mod 2=?0 then (15*chargeAt (dP d) x<=?352*p4 (dP d))%Z else (x<=?AP (dP d))%Z.
(* The row makes an ordinary visit at the date U: it is viable, and the price is in range.
   This is the one condition on a row, and it holds at every earlier date too (shorter). *)
Definition ordinary d r U := viable d r /\ within d r U=true.
(* The first number is odd if the amount is even. *)
Lemma odd_opening d r : LvD d -> ((2 | capital d r) <-> r mod 2=1)%Z.
Proof.
 intros (_ & _ & _ & L & K). unfold capital,vL.
 rewrite <-Z.mod_divide,Z.add_mod,Z.mul_mod,Zminus_mod,L,K by discriminate.
 assert (R:(r mod 2=0 \/ r mod 2=1)%Z) by (pose proof (Z.mod_pos_bound r 2 ltac:(lia));lia).
 destruct R as [R|R];rewrite R;split;intro;reflexivity||discriminate.
Qed.
Lemma price_range d r h : ordinary d r h -> (rowPrice d r h<=AP (dP d))%Z /\ (h mod 2=0 -> callable (dP d) (rowPrice d r h)).
Proof.
 intros (V & W). destruct (call_window (dP d) (rowPrice d r h) ltac:(pose proof (viable_size _ _ V);lia)) as (_ & Cap & _).
 unfold within in W. destruct (Nat.eqb_spec (h mod 2) 0);apply Z.leb_le in W;[exact (conj (Cap W) (fun _=>W))|split;[exact W|lia]].
Qed.
Lemma ordinary_call d r h : viable d r -> callable (dP d) (rowPrice d r h) -> ordinary d r h.
Proof.
 intros V Ch. split;[exact V|]. unfold within. destruct (h mod 2=?0);apply Z.leb_le;[exact Ch|].
 exact (proj1 (proj2 (call_window (dP d) _ ltac:(pose proof (viable_size _ _ V);lia))) Ch).
Qed.
(* A price capped by AP keeps every earlier one below a quarter of the width. *)
Lemma price_cap d r U u : ordinary d r U -> u<U -> (0<=rowPrice d r u /\ 4*rowPrice d r u<=p4 (dP d))%Z.
Proof.
 intros H L. pose proof (price_grows d r u U (proj1 H) L). pose proof (proj1 (price_range d r U H)).
 pose proof (bias_bounds (dP d)). unfold AP in *. lia.
Qed.
Lemma shorter d r U u : ordinary d r U -> u<=U -> ordinary d r u.
Proof.
 intros H L. destruct (Nat.eq_dec u U) as [->|N];[exact H|]. pose proof (price_cap d r U u H ltac:(lia)) as X. destruct H as (Pl & _).
 pose proof (viable_size _ _ Pl). pose proof (four_pos (dP d)).
 exact (ordinary_call _ _ _ Pl (proj1 (call_window (dP d) (rowPrice d r u) ltac:(lia)) ltac:(lia))).
Qed.
Local Open Scope Z_scope.
(* THE MONEY OF A ROW. All sizes are powers of four: the factor of a visit is at most 4^e, the mass of the first number at most 4^n
   times this factor. Passing a marker costs one more power, and a call again one for every second visit of the child. Together a date
   costs e+2/3 powers, and the row has P. This one inequality passes from a row to the next. *)
Definition funded d r b := viable d r /\ exists e n,dlam d<=p4 e /\ capital d r<=dlam d*p4 n /\ (3*n+(3*e+2)*b<=3*dP d)%nat.
(* The child starts at date j+1 of its parent. Seven more visits pay the
   opening and each block of four pays one visit of the child. *)
Lemma funded_child d r j h s : funded d r (4*h+(8+j)) -> viable (nextRow d) s ->
 capital (nextRow d) s=factor (dP d) (dlam d)*capital d (rowPrice d r (S j)) -> funded (nextRow d) s h.
Proof.
 intros (V & e & n & L & M & Pay) W Mass. split;[exact W|]. pose proof (proj1 (proj2 (proj1 V))) as L1. pose proof (capital_pos _ _ V) as B.
 unfold rowPrice in Mass. rewrite mass_mark in Mass. cbn [nextRow dP dlam] in *. set (l:=dlam d) in *. set (P:=dP d) in *.
 pose proof (Nat.Div0.mul_div_le (S j) 2). set (t:=(S j/2)%nat) in *. pose proof (gain_cap l e (S j) t ltac:(lia) ltac:(lia)) as G.
 pose proof (proj2 (factor_size P l ltac:(lia))) as F. pose proof (lamNext_ge l L1).
 (* The opening costs six visits, the first price of the child the visits up to S j, and then there is the mass at the start. *)
 set (Start:=gainAt l (S j) t*capital d r) in *. set (w:=(e*S j+t+(e+n))%nat).
 assert (Now:0<=Start<=p4 w).
 { unfold w. rewrite (p4plus (e*S j+t)),(p4plus e n). split;[apply Z.mul_nonneg_nonneg;lia|]. apply Z.mul_le_mono_nonneg;[lia|lia|exact B|].
   eapply Z.le_trans;[exact M|]. apply Z.mul_le_mono_nonneg_r;[pose proof (four_pos n)|];lia. }
 assert (Six:l^6*Start<=p4 (6*e+w)).
 { rewrite p4plus. apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg;lia| |lia|lia].
   rewrite p4_eq,Nat2Z.inj_mul,Z.mul_comm,Z.pow_mul_r,<-p4_eq by lia. apply Z.pow_le_mono_l. lia. }
 exists (4*e+2)%nat,(3*P+13+(6*e+w))%nat. split;[exact (next_cap l e ltac:(lia))|]. split;[|unfold w,Pnx;lia].
 rewrite Mass,p4plus,Z.mul_assoc. pose proof (four_pos (3*P+13)) as Q.
 eapply Z.le_trans;[exact (Z.mul_le_mono_nonneg_r _ _ Start (proj1 Now) F)|]. rewrite <-Z.mul_assoc.
 apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;lia|exact Six].
Qed.
(* At the last funded date the mass is at most the factor times the scale, so the price is at most twice the scale.
   It lies inside the interval for a call at this size. *)
Theorem paidBefore d r h : funded d r h -> ordinary d r h.
Proof.
 intros (V & e & n & Le & M & Pay). apply ordinary_call;[exact V|]. pose proof (proj1 V) as (A & L & C & _). pose proof (capital_pos d r V) as B.
 pose proof (Nat.Div0.mul_div_le h 2). pose proof (gain_cap (dlam d) e h (h/2) ltac:(lia) ltac:(lia)) as G.
 assert (Mass:capital d (rowPrice d r h)<=dlam d*p4 (dP d)).
 { unfold rowPrice. rewrite mass_mark. eapply Z.le_trans;[apply Z.mul_le_mono_nonneg;[lia|exact (proj2 G)|exact B|exact M]|].
   rewrite Z.mul_shuffle3,<-p4plus. apply Z.mul_le_mono_nonneg_l;[lia|apply compare_p4;lia]. }
 apply (proj1 (call_window (dP d) _ ltac:(lia))). pose proof (four_pos (dP d)). apply (Z.mul_le_mono_pos_l _ _ (dlam d) ltac:(lia)).
 pose proof (Z.mul_le_mono_nonneg_r (dlam d) (2*(dlam d-1)) _ (price_nonneg d r h V) ltac:(lia)). unfold capital,vL in Mass. lia.
Qed.
Local Open Scope nat_scope.
(* Cut a row at its first unpaid visit or at its deadline, whichever comes first. *)
Theorem cut_window d r l m : ordinary d r l -> l<m -> let u:=boundary_at (within d r) m in
 l<u /\ u<=m /\ ordinary d r (u-1) /\ (u<m -> within d r u=false).
Proof.
 intros Start M u. destruct (boundary_spec (within d r) m) as (B & End & Paid). fold u in B,End,Paid.
 assert (D:l<u).
 { apply Nat.nle_gt. intro E. pose proof (proj2 (shorter _ _ _ _ Start E)). destruct End;[lia|congruence]. }
 split;[exact D|]. split;[exact B|]. split;[exact (conj (proj1 Start) (Paid (u-1) ltac:(lia)))|].
 intro L. destruct End;[lia|assumption].
Qed.
(* Three times any price that is too high for an ordinary visit pays the toll. *)
Lemma past d r u : let P:=dP d in let x:=rowPrice d r u in 1<=P -> within d r u=false ->
 (352*p4 P<15*chargeAt P x /\ tollL P<=3*x)%Z /\ (u mod 2<>0 -> (AP P<x)%Z).
Proof.
 intros P x H W. pose proof (call_window P x H) as Border. unfold callable in Border.
 unfold within in W. fold P x in W. destruct (Nat.eqb_spec (u mod 2) 0);apply Z.leb_gt in W;lia.
Qed.
(* The last price pays for the markers now and bounds the gaps they
   leave. On odd dates the last marker too becomes a saved gap. *)
Theorem row_scan d r h : viable d r -> (rowPrice d r h<=AP (dP d))%Z ->
 (N.to_nat 240<=dP d)%nat /\ Lands (dP d) (rowPrice d r h) /\
 pricesFit d r (S h) (S h/2) /\ turn_crosses d r h (h/2).
Proof.
 intros V Top. pose proof (Nat.Div0.mul_div_le h 2). pose proof (Nat.Div0.mul_div_le (S h) 2).
 split;[exact (viable_size _ _ V)|]. split;[exact (row_lands d r h (h/2) V Top)|].
 apply paid_prefix;[exact V|lia|apply Nat.Div0.div_le_mono;lia|].
 intros i I. assert (i<=h/2) by (apply Nat.div_le_lower_bound;lia).
 exact (Z.le_trans _ _ _ (proj1 (mark_order d r h i h (h/2) V ltac:(lia) (le_n _) ltac:(lia) ltac:(lia))) Top).
Qed.

(** ** visit_loose_row: The merge at the last marker and the two ways for its register to stop. *)
(* The saved markers lead to the slot, where the price merges into
   the train. Its mark goes back separately, so the last gap is free. *)
Lemma merge_exit d r h g w (Stop:side->side->Q*tape->Prop) : let P:=dP d in let x:=rowPrice d r h in
 h mod 2=0 -> ordinary d r h -> (4<=Z.of_N g)%Z ->
 (forall l R c,merges P x g l (tapeOf (older P w) R) c -> exists d,c -[tm]->* d /\ Stop l R d) ->
 exits P (rowIn d r h) (rowAt d r h (WithTrain g,w)) Stop (fun G=>rowAt d r (S h) (Bare G,None)).
Proof.
 intros P x E Paid Hg End Rt src B (X & l & c & Start & C & Back). destruct (price_range d r h Paid) as (Top & Call).
 destruct (row_scan d r h (proj1 Paid) Top) as (Reg & Land & _ & Pass).
 destruct (Pass _ X l c C) as (mid & Run & Slot).
 destruct (End _ Rt _ (merges_at P x g _ _ _ mid ltac:(lia) Land (Call E) Hg Slot)) as (dst & Move & Hold).
 eexists _,dst. split;[exact (progress_evstep_trans _ _ _ _ Start (evstep_trans _ _ _ _ Run Move))|]. split;[exact Hold|].
 intros G R _. destruct (Back _ (rowAt d r (S h) (Bare G,None) R) eq_refl) as (dst' & Out & Done).
 exists dst'. split;[|exact Done]. unfold rowAt,rowTape,passGaps in Out. rewrite <-(next_count d r h 0 E) in Out.
 exact (evstep_trans _ _ _ _ (walk_mark _ _ _) (evstep_trans _ _ _ _ (way_back _ l X _) Out)).
Qed.
(* The first contact of a row: a register whose first price is also its last merges with the loose row that the parent has sent,
   and stops in the gap behind it. *)
Theorem loose_exit d r U v g : let P:=dP d in
 ordinary d r U -> 0<U -> (2*Z.of_nat v<=p4 (PEof P))%Z -> placed P (N.of_nat v) g ->
 exits P (rowIn d r 0) (tapeOf (singleton P g)) (rowStop false (PEof P)) (fun G=>rowAt d r 1 (Bare G,None)).
Proof.
 intros P Paid GU High Gap. unfold placed in Gap.
 pose proof (viable_size _ _ (proj1 Paid)) as R. fold P in R.
 destruct (price_cap _ _ _ 0 Paid GU) as (X0 & Ux).
 refine (merge_exit d r 0 g None _ eq_refl (shorter _ _ _ 0 Paid (Nat.le_0_l _)) ltac:(lia) _).
 intros l Rt c. exact (merged_holds (g:=g) R X0 Ux ltac:(lia)).
Qed.
(* At every size the lower bound a on the price factor determines
   how much gap can remain after waking the older word. *)
Lemma child_stops P x g gf a : let C:=Pnx P in let X:=p4 (PEof P) in
 (Z.of_N (returnGap P x g)<=32*p4 C)%Z ->
 (a*X<=44*X-15*hitValue P x (Z.of_N g)<=45*X)%Z ->
 (0<=thirdGap P gf)%Z -> (15*thirdGap P gf+122*p4 C<=8*a*p4 C)%Z ->
 forall l r c,brings C (further P x g gf) (returnGap P x g) l r c -> rowStop true (S C) l r c.
Proof.
 intros D X Cap V Room Left l r c C. unfold D in *. assert (Q:5<=Pnx P) by (unfold Pnx;lia).
 destruct (child_bounds (2*P+3) (hitValue P x (Z.of_N g)) (8*a) 0 360 ltac:(fold (PEof P) X;lia)) as (Price & _).
 pose proof (bias_bounds (Pnx P)). pose proof (p4_lin _ Q).
 replace (2*(2*P+3)+2) with (Pnx P) in Price by (unfold Pnx;lia).
 refine (odd_register _ _ _ _ _ _ Q Cap _ C). unfold further. lia.
Qed.

(** ** slot_edge: One visit of a row, several visits, and a block of four: three visits and a call, which is one visit of the next row. *)
(* The same run places the opening fee, prepares a call, or finishes
   the partial block at a cut. At each visit the saved markers lead to the slot with the final price. *)
Theorem row_run d r h n v {R M B c} :
 ordinary d r (pred (h+n)) -> roomy (dP d) v -> onDate h v -> phaseR v+n<=3 ->
 serves (dP d) (rowIn d r) M B -> h+n<=M -> B (rowAt d r h v R) h c ->
 let w:=advanceFields d r h n v in phaseR w=phaseR v+n /\ keeps (dP d) v w /\
 exists dst,c -[tm]->* dst /\ B (rowAt d r (h+n) w R) (h+n) dst.
Proof.
 revert h v c. induction n as [|n IH];intros h v c F Room D L Walk Due Start;cbn [advanceFields].
 - rewrite !Nat.add_0_r. split;[reflexivity|]. split;[unfold keeps;auto|]. exists c. exact (conj (evstep_refl _ _) Start).
 - set (z:=nextSlot (dP d) (rowPrice d r h) v).
   assert (Step:onDate (S h) z /\ phaseR z=S (phaseR v)).
   { unfold onDate,z in *. pose proof (Nat.div_mod_eq h 2). pose proof (Nat.div_mod_eq (S h) 2). pose proof (Nat.mod_upper_bound (S h) 2 ltac:(lia)).
     destruct v as [[g|g] [b|]];cbn [phaseR added fst nextSlot] in *;split;lia. }
   pose proof (shorter _ _ _ h F ltac:(lia)) as H. destruct (price_range d r h H) as (Top & Call).
   destruct (row_scan d r h (proj1 H) Top) as (Reg & (Lo & Odd & Hi) & _ & Pass).
   destruct (slot_next _ _ v Reg (conj (Z.le_trans 0 6 _ ltac:(lia) Lo) Hi) Odd ltac:(lia) Room) as ((At & Read & Pay) & Turn).
   assert (Up:turnsTo (dP d) (rowIn d r h) (rowAt d r h v R) (rowAt d r (S h) z R)).
   { pose proof (passes_turn (Pass _) (Turn Lo (fun E=>Call ltac:(destruct v as [[g|g] [b|]];try discriminate E;exact D)) R)) as W.
     unfold rowAt,rowTape,passGaps,rowIn. rewrite <-(next_count d r h _ D).
     destruct v as [[g|G] u];cbn [added fst];[exact W|]. unfold gapsOf. rewrite seq_S,!map_app,trailR_app. exact W. }
   destruct (visit (proj2 (Walk h ltac:(lia) _ c Start)) Up) as (mid & Move & Next).
   replace (h+S n) with (S h+n) in * by lia.
   destruct (IH (S h) z mid F At (proj1 Step) ltac:(lia) Walk Due Next) as (Ph & (Kept & Read1 & Pay1) & dst & Run & End).
   split;[lia|]. split;[split;[exact Kept|split;auto]|]. exists dst. exact (conj (evstep_trans _ _ _ _ (progress_evstep _ _ _ Move) Run) End).
Qed.
(* When there is an older word, the merge gives a child with its exact
   mark. Its first crossing can still return any payment in the last gap. *)
Lemma row_exit d r h g gf : let P:=dP d in let x:=rowPrice d r h in
 h mod 2=0 -> ordinary d r h -> (4<=Z.of_N g)%Z -> slotReady P x g -> (0<=thirdGap P gf)%Z ->
 exits P (rowIn d r h) (rowAt d r h (WithTrain g,Some gf))
   (brings (Pnx P) (further P x g gf) (returnGap P x g)) (fun G=>rowAt d r (S h) (Bare G,None)).
Proof.
 intros P x H F Big (Lo & Hi) Room. refine (merge_exit d r h g (Some gf) _ H F Big _).
 intros l T c M. destruct (leaves_child (P:=(2*P+3)%nat) (N.to_nat gf) ltac:(lia) Lo Hi ltac:(unfold thirdGap in Room;lia) M) as (e & Run & Child).
 exists e. split;[exact (progress_evstep _ _ _ Run)|]. rewrite N_nat_Z in Child. replace (2*(2*P+3)+2)%nat with (Pnx P) in Child by (unfold Pnx;lia). exact Child.
Qed.
(* Four visits in a row from an odd date h: three that prepare, and a call at the date h+3. The child is sent whole at every price that a call can
   have, and the gap that comes back pays for the next three visits. *)
Lemma call_date h : h mod 2=1 -> (h+3) mod 2=0.
Proof. intro H. rewrite Nat.add_mod,H by lia. reflexivity. Qed.
Lemma local_odd a h : localDate a h mod 2=1.
Proof. unfold localDate. symmetry. apply (Nat.mod_unique _ _ (a+2*h));lia. Qed.
(* The fee was made at i and i+1. Every ordinary call at i+2 leaves a
   large odd token and a live child. If even one more visit is paid,
   the child is in the smaller range needed for a first crossing. *)
Lemma row_value d r i j : let P:=dP d in let x:=rowPrice d r j in
 let g:=train_cost P (rowPrice d r i) (rowPrice d r (S i)) in
 j=i+2 -> j mod 2=0 -> ordinary d r j ->
 richToken P (Z.of_N (returnGap P x g)) /\ slotReady P x g /\
 (4*x<=p4 P -> let y:=hitValue P x (Z.of_N g) in 3<=y /\ 4*y<=p4 (PEof P))%Z.
Proof.
 intros P x g E Even Paid. pose proof (proj1 Paid) as V. pose proof (viable_size _ _ V) as R.
 destruct (price_cap _ _ _ i Paid ltac:(lia)) as [B U]. destruct (price_cap _ _ _ (S i) Paid ltac:(lia)) as [C W].
 destruct (price_range _ _ _ Paid) as (Top & Ch). specialize (Ch Even). fold P x in U,W,Top,Ch,R.
 destruct (token_line P _ _ x R B C) as (Cap & Low & Token). fold g in Cap,Low,Token.
 pose proof (price_grows d r i j V ltac:(lia)) as Order. fold x in Order. pose proof (A_big _ R) as Big.
 specialize (Low ltac:(lia) ltac:(lia)). pose proof (Cap 15%Z 352%Z ltac:(lia) Ch) as Upper. split.
 - assert (Odds:forall h,(rowPrice d r h mod 2=1)%Z) by (intro h;exact (proj2 (marker_band d r h (h/2) V))).
   destruct (Token ltac:(clear - Low Upper Big;lia) ltac:(lia)
     ltac:(clear - Odds;pose proof (Odds i);pose proof (Odds j);unfold x;lia)) as (Cost & Digit).
   clear - Big Cost Digit. unfold returnGap. split;lia.
 - clear - Low Upper Cap Big. split;[unfold slotReady;lia|]. intro Limit.
   pose proof (bias_bounds P). specialize (Cap 1%Z 2%Z ltac:(lia) ltac:(unfold chargeAt;lia)). lia.
Qed.
(* The gap that the call of block j returns obeys the law of a slot. *)
Lemma call_rich d r a j U : ordinary d r U -> localDate a j+3<=U -> slotOK (dP d) (Bare (rowGap d r a j),None).
Proof.
 intros F L. unfold rowGap. set (h:=localDate a j) in *.
 destruct (row_value d r (S h) (h+3) ltac:(lia) (call_date h (local_odd a j)) (shorter _ _ _ _ F L)) as ((B & C) & _). change (returnGap _ _ _) with (keptAt d r h) in B,C.
 pose proof (four_pos (dP d)). set (g:=keptAt d r h) in *. clearbody g. unfold slotOK,readBounds,ranged. cbn [roomy snd fst slotEndGap slotFloor oldAt slotSize].
 split;[nia|]. split;[lia|split;[apply rN_not;lia|exact I]].
Qed.
(* The last call leaves at most three visits before the cut. This also covers
   the contact row at date ten, with the loose row still behind it. *)
Theorem to_cut d r u a j {R M B c} : let h:=localDate a (S j) in let v:=returnFields d r a j u in
 ordinary d r (u-1) -> h<=u<=h+3 -> serves (dP d) (rowIn d r) M B -> u<=M ->
 B (rowAt d r h (Bare (rowGap d r a j),None) R) h c ->
 phaseR v=u-h /\ slotOK (dP d) v /\ pricesFit d r u (u/2) /\
 exists dst,c -[tm]->* dst /\ B (rowAt d r u v R) u dst.
Proof.
 intros h v Paid Span Walk Due Start. assert (E:h=localDate a j+4) by (unfold h,localDate;lia).
 pose proof (call_rich d r a j _ Paid ltac:(lia)) as Ok.
 destruct (row_run d r h (u-h) (Bare (rowGap d r a j),None) (shorter _ _ _ (pred (h+(u-h))) Paid ltac:(lia))
   (proj1 Ok) (local_odd a (S j)) ltac:(cbn [phaseR];lia) Walk ltac:(lia) Start) as (Phase & (Room & Kept & _) & Run).
 replace (h+(u-h)) with u in Run by lia. split;[exact Phase|]. split;[exact (conj Room (Kept (proj2 Ok)))|].
 destruct (row_scan d r _ (proj1 Paid) (proj1 (price_range _ _ _ Paid))) as (_ & _ & Fit & _).
 replace (S (u-1)) with u in Fit by lia. exact (conj Fit Run).
Qed.
(* THE CALL AT THE END OF A BLOCK, seen from c. The block started with the gap G. It sends the amount x with the mark k behind the row, at most 25 child scales
   less than G. Any gap may come back, and then the row stands at the date h with this gap. If it can pay one visit more, and G is at most 8 child scales, the
   child stops in the gap that it finds. *)
Definition called (B:visitState) d r h G x k X c := let C:=Pnx (dP d) in
 (Z.of_N G-25*p4 C<=x<Z.of_N G)%Z /\
 service (brings C x k) X c (fun _=>True) (fun g Y=>B (rowAt d r h (Bare g,None) Y) h) /\
 (ordinary d r h -> (Z.of_N G<=8*p4 C)%Z -> forall l R s,brings C x k l R s -> rowStop true (S C) l R s).
(* THE BLOCK. At the even date e a fee g stands in the slot, placed in the gap G. Two visits save a word and make the next fee, and the third is the call. *)
Theorem block d r e g G : let P:=dP d in let x:=rowPrice d r (e+2) in
 let y:=train_cost P (rowPrice d r e) (rowPrice d r (S e)) in
 e mod 2=0 -> ordinary d r (e+2) -> roomy P (WithTrain g,None) -> placed P G g ->
 forall M B,e+3<=M -> serves P (rowIn d r) M B -> forall X c,B (rowAt d r e (WithTrain g,None) X) e c ->
 called B d r (e+3) G (further P x y (wordGap P g (rowPrice d r e))) (returnGap P x y) X c.
Proof.
 intros P x y Even Call Room In M B Date Walk X c At.
 assert (E2:(e+2) mod 2=0) by (replace (e+2) with (e+1*2) by lia;rewrite Nat.Div0.mod_add;exact Even).
 destruct (row_value d r e (e+2) eq_refl E2 Call) as (Token & L & Small).
 destruct (row_run d r e 2 (WithTrain g,None) (shorter _ _ _ (pred (e+2)) Call ltac:(lia)) Room Even (le_n _) Walk ltac:(lia) At)
   as (_ & (Fee & _ & Pay) & mid & Run & Ready).
 destruct (Pay G In) as (Wide & Rest). apply (Z.le_trans _ _ _ (unit_low P (Some 0%N))) in Fee. change (4<=Z.of_N y)%Z in Fee.
 unfold called. fold P. set (C:=Pnx P). cbv zeta. split;[|split].
 - unfold slotReady in L. fold P x y in L. cbv zeta in L. destruct (child_scale P) as (Scale & _ & Sq). fold C in Sq.
   assert (Big:(1<=p4 P*p4 P)%Z) by (pose proof (four_pos P) as Pos;clear - Pos;nia).
   destruct (child_bounds (2*P+3) (hitValue P x (Z.of_N y)) 0 8 360
     ltac:(clear - L Scale Big;fold (PEof P);lia)) as (Price & _).
   replace (2*(2*P+3)+2) with C in Price by (unfold C,Pnx;lia). fold (PEof P) in Price.
   assert (Reserve:(2401*(p4 P*p4 P)<=p4 C)%Z) by (rewrite Sq;clear - Scale Big;nia).
   unfold further. cbn [nextSlot advanceFields] in Rest. fold P in Rest. lia.
 - destruct (row_exit d r (e+2) _ _ E2 Call Fee L Wide X mid _ (proj2 (Walk (e+2) ltac:(lia) _ mid Ready))) as (l & dst & Move & Back).
   replace (S (e+2)) with (e+3) in Back by lia. exists l,dst. exact (conj (evstep_progress_trans _ _ _ _ Run Move) Back).
 - intros More Top. specialize (Small (proj2 (price_cap _ _ _ (e+2) More ltac:(lia)))).
   exact (child_stops P _ _ _ 40 (proj2 (proj1 Token)) ltac:(unfold P,x,y;clear - Small;lia) Wide ltac:(unfold C,P in *;clear - Top Rest;lia)).
Qed.
(* A block from a bare gap G at an odd date has one visit more, which places the fee. *)
Theorem four_rows d r h G : let P:=dP d in
 h mod 2=1 -> ordinary d r (h+3) -> roomy P (Bare G,None) ->
 forall M B,h+4<=M -> serves P (rowIn d r) M B -> forall X c,B (rowAt d r h (Bare G,None) X) h c ->
 called B d r (h+4) G (sentAt d r h G) (keptAt d r h) X c.
Proof.
 intros P H Call Room M B Date Walk X c At.
 destruct (row_run d r h 1 (Bare G,None) (shorter _ _ _ (pred (h+1)) Call ltac:(lia)) Room H ltac:(cbn [phaseR];lia) Walk ltac:(lia) At)
   as (_ & (Full & _ & Pay) & mid & Run & Ready). replace (h+1) with (S h) in Ready by lia.
 pose proof (block d r (S h) _ G ltac:(change (S h) with (1+h);rewrite Nat.add_mod,H by lia;reflexivity) ltac:(replace (S h+2) with (h+3) by lia;exact Call)
   Full (Pay G eq_refl) M B ltac:(lia) Walk X mid Ready) as Last.
 replace (S h+2) with (h+3) in Last by lia. replace (S h+3) with (h+4) in Last by lia. destruct Last as (Send & (l & dst & Move & Back) & Stop).
 split;[exact Send|]. split;[|exact Stop]. exists l,dst. exact (conj (evstep_progress_trans _ _ _ _ Run Move) Back).
Qed.
Local Open Scope Z_scope.
(* What a block sends up has a fixed multiple of the mass at the first price of the block before. That one begins at
   the date u and returns the gap G. This one saves a word in G, and its call passes the rest on. *)
Theorem send_mass d r a h : ordinary d r (localDate a (S h)+2) ->
 capital (nextRow d) (rowSend d r a h)=factor (dP d) (dlam d)*capital d (rowPrice d r (localDate a h)).
Proof.
 intro Paid. destruct (call_rich d r a h _ Paid ltac:(unfold localDate;lia)) as (Rich & _). revert Paid Rich. unfold rowSend,rowGap.
 replace (localDate a (S h)) with (4+localDate a h)%nat by (unfold localDate;lia). replace (localDate a h) with (S ((a+2*h)*2)) by (unfold localDate;lia).
 set (m:=(a+2*h)%nat). set (u:=S (m*2)). intros Paid Rich. set (P:=dP d). set (G:=keptAt d r u).
 pose proof (viable_size _ _ (proj1 Paid)) as R. pose proof (fun v=>price_nonneg d r v (proj1 Paid)) as Q.
 set (a1:=rowPrice d r (4+u)). set (b:=rowPrice d r (S (4+u))). set (x:=rowPrice d r (u+3)).
 pose proof (price_cap _ _ _ (4+u)%nat Paid ltac:(lia)) as A0. pose proof (price_cap _ _ _ (S (4+u)) Paid ltac:(lia)) as B0. fold P a1 in A0. fold P b in B0.
 set (y:=fun v=>hitValue P (rowPrice d r (v+3)) (Z.of_N (train_cost P (rowPrice d r (S v)) (rowPrice d r (S (S v)))))).
 (* In this gap the token of the call before is the price and the value of its child. The word saved here takes its own value and the price of the next wake. *)
 assert (Save:thirdGap P (wordGap P (hold P G a1) b)=childPrice (2*P+3) (y u)-y u+x+4*a1-128*(p4 P*(b-x))-32*p4 P+5*bias P-bias (Pnx P)-1).
 { pose proof (A_big P R) as Big. cbn [roomy slotFloor] in Rich. fold P G in Rich.
   destruct (hold_law P G a1 ltac:(lia) ltac:(lia)) as (Hold & Near & _). unfold placed in Near.
   destruct (word_law P R (hold P G a1) b ltac:(lia) ltac:(lia)) as (_ & _ & Rest & _). rewrite Rest,Hold.
   assert (E:Z.of_N G=token P x (feeAt d r u)) by (clear - Big Rich;unfold G,keptAt,returnGap in *;fold P x in Rich|-*;lia). rewrite E.
   unfold token,childToken. change (hitValue P x (Z.of_N (feeAt d r u))) with (y u).
   pose proof (proj1 (merge_value P x)) as Vx. pose proof (proj1 (merge_value P b)) as Vb. cbv zeta in Vx,Vb.
   pose proof (L_A P). pose proof (Lp_S (2*P+3)). unfold mergeToken,tollL. lia. }
 unfold sentAt,further. fold P G a1 b. rewrite Save. unfold feeAt. fold P. change (hitValue P _ _) with (y (4+u)%nat).
 rewrite (child_shift _ (y u) (y (4+u)%nat)). unfold y,a1,b,x.
 rewrite !hit_closed by auto. destruct (child_scale P) as (Scale & F & _). rewrite F,Scale.
 rewrite (Nat.add_comm u),(Nat.add_comm (4+u)%nat). unfold u. cbn [Nat.add].
 destruct (two_dates d r m) as (E1 & E2), (two_dates d r (S m)) as (E3 & E4), (two_dates d r (S (S m))) as (E5 & E6), (two_dates d r (S (S (S m)))) as (E7 & _).
 cbn [Nat.add Nat.mul] in *.
 rewrite E7,E6,E5,E4,E3,E2,E1. unfold factor,pairGain,adjusted,capital,nextRow,kapLv,linkOffset,vL,reG,scG,spread,lamNext,muL. cbn [dP dlam dkap]. fold P. ring.
Qed.
(* THE CHILD. The first two blocks give the next row a viable start: its mass is a multiple of the opening mass of the first block, which is even.
   Every later block multiplies this mass by the factor of the next row, and the mass determines the price. So the block h sends what the child brings to its
   visit h. *)
Theorem child_row d r a h : ordinary d r (localDate a (S h)+2) -> let child:=nextRow d in let s:=rowSend d r a 0 in
 viable child s /\ capital child s=factor (dP d) (dlam d)*capital d (rowPrice d r (localDate a 0)) /\ rowSend d r a h=rowIn child s h.
Proof.
 intros Paid child s. pose proof (send_mass d r a 0 (shorter _ _ _ (localDate a 1+2) Paid ltac:(unfold localDate;lia))) as Sent. fold child s in Sent.
 pose proof (proj1 Paid) as V. pose proof (proj1 V) as D. pose proof (next_valid d D) as Child. fold child in Child. split;[|split;[exact Sent|]].
 - split;[exact Child|]. split.
   + destruct D as (_ & L & K & _). exact (link_floor (dlam d) _ _ _ _ ltac:(lia) K (proj1 (marker_band d r _ _ V)) Sent).
   + apply (proj1 (odd_opening _ _ Child)). rewrite Sent.
     apply Z.divide_mul_r. apply (proj2 (odd_opening d _ D)). exact (proj2 (marker_band d r _ _ V)).
 - pose proof (send_mass d r a h Paid) as Now. fold child in Now. replace (localDate a h) with (4*h+localDate a 0)%nat in Now by (unfold localDate;lia).
   rewrite block_mass,Z.mul_shuffle3,<-Sent in Now. pose proof (mass_mark child s h 0) as Aged. unfold gainAt in Aged.
   rewrite Nat.sub_0_r,Z.mul_1_l in Aged. change (dlam child) with (lamNext (dlam d)) in Aged. rewrite <-Aged in Now.
   pose proof (proj1 (proj2 Child)). apply (Z.mul_cancel_l _ _ (dlam child-1));[lia|]. unfold capital,vL in Now. unfold rowIn. lia.
Qed.
Local Open Scope nat_scope.
(* The next row as its parent sees it: its tape X stands behind the parent, which has made the call j and is at its next block. *)
Definition overV (A:visitState) d r a : visitState := fun X j c =>
 A (rowAt d r (localDate a (S j)) (Bare (rowGap d r a j),None) X) (localDate a (S j)) c.
(* A row that is served up to its cut serves its child, one visit by each block. The previous
   call returned a gap of at most 64 scales and this block sends less. *)
Theorem parent_service d r a h u m {B} : ordinary d r (u-1) -> localDate a (S h)<=u<=m -> serves (dP d) (rowIn d r) m B ->
 serves (Pnx (dP d)) (rowIn (nextRow d) (rowSend d r a 0)) h (overV B d r a).
Proof.
 intros End Dates Walk j J X c At. set (t:=localDate a (S j)).
 assert (Early:t+4<=u /\ localDate a j+4=t) by (unfold t,localDate in *;lia). pose proof (shorter _ _ _ (t+3) End ltac:(lia)) as Paid.
 destruct (call_rich d r a j _ Paid ltac:(lia)) as (Room & (_ & Cap) & _).
 rewrite <-(proj2 (proj2 (child_row d r a j (shorter _ _ _ (t+2) Paid ltac:(lia))))).
 destruct (four_rows d r t (rowGap d r a j) (local_odd a _) Paid Room m B ltac:(lia) Walk X c At) as ((_ & Send) & Go & _).
 split;[exact (Z.le_trans _ _ _ (Z.lt_le_incl _ _ Send) Cap)|]. unfold overV. replace (localDate a (S (S j))) with (t+4) by (unfold t,localDate;lia). exact (deliver Go).
Qed.

(** ** slot_clear: The gap that a head leaves, the settled last digits of the prices of a row, and what they say about the rest of a fee. *)
Local Open Scope Z_scope.
(* The gap of a marker with an odd old price z pays what a later price x lacks, and its last digit is not 0. *)
Lemma old_gap P x z : (1<=P)%nat -> AP P<x<tollL P -> 3*z<=x -> z mod 2=1 ->
 let H:=markGap P z in 18+4*(tollL P-x)<=Z.of_N H /\ rN H<>0%nat.
Proof.
 intros Q L V O H. pose proof (bias_bounds P). pose proof (L_A P). pose proof (pow4_lin P). pose proof (bias_four P Q).
 unfold H,markGap,AP,tollL in *. rewrite rN_not,Z2N.id by lia. split;lia.
Qed.
(* At position i of the level k the floor is 2(k+i)+5: its power is 1024 times the square of 4^(k+i), and the size is about 46/3 times 4^(k+i). *)
Lemma low_floor k i : (2<=k)%nat -> floorOf (PL k i) (2*(k+i)+5).
Proof.
 intro K. pose proof (size_at k i K) as E.
 pose proof (scale_p4 2 i (k+i) ltac:(lia)) as Low. pose proof (pow4_lin (k+i)) as Lin. pose proof (four_pos i).
 replace (p4 i*(46*p4 k-8)) with (46*p4 (k+i)-8*p4 i) in E by (rewrite p4plus;ring). change (4^Z.of_nat 2) with 16 in Low.
 unfold floorOf. replace (2*(k+i)+5)%nat with ((k+i)+(k+i)+5)%nat by lia. rewrite !p4plus with (p:=((k+i)+(k+i))%nat),(p4plus (k+i) (k+i)).
 change (p4 5) with 1024. set (a:=p4 (k+i)) in *. set (p:=Z.of_nat (PL k i)) in *.
 pose proof (Z.mul_le_mono_nonneg (3*p) (46*a) (3*p) (46*a) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 pose proof (Z.mul_le_mono_nonneg_r 16 a a ltac:(lia) ltac:(lia)). split;[unfold p in *;lia|lia].
Qed.
(* Each plain visit multiplies the corrected price by the row's factor
   modulo m. The multiplier a accounts for the visits still to follow. *)
Lemma aged_digits d r j t a b m :
 (m | 15*dkap d-(dlam d-1)*b) -> (m | a*dlam d^Z.of_nat t) ->
 (m | a*(15*valueAt d r (j+t) j+b)).
Proof.
 intro E. revert a. induction t as [|t IH];intros a H.
 - rewrite Z.mul_1_r in H. apply Z.divide_mul_l. exact H.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r,Z.mul_assoc in H by lia.
   rewrite Nat.add_succ_r,aged_mark by lia.
   replace (a*_) with
     (a*dlam d*(15*valueAt d r (j+t) j+b)+a*(15*dkap d-(dlam d-1)*b)) by ring.
   apply Z.divide_add_r;[apply IH;exact H|apply Z.divide_mul_r;exact E].
Qed.
(* At a cut u only the last digits of individual prices are needed. This holds already for the two
   prices that made the fee and at every later marker, since w-h counts the plain visits. *)
Definition settled f d r (u:nat) := forall w h,(u<=w+2)%nat -> (h<=w/2)%nat -> adicAt f (dP d) (valueAt d r w h).
Lemma at_head f d r u w : settled f d r u -> (u<=w)%nat -> adicAt f (dP d) (valueAt d r w (wideMarker d r w)).
Proof.
 intros Digits U. exact (Digits w _ ltac:(lia) (proj1 (usable d r w))).
Qed.
(* Two dates before a cut there are still at least (k+4-i)/2
   plain visits, also on the first trail where k=2 and u=9. *)
Theorem clear_after k i r u : (2<=k /\ i<=k)%nat -> (k+6<=u+i)%nat ->
 settled (2*(k+i)+5) (levelRow k i) r u.
Proof.
 intros (K & I) Time w h Date Mark. rewrite row_size. split;[exact (low_floor k i K)|]. exists (correction k i). cbv zeta.
 set (t:=(2*(k+i)+5+3)%nat).
 assert (B:(2*t<=P0K k)%nat) by (pose proof (list_count k);unfold t;lia).
 destruct (res_tower k i t B) as (Mod & Size & Div). split;[|exact (conj Mod Size)]. fold t.
 pose proof (Nat.Div0.mul_div_le w 2). replace (15*_+_) with
   (1*(15*valueAt (levelRow k i) r (h+(w-h)) h+(correction k i+15*bias (PL k i))))
   by (replace (h+(w-h))%nat with w by lia;ring).
 apply aged_digits;[exact Div|]. rewrite Z.mul_1_l. apply scale_age. unfold t.
 pose proof (Nat.pow_gt_lin_r 2 i ltac:(lia)).
 pose proof (Nat.mul_le_mono_r (i+1) (2^i) (w-h) ltac:(lia)).
 pose proof (Nat.mul_le_mono_l 1 (w-h) i ltac:(lia)).
 unfold speed. rewrite <-Nat.mul_assoc. lia.
Qed.

(** ** slot_two_words: What a visit leaves in a slot is a list of trains and frozen words, and one law reads it from every front. *)
Local Open Scope nat_scope.
(* The state between two objects is the front and the last digit. All that the lists below ask of it: on KV the last digit is not 0. *)
Definition enters (st:kd*nat) := fst st=KV -> snd st<>0.
(* ---- one law for all that a visit leaves in a slot *)
Definition objCells u := match u with gapMark _=>1 | Trn K _=>K+2 | Word p _=>p+2 end.
Definition cellsOf l := list_sum (List.map objCells l).
Lemma cellsOf_app a b : cellsOf (a++b)=cellsOf a+cellsOf b. Proof. unfold cellsOf. rewrite List.map_app. apply list_sum_app. Qed.
(* THE WAY BACK. From every state in A, with a margin at any reserve r on the scale 4^P, the register reads the list l and keeps this margin. It comes to a
   state in B. A word occupies at least two cells and can add one more. Even a list made only of words grows the register by at most three halves of its
   size. *)
Definition leads P (A B:kd*nat->Prop) l := forall r w x st s T, A st -> frontAt r (p4 P) (fst st) (2*w+x) (snd st) s ->
 reads_to s (tapeOf l T) T (fun e=>exists st' y,B st' /\ (w+cellsOf l<=y /\ 2*y<=2*w+3*cellsOf l) /\ frontAt r (p4 P) (fst st') (2*y+x) (snd st') e).
Lemma leads_app P A B C a b : leads P A B a -> leads P B C b -> leads P A C (a++b).
Proof.
 intros F G r w x st s T E M. rewrite tapeOf_app,cellsOf_app.
 refine (reads_bind (F r w x st s (tapeOf b T) E M) _). intros e (st1 & y & B1 & Y & M1).
 refine (reads_bind (G r y x st1 e T B1 M1) _). intros e2 (st2 & z & B2 & Z & M2).
 apply reads_here. exists st2,z. split;[exact B2|]. split;[lia|exact M2].
Qed.
Lemma leads_cons P A B C u l : leads P A B [u] -> leads P B C l -> leads P A C (u::l).
Proof. exact (leads_app P A B C [u] l). Qed.
Lemma leads_nil P (A B:kd*nat->Prop) : (forall st,A st -> B st) -> leads P A B [].
Proof.
 intros S r w x st s T E M. apply reads_here. exists st,w. split;[exact (S st E)|]. split;[cbn;lia|exact M].
Qed.
(* One object at a time. *)
Lemma mark_one P (A B:kd*nat->Prop) g : ranged P g -> (forall st,A st -> forall c,markRes (fst st) (snd st) g c -> B (markFront (fst st) (snd st),c)) -> leads P A B [gapMark g].
Proof.
 intros G Next r w x [fr c] s T E M. refine (reads_bind (mark_read fr r (p4 P) (2*w+x) c g s T G M) _). intros d (b & N & C).
 apply reads_here. eexists (_,_),(S w). split;[exact (Next _ E b C)|]. split;[cbn;lia|].
 replace (2*S w+x) with (S (S (2*w+x))) by lia. exact N.
Qed.
(* A train of K markers and its payment g: the register stands on KE if it came from K1, or from KV at the digit 1, and on KV otherwise. *)
Lemma slot_train P (A B:kd*nat->Prop) K g : 2<=K<=S P -> ranged P g ->
 (forall st,A st -> B (frontBehind (trainFront (fst st) (snd st)) K1,rN g)) -> leads P A B [Trn K g].
Proof.
 intros Kb G Next r w x [fr c] s T E M.
 refine (reads_bind (train_step r r P (p4 P) fr (2*w+x) c s K K1 (N.to_nat g) T ltac:(lia) ltac:(lia) M (fun _ H=>H)
   ltac:(pose proof (asks (trainFront fr c) Long 2 ltac:(lia));unfold ranged in G;change (endBy K1) with Long;lia)) _). intros e N.
 rewrite N2Nat.id in N. apply reads_here. eexists (_,_),(w+K+2). split;[exact (Next _ E)|]. split;[cbn;lia|].
 cbn [endGrowth] in N. replace (2*(w+K+2)+x) with (2*w+x+2*K+4) by lia. exact N.
Qed.
(* A frozen word of size p: the short word of a fall, or the older word, which has the size 2P+3 in a row P. A register reads it from any front and at any last
   digit b, except on KV at the digit 0. The digit decides the row of the contact, and with it the front behind the word and one cell of the width. The gap g
   behind the word first pays the cells that the contact takes; what is left goes to the next object, and its last digit with it. *)
Lemma word_one P (A B:kd*nat->Prop) p g : 2<=p<=P ->
 (forall st,A st -> enters st /\ let o:=gapOpened (fst st) (snd st) in ranged P (wordRest o p g) /\ B (leaveF (fst st) (snd st),rN (wordRest o p g))) ->
 leads P A B [Word p g].
Proof.
 intros Pp Next r w x [fr c] s T E M. destruct (Next _ E) as (D & Rg & Ex). cbn [fst snd] in *.
 pose proof (size_near (gapOpened fr c) p).
 refine (reads_bind (read_frozen r r P (p4 P) fr (2*w+x) c p s g T ltac:(lia) Rg D (fun _ H=>H) M) _). intros e N.
 apply reads_here. eexists (_,_),(w+p+growF fr c). split;[exact Ex|]. split;[destruct fr,c as [|[|c]];cbn;lia|].
 replace (2*(w+p+growF fr c)+x) with (2*w+x+2*(p+growF fr c)) by lia. exact N.
Qed.
(* The older word of a row P0, which is paid from every front. *)
Lemma old_one P (A B:kd*nat->Prop) P0 g : Pnx P0<=P -> (forall t,paid t P0 g) ->
 (forall st,A st -> enters st /\ forall c,c<>0 -> B (leaveF (fst st) (snd st),c)) -> leads P A B [Word (2*P0+3) g].
Proof.
 intros Sz Paid Next. apply word_one;[unfold Pnx in Sz;lia|]. intros st E. destruct (Next st E) as (D & Ex). destruct (Paid (gapOpened (fst st) (snd st))) as (Rg & Dig).
 split;[exact D|]. split;[exact (ranged_up _ _ _ Sz Rg)|]. exact (Ex _ Dig).
Qed.
Lemma cellsOf_marks gs : cellsOf (marksOf gs)=length gs.
Proof. induction gs as [|g gs IH];[reflexivity|]. change (cellsOf (marksOf (g::gs))) with (1+cellsOf (marksOf gs)). rewrite IH. reflexivity. Qed.
(* Readable at every scale from 4^Q on. A slot of size P uses Q = Pnx P. *)
Definition follows Q l := forall P,Q<=P -> leads P enters enters l.
Lemma follows_nil Q : follows Q [].
Proof. intros P _. apply leads_nil. auto. Qed.
Lemma follows_up Q R l : Q<=R -> follows Q l -> follows R l.
Proof. intros L F P H. apply F. lia. Qed.
Lemma follows_app Q a b : follows Q a -> follows Q b -> follows Q (a++b).
Proof. intros F G P L. exact (leads_app _ _ _ _ _ _ (F P L) (G P L)). Qed.
Lemma follows_mark Q g l : ranged Q g -> follows Q l -> follows Q (gapMark g::l).
Proof.
 intro G. apply (follows_app Q [gapMark g]). intros P L. apply (mark_one _ _ _ _ (ranged_up _ _ _ L G)).
 intros [fr c] D b C V. destruct fr,c as [|[|c]];try discriminate V. specialize (D eq_refl). cbn in D. lia.
Qed.
(* A register on K1 stays on K1 behind markers. *)
Lemma K1_gaps P gs : Forall (ranged P) gs -> leads P (fun st=>fst st=K1) (fun st=>fst st=K1) (marksOf gs).
Proof.
 intro G. induction G as [|g gs G _ IH];[exact (leads_nil _ _ _ (fun _ H=>H))|]. refine (leads_cons _ _ _ _ _ _ (mark_one _ _ _ _ G _) IH).
 intros [f i] F c _. cbn [fst] in *. rewrite F. reflexivity.
Qed.
(* The gap of six that a register of size p leaves when it turns. *)
Lemma follows_six p Q l : p<=S Q -> follows Q l -> follows Q (gapMark (sixGap p)::l).
Proof. intro L. exact (follows_mark Q _ l (six_bound p Q L)). Qed.
Lemma follows_gaps Q gs : Forall (ranged Q) gs -> follows Q (marksOf gs).
Proof. intro G. induction G as [|g gs G _ IH];[exact (follows_nil Q)|exact (follows_mark Q g _ G IH)]. Qed.
Lemma follows_marks Q gs l : Forall (ranged Q) gs -> follows Q l -> follows Q (marksOf gs++l).
Proof. intro G. exact (follows_app Q _ l (follows_gaps Q gs G)). Qed.
Lemma follows_train Q K g l : 2<=K<=S Q -> ranged Q g -> rN g<>0 -> follows Q l -> follows Q (Trn K g::l).
Proof.
 intros Kb G N. apply (follows_app Q [Trn K g]). intros P L. apply slot_train;[lia|exact (ranged_up _ _ g L G)|intros st _ _;exact N].
Qed.
Lemma follows_older P y b : oldAt P y b -> follows (Pnx P) (older P b).
Proof.
 intros Old. destruct b as [g|];[|exact (follows_nil _)]. intros Q L. apply (old_one _ _ _ _ _ L (proj2 Old)).
 intros st D. split;[exact D|intros c C _;exact C].
Qed.
(* On a rung the short word and the older word are read together, by one contact with their common life. What it leaves is read object by object: the markers,
   the word on its rung, and the train of the older word. The register ends on KV. *)
Lemma rung_pair fr Q P p j g sv c : let o:=gapOpened fr c in Pnx P<=Q -> p<=2*P+2 -> (forall t,paid t P sv) -> onRung (train_size o p) p j g -> (fr=KV -> c<>0) -> kind (contact fr c)=KE ->
 leads Q (eq (fr,c)) enters [Word p g;Word (2*P+3) sv].
Proof.
 intros o Sz Ep Old On Acc K r w x st s T <- H. destruct (Old false) as (Rg & Cn). unfold wordRest in *. cbn [fst snd train_size] in *.
 set (P1:=2*P+3) in *. apply (ranged_up _ _ _ Sz) in Rg. assert (J:p<P1<=Q) by (unfold P1,Pnx in *;lia). pose proof (size_near o p) as Near.
 unfold ranged in Rg. destruct (rung_impact o p P1 j g sv (proj1 J) ltac:(lia) On) as (z & ms & G & Len & F & Room & Im). destruct On as ((Hj & Hp) & _).
 set (top:=train_size o p) in *. set (rest:=(sv-_)%N) in *.
 (* Every gap has its blanks and fits under the price of Q. *)
 pose proof (L_A P1) as Sp. pose proof (compare_p4 P1 Q (proj2 J)) as Fit. pose proof (Lp_ge j) as Pos.
 pose proof (Lp_mono (S top) P1 ltac:(lia)) as Up. rewrite Lp_S in Up. inversion F as [|? ? Z0 F1]. subst.
 assert (F2:Forall (ranged Q) ms) by (refine (Forall_impl _ _ F1);unfold ranged;intros y Y;lia). rewrite <-(Nat2N.id G) in Im. clear F F1 Old Ep Sz. clearbody rest top.
 refine (reads_bind (contact_reads r _ fr (2*w+x) c s (N.to_nat z) _ _ T H ltac:(lia) ltac:(destruct (isV fr);lia) Acc Im) _). rewrite K. intros e (c1 & Ma). cbv beta.
 refine (reads_bind (train_low r _ KE ms _ ltac:(discriminate) F2 _ c1 e Ma) _). intros a1 M1.
 refine (reads_bind (read_frozen r r Q (p4 Q) KE _ _ j a1 (N.of_nat G) _ ltac:(cbn [gapOpened train_size];lia) ltac:(cbn [gapOpened train_size];lia)
   ltac:(discriminate) (fun _ H=>H) M1) _). intros a2 M2.
 refine (reads_bind (train_step r r Q (p4 Q) K1 _ _ a2 P1 KE (N.to_nat rest) T ltac:(lia) ltac:(discriminate) M2 (fun _ H=>H)
   ltac:(change (4<=Z.of_nat (N.to_nat rest)<96*p4 Q)%Z;lia)) _). intros a3 Out.
 rewrite N2Nat.id in Out. cbn [growF endGrowth trainFront] in Out. apply reads_here. exists (KV,rN rest),(w+top+P1+5).
 split;[intros _;exact Cn|]. split;[clear - Near;unfold P1;cbn;lia|]. cbn [fst snd].
 match type of Out with frontAt _ _ _ ?n _ _ => replace (2*(w+top+P1+5)+x) with n by lia end. exact Out.
Qed.
(* From every front the gap behind a short word pays for its wake,
   or the word goes down to a rung in front of an older word. *)
Definition shortPays P p (v:option N) (g:N) := forall o,
 ranged (Pnx P) (wordRest o p g) \/ v<>None /\ exists w,onRung (train_size o p) p w g.
(* Behind a marker of last digit 0 a register reads the short word of a fall and then the older word, if there is one. With room the two are ordinary
   objects. *)
Lemma fall_leads Q P e p z b : Pnx P<=Q -> ranged Q e -> rN e=0 -> 2<=p<=2*P+2 -> match b with None=>True | Some g=>forall t,paid t P g end ->
 shortPays P p b z -> leads Q enters enters (gapMark e::Word p z::older P b).
Proof.
 intros Sz G Zero Pp Old Ready. apply (leads_cons _ _ (fun st=>enters st /\ kind (contact (fst st) (snd st))=KE)).
 { apply mark_one;[exact G|]. intros [fr c] D d H. unfold enters in *. cbn [fst snd] in *.
   destruct fr,c as [|[|c]];unfold markRes,residue in H;rewrite Zero in H;cbn [markFront];try (subst d;split;[discriminate|reflexivity]).
   - contradiction (D eq_refl eq_refl).
   - split;[discriminate|]. unfold contact. destruct (Nat.even d) eqn:E;[reflexivity|].
     rewrite <-Nat.negb_odd in E. apply Bool.negb_false_iff,Nat.odd_spec in E as [m E]. lia. }
 intros r w x [fr c] s T (D & K).
 enough (Go:leads Q (eq (fr,c)) enters (Word p z::older P b)) by exact (Go r w x _ s T eq_refl). clear r w x s T.
 destruct (Ready (gapOpened fr c)) as [Room|(Wn & j & CB)];[|destruct b as [sv|];[exact (rung_pair fr Q P p j z sv c Sz (proj2 Pp) Old CB D K)|contradiction]].
 apply (leads_cons _ _ (fun st=>fst st=K1)).
 - apply word_one;[unfold Pnx in Sz;lia|]. intros st <-. split;[exact D|].
   split;[exact (ranged_up _ _ _ Sz Room)|]. unfold leaveF. rewrite K. reflexivity.
 - destruct b as [sv|];[|apply leads_nil;intros [f c1] F V1;cbn in F,V1;congruence]. apply (old_one _ _ _ _ _ Sz Old).
   intros [f c1] F. cbn [fst] in F. subst f. split;[discriminate|intros c2 C2 _;exact C2].
Qed.
(* At phase n, the slot has taken (1+n)/2 additional saved markers.
   Counting them with the slot recovers one gap and n turns of width P+3. *)
Lemma tail_cells P v : let n:=phaseR v in
 cellsOf (slotList P v)+(1+n)/2=1+n*(P+3) /\ cellsOf (slotList P v)<=3*P+8.
Proof. destruct v as [[g|G] [b|]];cbn;lia. Qed.
(* What a visitor reads of a slot that obeys the law (slotOK): its first gap, and what stands behind it. *)
Lemma slot_follows P v : 2<=P -> readBounds P v ->
 ranged (Pnx P) (slotEndGap v) /\ ranged (Pnx P) (slotHead P v) /\ rN (slotHead P v)<>0 /\ follows (Pnx P) (slotTail P v).
Proof.
 intros L (Cap & Old). destruct v as [a b]. cbn [snd] in Old,Cap.
 pose proof (ranged_up (slotSize P b) (Pnx P) _ ltac:(destruct b;unfold slotSize,Pnx;lia) Cap) as Gap.
 pose proof (proj1 Old) as Digit. split;[exact Gap|]. destruct a as [g|g];cbn [slotEndGap slotHead slotTail fst snd] in *;[|exact (conj Gap (conj Digit (follows_older _ _ b Old)))].
 split;[exact (six_bound P (Pnx P) ltac:(unfold Pnx;lia))|]. rewrite (six_res P:rN (sixGap P)=2). split;[discriminate|].
 apply (follows_train (Pnx P));[unfold Pnx;lia|exact Gap|exact Digit|exact (follows_older _ _ b Old)].
Qed.
(* The whole slot, including its first marker. Every turn adds P+3 cells. *)
Definition slotAfter P v n l := follows (Pnx P) l /\ cellsOf l=n*(P+3)+cellsOf (slotList P v).
Lemma paid_slot P v : 2<=P -> readBounds P v -> slotAfter P v 0 (slotList P v).
Proof.
 intros L W. destruct (slot_follows P v L W) as (_ & Rg & _ & Next).
 exact (conj (follows_mark (Pnx P) _ _ Rg Next) eq_refl).
Qed.
(* At the tenth visit the lower row carries the new arrival u: five markers, a slot with its fee y and the older word g, and the loose row.
   Every gap has its range, and the last digit of the fee tells that the word follows. *)
Definition holdAt P w : Prop := let C:=Pnx P in exists gs y g u,w=(marksOf gs++[gapMark (sixGap P);Trn P y])++Word (2*P+3) g::singleton C u /\ (N.to_nat 240<=P)%nat /\
 length gs=5 /\ Forall (ranged P) gs /\ ranged (2*P+3) y /\ oldAt P y (Some g) /\ ranged (2*C+1) u.
(* A TURN ON LISTS. In front of the list L the register turns, and what it leaves can be read from scale Q and has n cells. First for a register of size q at
   the price Y with the mark m: a later contact can still change this mark, so the list begins with it. Then for a register that brings the amount x. Above AP
   it loses a size, or dies, before the first marker, and so leaves the gap of six first. *)
Definition slot_turned Q q Y m L n := exists l, follows Q l /\ cellsOf l=n /\
 forall X w R c, stands q Y m (pushMark X w) (tapeOf L R) c -> c -[tm]->+ ready X ([S0]^^(N.to_nat w) *> tapeOf l R).
Definition turns Q P x L n := exists l, (follows Q l /\ cellsOf l=n /\ forall R,turnsTo P x (tapeOf L R) (tapeOf l R)) /\
 ((AP P<x)%Z -> exists a,l=gapMark (sixGap P)::a /\ follows Q a).
(* A turn that leaves the mark m as a gap. *)
Lemma turn_behind Q q Y m L n l : ranged Q m -> follows Q l -> S (cellsOf l)=n ->
 (forall R,turnsTo q (priceOf q Y) (tapeOf L R) (tapeOf l R)) -> slot_turned Q q Y m L n.
Proof.
 intros Rm Fits Size Turn. exists (gapMark m::l). split;[exact (follows_mark _ _ _ Rm Fits)|]. split;[exact Size|].
 intros X w R c St. refine (progress_evstep_trans _ _ _ _ (Turn R m _ c _) (way_back [m] X w _)). rewrite priceOf_twice. exact St.
Qed.
(* A register that pays the toll of its size q stays as a train. *)
Lemma toll_list Q q z L : 2<=q<=Q -> (tollL q<=z)%Z -> let g:=Z.to_N (z-tollL q) in ranged Q g -> rN g<>0 -> follows Q L ->
 follows Q (Trn q g::L) /\ cellsOf (gapMark (sixGap q)::Trn q g::L)=q+3+cellsOf L /\
 forall R,turnsTo q z (tapeOf L R) (tapeOf (gapMark (sixGap q)::Trn q g::L) R).
Proof.
 intros Sz Pay g G D F. split;[apply follows_train;[lia|exact G|exact D|exact F]|]. split;[change (S (q+2+cellsOf L)=q+3+cellsOf L);lia|].
 intro R. exact (toll_turn q z _ ltac:(lia) ltac:(lia)).
Qed.
(* A lost size leaves its marker of six in front of what the smaller register leaves. What is owed at the toll stays the same. *)
Lemma drop_turn q x L l : (0<=x)%Z ->
 (forall R,turnsTo q (x-tollL (S q)+tollL q) (tapeOf L R) (tapeOf l R)) ->
 forall R,turnsTo (S q) x (tapeOf L R) (tapeOf (gapMark (sixGap (S q))::l) R).
Proof.
 intros X0 Turn R m X c C. destruct (drop_size (K:=q) (y:=priceOf (S q) x) ltac:(rewrite priceOf_twice;exact X0) C) as (c1 & Go & D).
 refine (evstep_progress_trans _ _ _ _ Go (progress_evstep_trans _ _ _ _ (Turn R _ _ c1 _) (way_back [sixGap (S q)] X m _))).
 replace (priceOf q _) with (priceOf (S q) x+2*p4 (S (S q)))%Z;[exact D|].
 pose proof (Lp_Z (S q)). unfold priceOf,tollL. rewrite Lp_S in *. lia.
Qed.
(* THE FIRST DESCENT. Below the toll a register loses sizes until it lands, in front of anything. It owes as much at K as it did at P, and takes the first
   marker there. So it is enough to know how it turns behind this marker. *)
Theorem lands_below f P x : adicAt f P x -> (6<=x)%Z -> let gap:=(2*p4 f)%Z in
 (gap<=x-tollL P)%Z \/ (2*gap<=tollL P-x)%Z /\ exists K, f<=K<=P /\
  let z:=(x-tollL P+tollL K)%Z in (6<=z<=AP K+1)%Z /\
  forall Q H L n,P<=Q -> (6*LpN K<=H)%N ->
   slot_turned Q K (priceOf K (pastGap K H z)) (markGap K z) L (K+n) -> turns Q P x (gapMark H::L) (P+n).
Proof.
 intros Ad X6 gap. pose proof (odd_digits f P x Ad) as O. destruct Ad as (((R & F6 & F3) & Lin & Sq) & B & Dv & Db & Bb).
 pose proof (stop_size f P P (x+bias P) ltac:(lia) ltac:(exists B;split;[exact Dv|lia])) as Gap.
 replace (8*aL P-(x+bias P))%Z with (tollL P-x)%Z in Gap by (unfold tollL;lia).
 pose proof (toll_rest P) as U. pose proof (four_pos P) as Xp.
 destruct Gap as [Pay|(Due & Land)];[left;unfold gap;lia|right]. split;[unfold gap;lia|].
 assert (Stop:exists K,f<=K<=P /\ (6<=x-tollL P+tollL K<=AP K+1)%Z /\ (K=P -> (x<=AP P)%Z)).
 { destruct (Z_le_gt_dec x (AP P)) as [Small|Big];[exists P;lia|].
   destruct (Land ltac:(unfold AP in Big;lia)) as (K & Kb & V). exists K. pose proof (toll_rest K). split;[exact Kb|]. split;[lia|intros ->;lia]. }
 clear Land. destruct Stop as (K & Kb & Rg & Same). exists K. split;[exact Kb|]. split;[exact Rg|]. intros Q H L n Up Fit (l & Fits & Size & Turn).
 pose proof (drop_lands P K x ltac:(lia) ltac:(lia) O Rg) as Ld. set (d:=(tollL P-x)%Z) in *.
 assert (Fall:forall j,K+j<=P -> (6<=tollL (K+j)-d)%Z /\ exists a,(follows Q a /\ cellsOf a=K+j+n /\ forall R,turnsTo (K+j) (tollL (K+j)-d) (tapeOf (gapMark H::L) R) (tapeOf a R)) /\
   (0<j -> exists b,a=gapMark (sixGap (K+j))::b /\ follows Q b)).
 { induction j as [|j IH];intro J.
   - rewrite Nat.add_0_r. split;[unfold d;lia|]. exists l. split;[|lia]. split;[exact Fits|]. split;[exact Size|]. intros R0 m X c C.
     replace (tollL K-d)%Z with (x-tollL P+tollL K)%Z in C by (unfold d;ring).
     destruct (meet (P:=K) (H:=H) ltac:(lia) Ld Fit C) as (c1 & Go & S1). exact (evstep_progress_trans _ _ _ _ Go (Turn _ _ R0 _ S1)).
   - destruct (IH ltac:(lia)) as (Pos & a & (Good & Len & Go) & _). pose proof (toll_up (K+j)). rewrite Nat.add_succ_r. split;[lia|]. exists (gapMark (sixGap (S (K+j)))::a).
     split;[|intros _;exists a;exact (conj eq_refl Good)]. split;[exact (follows_six (S (K+j)) Q a ltac:(lia) Good)|]. split;[change (S (cellsOf a)=S (K+j)+n);lia|].
     apply drop_turn;[lia|]. intro R0.
     replace (_-_+_)%Z with (tollL (K+j)-d)%Z by ring. exact (Go R0). }
 destruct (Fall (P-K) ltac:(lia)) as (_ & a & Ends & First). replace (K+(P-K)) with P in * by lia. replace (tollL P-d)%Z with x in Ends by (unfold d;ring).
 exists a. split;[exact Ends|]. intro A. apply First. destruct (Nat.eq_dec K P) as [E|N];[specialize (Same E)|];lia.
Qed.
(* A DEATH ABOVE AP, in a kept row, the trail included, and at the slot of an unpaid visit. A price x above AP stands in front of the gaps gs, and has settled
   last digits. From the toll on it dies in full. Below the toll it dies in the first gap H, which holds what x lacks and has a last digit other than 0. *)
Definition headOn f P Q x gs := adicAt f P x /\ (AP P<x<=tollL P+64*p4 P)%Z /\
 (P<=Q /\ Forall (ranged Q) gs) /\ ((x<tollL P)%Z -> exists H r,gs=H::r /\ (18+4*(tollL P-x)<=Z.of_N H)%Z /\ rN H<>0).
Theorem head_turn f P Q x gs : headOn f P Q x gs -> turns Q P x (marksOf gs) (P+(3+length gs)).
Proof.
 intros (Ad & (Lo & Top) & (PQ & G) & First). destruct (proj1 Ad) as ((Rg & Floor & _) & Enough & _).
 unfold AP in Lo. pose proof (A_big P Rg) as Pay. pose proof (bias_bounds P) as Bound.
 destruct (lands_below f P x Ad ltac:(lia)) as [T|(T & K & Kb & (Z6 & Cap) & Turn)].
 - pose proof (odd_digits f P x Ad). pose proof (bias_four P ltac:(lia)).
   destruct (toll_list Q P x (marksOf gs) ltac:(lia) ltac:(lia) ltac:(apply (ranged_up _ _ _ PQ);unfold ranged;lia) ltac:(unfold tollL in *;rewrite rN_not;lia)
     (follows_gaps _ _ G)) as (Fits & Size & Go).
   eexists. split;[split;[exact (follows_six P Q _ ltac:(lia) Fits)|]|intros _;eexists;exact (conj eq_refl Fits)].
   split;[rewrite Size,cellsOf_marks;lia|exact Go].
 - destruct (First ltac:(lia)) as (H & r & -> & Room & Digit). inversion G as [|? ? Hg Tail];subst. unfold ranged in Hg.
   set (z:=(x-tollL P+tollL K)%Z) in *. pose proof (toll_rest K) as Lower. pose proof (Lp_ge K).
   assert (Left:(pastGap K H z-tollL K=Z.of_N H-4*(tollL P-x)-12)%Z) by (clear;unfold pastGap,z;lia).
   destruct (toll_list Q K (pastGap K H z) (marksOf r) ltac:(lia) ltac:(lia) ltac:(rewrite Left;unfold ranged;lia)
     ltac:(rewrite Left,gap_res by lia;exact Digit) (follows_gaps _ _ Tail)) as (Fits & Size & Go).
   apply (Turn Q H (marksOf r) _ PQ ltac:(clear - Lower Cap Room;unfold z in *;lia)). eapply turn_behind;[|exact (follows_six K Q _ ltac:(lia) Fits)| |].
   + clear - Cap Room Hg T Enough Lo Bound Rg PQ. unfold ranged,markGap,z in *. lia.
   + rewrite Size,cellsOf_marks. cbn [length]. lia.
   + intro R. rewrite priceOf_twice. exact (Go R).
Qed.

(** ** slot_above: A visit that its price does not pay turns in the slot, at any price with settled last digits, and leaves a list that the next register
   reads. *)
Local Open Scope Z_scope.
(* The correction of a fee only depends on the last digits of its
   two prices. They may have different corrections U and V. *)
Definition clearFee f P g := forall E,(p4 (f+3) | 15*E+76) -> restsAt f (2*P+2) (Z.of_N g-12-E).
(* What the cut asks of a slot besides its law: a fee in front of an older word has settled last digits. *)
Definition finds f P (v:slot) := match v with (WithTrain g,Some _)=>clearFee f P g | _=>True end.
Lemma cost_clear f P u v : 0<=u -> 0<=v ->
 adicAt f P u -> adicAt f P v -> clearFee f P (train_cost P u v).
Proof.
 intros U V (((Rg & F6 & Fh) & _ & Sq) & A & Du & A3 & Au) (_ & B & Dv & B3 & Bu).
 pose proof (train_price P u v Rg U V) as Fe. cbv zeta in Fe.
 intros E De. exists (A+4*B+30). split;[|lia].
 replace (15*_+_) with (p4 P*(4096*p4 P+1920*(u+bias P)-480)+(15*(u+bias P)+A)+4*(15*(v+bias P)+B)-(15*E+76)) by lia.
 apply Z.divide_sub_r;[|exact De]. apply Z.divide_add_r;[apply Z.divide_add_r;[apply Z.divide_mul_l,p4_div;lia|exact Du]|apply Z.divide_mul_r;exact Dv].
Qed.
(* At a negative price the register may pay the toll. Then it stays as a train of size q with this gap. *)
Lemma whole_fall q T : priceOf q T-tollL q= -T-8*aL q-6.
Proof. unfold priceOf,tollL. lia. Qed.
(* Or it is the fresh one of the next lower size, in front of a dropped marker. *)
Lemma fresh_price q T : AP q+2-priceOf q T=T+2*p4 (S q).
Proof. unfold priceOf,AP. rewrite fourS. lia. Qed.
Lemma fresh_clock p y t n q T : (1<=q)%nat -> clock p y t n q T ->
 30*p4 (S q)<distance n T -> clock p y t n (q-1) (T+2*p4 (S q)).
Proof.
 intros H (Sum & Pos & E) Next. unfold clock,distance in *. replace (S (q-1)) with q by lia. rewrite (fourS q) in *. repeat split;lia.
Qed.
Local Open Scope nat_scope.
(* At a crossing V<=30 times 4^(q+1). The total q+n is at most 2P,
   so the resulting short word costs less than 256 times 4^(2P). This one bound on the value of
   the child pays the fee, fits the token, and leaves enough for the next wake. *)
Theorem crossing f P q g w n T : floorOf P f -> (slotFloor P w<=Z.of_N g<=64*p4 (Pnx P))%Z ->
 finds f P (WithTrain g,w) -> stripHalted f P q n T ->
 crosses n q (T+2*p4 (S q)) -> let rest:=(Z.of_N g-4-shortCost q n T)%Z in
 let token:=Z.to_N (shortToken n T) in (4+shortCost q n T<=Z.of_N g)%Z /\
 rN token=0 /\ ranged (Pnx P) token /\ shortPays P (q+n+2) w (Z.to_N rest).
Proof.
 intros ((Rg & F2 & Fh) & _) (Gl & Gu) Clear St Cross rest token. pose proof (even_value n T) as Ev.
 set (E:=shortE n T) in *. set (p:=q+n+2) in *. set (B:=(Z.of_N g-12-E)%Z).
 pose proof (A_big P Rg) as Big.
 assert (Value:(0<=15*E<=3840*(p4 P*p4 P))%Z).
 { clear - St Cross Ev. destruct St as (N & Price & _). unfold priceOf in Price.
   destruct Cross as (_ & _ & _ & _ & Bounds). pose proof (bias_bounds q). pose proof (four_pos n).
   assert (D:(3<=distance n T<=30*p4 (S q))%Z) by (unfold distance;lia).
   pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 n) ltac:(lia) (proj2 D)) as Up. rewrite fourS in Up.
   pose proof (compare_p4 (n+q) (P+P) ltac:(lia)) as Cap. rewrite !p4plus in Cap. lia. }
 assert (Token:rN token=0 /\ ranged (Pnx P) token).
 { clear - Value St. destruct St as (_ & _ & Bal & T4). pose proof (compare_p4 P (P+P) ltac:(lia)) as L. rewrite p4plus in L.
   pose proof (compare_p4 (P+P+3) (Pnx P) ltac:(unfold Pnx;lia)) as Limit. rewrite !p4plus in Limit. change (p4 3) with 64%Z in Limit.
   pose proof (L_A n). unfold token,shortToken,balance,E,shortE in *. split;[unfold rN|unfold ranged];lia. }
 assert (Size:P+2<=p<=2*P+2) by (pose proof (proj1 St);unfold p;lia).
 assert (Eq:(rest+Tthr (S p)=B+6)%Z) by (clear - rest p B;unfold rest,shortCost,B,E,p;lia).
 assert (Lo:(256*(p4 P*p4 P)+p4 P<=Z.of_N g)%Z) by (destruct w;cbn [slotFloor] in Gl;lia).
 pose proof (Tthr_range (S p)) as Th.
 assert (Pos:(5*Z.of_nat p+8<=rest)%Z) by (clear - Lo Value Big Th Eq Size;unfold B in Eq;lia).
 split;[clear - Pos;unfold rest in Pos;lia|]. split;[exact (proj1 Token)|]. split;[exact (proj2 Token)|]. intro t.
 set (k:=train_size t p). pose proof (size_near t p:p-1<=k<=p) as N.
 pose proof (room_next p k ltac:(clear - N Size;lia)) as Need.
 assert (Pay:(8*aL k+4<=B)%Z -> ranged (Pnx P) (wordRest t p (Z.to_N rest))).
 { clear - Pos Gu Eq Need Value. unfold wordRest,ranged. fold k. unfold B in *. lia. }
 destruct w as [gf|].
 - (* Since n>f, 32 times 4^n contains the whole modulus. *)
   assert (Div:(p4 (f+3) | 15*E+76)%Z).
   { replace (15*E+76)%Z with (2*distance n T*p4 (n+2))%Z by (clear - Ev;rewrite p4plus;change (p4 2) with 16%Z;lia).
     apply Z.divide_mul_r,p4_div. pose proof (proj1 St). lia. }
   destruct (stop_size f (2*P+2) k B ltac:(clear - F2 Fh Size N;lia) (Clear E Div)) as [Paid|(_ & Stop)].
   + left. apply Pay. clear - Paid F2. pose proof (compare_p4 1 f ltac:(lia)). change (p4 1) with 4%Z in *. lia.
   + right. split;[discriminate|]. destruct (Stop ltac:(clear - Pos Eq Th;lia)) as (w & Range & Band).
     exists w. clear - Range F2 Band Pos Need Eq. unfold onRung,rungValue. fold k. split;[lia|]. split.
     * pose proof (cost_range 2 p). pose proof (cost_range 3 p). lia.
     * lia.
 - left. apply Pay. clear - N Size Gl Value Big. cbn [slotFloor] in Gl.
   pose proof (Lp_Z k). pose proof (compare_p4 (S k) (P+P+3) ltac:(lia)) as Bound.
   rewrite !p4plus in Bound. change (p4 3) with 64%Z in Bound. unfold B. lia.
Qed.
(* THE FALL THROUGH THE TRAIN. In front of the last n markers stands a register of size q at the price T, with the mark m. It turns, and what it leaves
   can be read and has q + n + 6 cells in front of the older word. This one statement goes through the whole fall: a contact trades a marker for a size, and
   a drop trades a size for a marker on the way back. *)
Section Fall.
Variables (f P:nat) (y:Z) (g:N) (b:option N).
Hypotheses (Ad:adicAt f P y) (Top:(offset P y<=32*p4 P)%Z) (Ok:slotOK P (WithTrain g,b)) (Fee:finds f P (WithTrain g,b)).
Let Up : P<=Pnx P. Proof. unfold Pnx. lia. Qed.
Local Notation turnsHere q n T m := (slot_turned (Pnx P) q T m (Trn n g::older P b) (q+n+6+cellsOf (older P b))).
(* THE END. The price pays the toll, or it crosses what is left of the train. *)
Lemma fall_ends q n T m : ranged P m -> (4<= -T-8*aL q-6 \/ distance n T<=30*p4 (S q))%Z -> stripHalted f P q n T -> turnsHere q n T m.
Proof.
 intros Rm End St. destruct (proj1 Ad) as ((Rg & F6 & _) & _). destruct (slot_follows P _ ltac:(lia) (proj2 Ok)) as (Gap & _).
 destruct Ok as (Wide & _ & Old). cbn [slotEndGap fst snd] in *.
 pose proof (fun l Fits Size => turn_behind (Pnx P) q T m (Trn n g::older P b) (q+n+6+cellsOf (older P b)) l (ranged_up _ _ _ Up Rm) Fits Size) as Ends.
 pose proof St as (N & Rs & Bal & T4). destruct End as [Whole|Near].
 - (* The price pays the toll: the register stays as a train. Its gap has the last digit 2. *)
   pose proof (whole_fall q T) as Rest. pose proof (compare_p4 P (Pnx P) ltac:(unfold Pnx;lia)) as Wider.
   destruct (toll_list (Pnx P) q (priceOf q T) (Trn n g::older P b) ltac:(unfold Pnx;lia) ltac:(lia)
     ltac:(clear - Wider Bal Whole Rest;rewrite Rest;unfold balance in Bal;unfold ranged;lia)
     ltac:(clear - T4 Whole Rest;rewrite Rest;unfold rN;lia)
     ltac:(apply follows_train;[unfold Pnx;lia|exact Gap|exact (proj1 Old)|exact (follows_older P g b Old)])) as (Fits & Size & Go).
   apply (Ends _ (follows_six q (Pnx P) _ ltac:(unfold Pnx;lia) Fits));[rewrite Size|exact Go]. change (cellsOf (Trn n g::?l)) with (n+2+cellsOf l). lia.
 - (* It crosses the train and freezes behind it as the shorter child, with a token of last digit 0. The word has q+n+2 cells. *)
   assert (Cross:crosses n q (T+2*p4 (S q))).
   { clear - F6 N Near Rs T4. unfold distance in Near. split;[lia|]. split;[lia|]. split;[rewrite <-fresh_price;lia|].
     split;[apply Z.even_spec;exists (T/2+p4 (S q))%Z|];lia. }
   destruct (crossing f P q g b n T (proj1 Ad) (conj Wide (proj2 Gap)) Fee St Cross) as (Pays & T0 & Tk & Ready).
   set (rest:=Z.to_N (Z.of_N g-4-shortCost q n T)) in *.
   pose proof (fun l R => fresh_fall g l R Cross (proj1 Gap)) as Leave. unfold exitRow in Leave. rewrite short_exit in Leave.
   replace (shortE n T-(T+2*p4 (S q))+6*aL q+2*aL n+8)%Z with (shortToken n T) in Leave
     by (unfold shortToken,balance;pose proof (Lp_Z q);lia).
   pose proof (fun l R => leaves_walk (N.to_nat rest) (Leave l R) ltac:(unfold rest,spill;unfold shortCost in *;replace (q+n+3) with (S (q+n+2)) by lia;lia)) as Go.
   apply (Ends (gapMark (Z.to_N (shortToken n T))::Word (q+n+2) rest::older P b)).
   + intros Q Sz. apply fall_leads;[exact Sz|exact (ranged_up _ _ _ Sz Tk)|exact T0|lia|exact (proj2 Old)|exact Ready].
   + change (S (1+(q+n+2+2+cellsOf (older P b)))=q+n+6+cellsOf (older P b)). lia.
   + intro R. change (tapeOf (gapMark _::_) R) with (trailR [Z.to_N (shortToken n T)] (WOv (S (q+n+2)) *> [S0]^^(N.to_nat rest) *> tapeOf (older P b) R)).
     apply turn_at. intros X L c C.
     replace (S (q+n+2)) with (q+n+3) by lia. rewrite Z_N_nat.
     pose proof (brings_fresh (P:=q) (r:=priceOf q T) (proj1 (proj2 Cross)) ltac:(lia) C) as First. rewrite fresh_price in First. exact (evstep_progress_trans _ _ _ _ First (proj2 (Go _ _))).
Qed.
(* THE WAY TO THE END. While the clock is negative a size is dropped, else the next marker is taken. A contact raises the mark by 3 Y. A drop leaves the
   mark. *)
Theorem fall_turns : forall q n t Y m, f+t<=q<=P+t -> clock P y t n q Y -> f<n ->
 (6<=Z.of_N m)%Z -> (balance n Y (Z.of_N m)<=64*p4 P)%Z -> turnsHere q n Y m.
Proof.
 intros q n. destruct (proj1 Ad) as ((P5 & F6 & _) & M & _).
 (* A drop spends a size. A contact trades one marker for one size. *)
 remember (q+2*n) as fuel eqn:E. revert q n E.
 induction fuel as [|fuel IH];intros q [|n] E t Y m Q C Hn Low Cap;try lia.
 pose proof (proj1 C) as Sum.
 destruct (clear_of_zero f P y Ad t (S n) q Y Top (proj1 Q) C) as ([(N0 & Alt)|(Pos & Left)] & T4).
 - unfold marginSize in N0. unfold balance in Cap.
   assert (Rs:(6<=priceOf q Y)%Z) by (clear - N0 Q Sum;pose proof (bias_bounds q);unfold priceOf;lia).
   assert (Here:ranged P m) by (clear - Cap Low N0;unfold ranged;lia).
   assert (End:(4<= -Y-8*aL q-6 \/ distance (S n) Y<=30*p4 (S q))%Z \/ (f+t<q /\ (30*p4 (S q)<distance (S n) Y)%Z))
     by (clear - Alt;lia).
   destruct End as [Done|(More & Next)].
   + apply (fall_ends q (S n) Y m Here Done). unfold stripHalted,balance. clear - Q N0 Rs Low Cap T4 Hn Sum. repeat split;assumption || lia.
   + destruct q as [|q];[lia|]. pose proof (four_pos (S q)) as PosQ. pose proof (Lp_Z (S q)) as Size.
     pose proof (fresh_clock P y t (S n) (S q) Y ltac:(lia) C Next) as C1. replace (S q-1) with q in C1 by lia.
     destruct (IH q (S n) ltac:(clear - E;lia) t _ (6*LpN (S q))%N ltac:(clear - Q More;lia) C1 Hn
       ltac:(rewrite fourS in Size;clear - PosQ Size;lia) ltac:(unfold balance;clear - Cap Low Size;lia)) as (l & Fits & Len & Run).
     apply (turn_behind _ (S q) Y m (Trn (S n) g::older P b) (S q+S n+6+cellsOf (older P b)) l (ranged_up _ _ _ Up Here) Fits ltac:(lia)).
     intros R w X c St. rewrite priceOf_twice in St. destruct (drop_size (K:=q) (y:=Y) ltac:(clear - Rs;lia) St) as (c1 & Go & S2). exact (evstep_progress_trans _ _ _ _ Go (Run _ _ R _ S2)).
 - set (m1:=Z.to_N (Z.of_N m+3*Y)). assert (M1:(Z.of_N m1=Z.of_N m+3*Y)%Z) by (unfold m1;clear - Low Pos;lia).
   destruct (IH (S q) n ltac:(clear - E;lia) (S t) _ m1 ltac:(clear - Q;lia) (next_clock _ _ _ _ _ _ C) ltac:(lia)
     ltac:(clear - Low Pos M1;lia)
     ltac:(clear - Cap M1;unfold balance in *;pose proof (Lp_Z n);pose proof (L_A (S n));lia)) as (l & Fits & Len & Run).
   exists l. split;[exact Fits|]. split;[clear - Len;lia|].
   intros X w R c Sd. assert (W:(4*p4 f<=p4 (S n))%Z) by (rewrite <-fourS;apply compare_p4;lia).
   pose proof (Lp_Z n) as SL.
   assert (Even:Z.odd Y=false) by (clear - T4;rewrite Zodd_mod;apply Zeq_bool_false_iff || (destruct (Zeq_bool (Y mod 2) 1) eqn:O;[apply Zeq_bool_eq in O;lia|reflexivity])).
   destruct (marker_contact (M:=q) (Y:=Y) (6*LpN n) m1 ltac:(split;[exact Pos|];split;[clear - W SL M P5;lia|rewrite Even;discriminate]) Sd ltac:(rewrite Even;lia)) as (c1 & Go & S1).
   rewrite Even in S1. replace (4*Y-2+0-Z.of_N (6*LpN n))%Z with (4*Y-2*p4 (S n))%Z in S1 by (clear - SL;lia).
   exact (evstep_progress_trans _ _ _ _ Go (Run _ _ R _ S1)).
Qed.
End Fall.
(* THE TURN OF AN UNPAID VISIT. In front of a bare gap the register dies as a head does in front of its markers (headOn). In front of a train it loses
   sizes until it lands, if the price is above AP, and takes the marker of the slot. Then its price is even, the clock runs, and it falls.
   However it turns, the next register can read the list that it leaves, and this has P + 3 cells more than the slot. *)
Theorem unpaid_slot f P y v : adicAt f P y -> (y<tollL P)%Z ->
 (352*p4 P<15*chargeAt P y)%Z -> (added v=1%nat -> AP P<y)%Z -> slotOK P v -> finds f P v ->
 exists l,(forall R,turnsTo P y (tapeOf (slotList P v) R) (tapeOf l R)) /\ slotAfter P v 1 l.
Proof.
 intros Ad Below Start Bare Ok At. destruct (proj1 Ad) as ((Rg & F6 & F3) & _). destruct (slot_follows P v ltac:(lia) (proj2 Ok)) as (_ & Rn & Digit & Next).
 assert (Up:P<=Pnx P) by (unfold Pnx;lia). pose proof (L_A P). pose proof (bias_bounds P). destruct v as [[g|g] b].
 2:{ destruct (head_turn f P (Pnx P) y [g]) as (l & (Fits & Cells & Turn) & _).
   { specialize (Bare eq_refl). split;[exact Ad|]. split;[pose proof (four_pos P);lia|]. split;[exact (conj Up (Forall_cons _ Rn (Forall_nil _)))|].
     intros _. exists g,(@nil N). split;[reflexivity|]. split;[|exact Digit]. destruct Ok as (Wide & _). cbn [roomy] in Wide.
     pose proof (unit_low P b). unfold AP,tollL in *. lia. }
   exists (l++older P b). split;[intro R;rewrite tapeOf_app;exact (Turn _)|]. split;[exact (follows_app _ _ _ Fits Next)|].
   change (cellsOf (l++older P b)=1*(P+3)+S (cellsOf (older P b))). rewrite cellsOf_app,Cells. cbn [length]. lia. }
 destruct (A_big P Rg) as [Big _].
 unfold chargeAt in Start. assert (Top:(offset P y<=32*p4 P)%Z) by (unfold offset;unfold tollL in Below;lia).
 destruct (lands_below f P y Ad ltac:(lia)) as [Pay|(_ & K & Kb & (Z6 & Cap) & Turn)];[pose proof (four_pos f);lia|].
 set (z:=(y-tollL P+tollL K)%Z) in *. pose proof (bias_bounds K). pose proof (L_A K).
 pose proof (four_pos K). assert (Near:K=P \/ (4*p4 K<=p4 P)%Z) by (destruct (Nat.eq_dec K P);[now left|right;rewrite <-fourS;apply compare_p4;lia]).
 assert (Fit:(6*LpN K<=sixGap P)%N) by (unfold sixGap;destruct Near as [->|Near];lia).
 set (m:=markGap K z) in *. set (Y:=priceOf K (pastGap K (sixGap P) z)).
 assert (M:(Z.of_N m=3*(tollL P-y)+12)%Z) by (clear - Below;unfold m,markGap,z;lia).
 assert (Amount:(Y=26*aL P-4*(y+bias P)-2+32*p4 K-32*aL K)%Z) by (clear;pose proof (L_A K);pose proof (L_A P);unfold Y,pastGap,z,priceOf,tollL,sixGap;lia).
 assert (C:clock P y 0 P K Y).
 { split;[reflexivity|]. rewrite Amount. unfold distance,offset. change (p4 1) with 4%Z. rewrite (fourS K). split.
   - clear - Start Z6 Near H H0 H1 H2 H3. unfold z,tollL in Z6. destruct Near as [->|Near];lia.
   - clear - H H2. lia. }
 destruct (Turn (Pnx P) (sixGap P) (Trn P g::older P b) (P+6+cellsOf (older P b)) Up Fit) as (l & Read & _).
 { rewrite !Nat.add_assoc. apply (fall_turns f P y g b Ad Top Ok At K P 0 Y m);[clear - Kb;lia|exact C|clear - F3;lia|clear - M Below;rewrite M;lia|].
   clear - M Amount Below Fit H H0 H1 H2 H3;rewrite M;unfold balance,z,tollL,sixGap in *;lia. }
 exists l. split;[exact (proj2 (proj2 Read))|]. split;[exact (proj1 Read)|]. rewrite (proj1 (proj2 Read)). destruct b;cbn;lia.
Qed.

(** ** row_read_back: A register that comes back reads a row at any date, with its slot, and then the rows below it. *)
Local Open Scope sym_scope.
(* A row with z saved markers can make its turn at the date v by itself
   if the price behind them reaches the toll. *)
Definition canKeep d r v z := z<=v/2 /\ (tollL (dP d)<=valueAt d r v z)%Z.
(* A slot including the first turn holds at most four turns of P+3 cells. Only this end of a row needs the
   size of the next row; what stands in front of it is read at the size P.
   At every date j from the cut u on, z markers precede the list l left by the turns and the slot. *)
Section Read.
Variables (d:ldat) (r:Z) (u o:nat).
Local Notation P := (dP d).
Definition readable l := exists a b,l=a++b /\ follows P a /\ follows (Pnx P) b /\ cellsOf b<=4*(P+3).
Lemma read_more a l : follows P a -> readable l -> readable (a++l).
Proof.
 intros Paid (c & b & -> & Front & Slot). exists (a++c),b. rewrite app_assoc. exact (conj eq_refl (conj (follows_app P a c Paid Front) Slot)).
Qed.
(* At the start of the last block, date 1+2o, the row has o markers and one gap.
   Every visit adds P+3 cells. The later list needs no record of the slot. *)
Definition rowList j z l := pricesFit d r j z /\
 cellsOf l+z+(1+2*o)*(P+3)=1+o+j*(P+3) /\
 readable l.
(* After the first turn a known gap stands in front of a readable list. *)
Definition exposed j z l := z=wideMarker d r j /\ exists w,l=gapMark (sixGap P)::w /\ readable w.
(* Past the affordable markers the head takes its turn. Its price pays
   the toll one visit later, whatever the tape behind it. *)
Definition makesTurn j z l := (rowIn d r j<=64*p4 P)%Z -> let h:=wideMarker d r j in let x:=valueAt d r j h in
 exists l',rowList (S j) h l' /\ (tollL P<=3*x)%Z /\ (u<j -> exposed j h l') /\
 forall T,exists A,rowTape d r j z l T=trailR (passGaps d r j h) A /\ turnsTo P x A (tapeOf l' T).
Lemma whole_list j z l : rowList j z l ->
 let L:=marksOf (passGaps d r j z)++l in follows (Pnx P) L /\ cellsOf L=z+cellsOf l.
Proof.
 intros (Fit & _ & a & b & -> & Front & Slot & _) L. unfold L. rewrite cellsOf_app,cellsOf_marks,(proj1 Fit). split;[|reflexivity].
 assert (Up:forall l,follows P l -> follows (Pnx P) l) by (intro l;apply follows_up;unfold Pnx;lia).
 exact (follows_app _ _ _ (Up _ (follows_gaps _ _ (proj2 Fit))) (follows_app _ a b (Up a Front) Slot)).
Qed.
Variable f:nat.
Hypotheses (Pl:viable d r) (Cl:settled f d r u).
(* The head h of the row turns in front of the markers that it cannot pay, and the older list was already readable when its last turn was made.
   At marker zero the delivery itself bounds the fee. At any later marker the preceding one was affordable, so a single step gives the bound. *)
Theorem kept_turn j z l : u<=j -> rowList j z l -> canKeep d r j z -> makesTurn j z l.
Proof.
 intros J (Fit & Count & Slot) (Half & Toll) Fee h x. pose proof (at_head _ _ _ _ _ Cl J) as Ad. fold h in Ad. fold x in Ad.
 pose proof (Nat.Div0.mul_div_le j 2). pose proof (viable_size _ _ Pl) as Rg. destruct Fit as (Len & G).
 destruct (call_window P x ltac:(lia)) as (_ & _ & _ & Border). destruct (reached_bar d r j z Half ltac:(lia)) as (F & Z). fold h in Z,F. fold x in F.
 assert (Top:(x<=tollL P+64*p4 P)%Z).
 { unfold x. destruct (Nat.eq_dec h 0) as [E|N].
   - unfold rowIn in Fee. rewrite E. pose proof (toll_nonneg P). lia.
   - pose proof (proj2 (proj2 (usable d r j)) (h-1) ltac:(fold h;lia)) as Bd.
     pose proof (next_mark d r j (h-1) Pl ltac:(lia)) as E. replace (S (h-1)) with h in E by lia. lia. }
 set (gs:=skipn h (passGaps d r j z)) in *. assert (Left:length gs=z-h) by (unfold gs;rewrite length_skipn,Len;reflexivity).
 assert (Head:headOn f P P x gs).
 { split;[exact Ad|]. split;[exact (conj F Top)|].
   split;[rewrite <-(firstn_skipn h _) in G;exact (conj (le_n _) (proj2 (proj1 (Forall_app _ _ _) G)))|]. intro C.
   assert (h<z) by (clear - Toll C Z;destruct (Nat.eq_dec h z) as [E|N];[rewrite <-E in Toll;fold x in Toll|];lia).
   assert (Hh:(h<=pred j /\ pred j<j)%nat) by (clear - H0 H Half;lia).
   pose proof (cut_row d r j z (S h) H0) as E. rewrite pass_more,<-app_assoc,(cut_row d r j z h Z) in E at 1.
   do 2 eexists. split;[exact (app_inv_head _ _ _ E)|].
   pose proof (mark_order d r (pred j) h j h Pl (proj1 Hh) (Nat.le_pred_l j) ltac:(clear - Hh;lia) ltac:(clear;lia)) as Grow. fold x in Grow.
   apply (old_gap P _ (valueAt d r (pred j) h) ltac:(clear - Rg;lia) (conj F C) ltac:(clear - Grow Hh;lia)).
   exact (proj2 (marker_band d r (pred j) h Pl)). }
 destruct (head_turn f P P x gs Head) as (l0 & (_ & C & Turn) & Six). destruct (Six F) as (a & -> & Paid). rewrite Left in C. change (S (cellsOf a)=P+(3+(z-h))) in C.
 pose proof (read_more a l Paid Slot) as Read.
 exists (gapMark (sixGap P)::a++l). split;[|split;[lia|]].
 - split;[exact (proj1 (emitted_tags d r j Pl))|]. change (cellsOf (gapMark ?g::?w)) with (S (cellsOf w)).
   rewrite cellsOf_app,Nat.mul_succ_l. split;[lia|]. exact (read_more (gapMark (sixGap P)::a) l (follows_six P P a (le_S _ _ (le_n _)) Paid) Slot).
 - split;[intros _;split;[reflexivity|eexists;exact (conj eq_refl Read)]|].
   intro T. unfold rowTape. rewrite (cut_row d r j z h),trailR_app by lia.
   eexists. split;[reflexivity|]. pose proof (Turn (tapeOf l T)) as Go. rewrite tapeOf_marks,<-tapeOf_app in Go. exact Go.
Qed.
End Read.
(* The slot at the cut u of a row or the trail. The phase counts the visits since the last call, at date 1+2o. *)
Section Slot.
Variables (d:ldat) (r:Z) (u o:nat) (v:slot).
Hypothesis Date:1+2*o+phaseR v=u.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r u).
Hypotheses (Pl:viable d r) (Ok:slotOK P v) (Fit:pricesFit d r u (u/2)).
(* The slot, and what one turn there has left, are the state of the row. *)
Lemma slot_row n l : n<=1 -> pricesFit d r (u+n) (u/2) -> slotAfter P v n l -> rowList d r o (u+n) (u/2) l.
Proof.
 intros N F (Good & Size).
 destruct (tail_cells P v) as (Base & Cap). split;[exact F|]. split.
 { replace (u/2) with (o+(1+phaseR v)/2) by (replace u with (o*2+(1+phaseR v)) by lia;symmetry;apply Nat.div_add_l;lia).
   rewrite <-Date,!Nat.mul_add_distr_r. lia. }
 exists (@nil obj),l. split;[reflexivity|]. split;[exact (follows_nil P)|]. split;[exact Good|]. pose proof (Nat.mul_le_mono_r _ _ (P+3) N). lia.
Qed.
Theorem slot_state : 2<=P -> rowList d r o u (u/2) (slotList P v).
Proof.
 intro HP. rewrite <-(Nat.add_0_r u) at 1. apply (slot_row 0 (slotList P v) (Nat.le_0_l _));[rewrite Nat.add_0_r;exact Fit|].
 exact (paid_slot P v HP (proj2 Ok)).
Qed.
(* One turn at the slot, if the price y is past that of an ordinary visit. From the toll on the row keeps its slot. Below the toll the row is unpaid: the
   register walks over the saved markers and takes its turn at the slot. A bare gap pays for the landing.
   With a train behind the marker the register follows the strip clock until it leaves a shorter child or a whole train.
   From the next date on the new slot obeys the law of a kept row. *)
Theorem slot_turn f : settled f d r u -> within d r u=false -> finds f P v -> makesTurn d r u o u (u/2) (slotList P v).
Proof.
 intros Cl Past At. pose proof (viable_size _ _ Pl) as RA. destruct (past d r u ltac:(lia) Past) as ((Lo & Due) & Odd). assert (Hu:u/2<=u) by (apply Nat.div_le_upper_bound;lia).
 destruct (Z_lt_ge_dec y (tollL P)) as [Low|Full];[|exact (kept_turn d r u o f Pl Cl u _ _ (le_n _) (slot_state ltac:(lia)) (conj (le_n _) (Z.ge_le _ _ Full)))].
 intro Fee. destruct (usable d r u) as (Bound & End & _).
 assert (M:wideMarker d r u=u/2).
 { pose proof (mark_order d r u (wideMarker d r u) u (u/2) Pl ltac:(lia) (le_n _) Hu ltac:(lia)).
   destruct (call_window P y ltac:(lia)) as (_ & _ & _ & Border). unfold rowPrice in Low. lia. }
 pose proof (at_head _ _ _ _ _ Cl (le_n u)) as Ad. pose proof (proj1 (emitted_tags d r u Pl)) as Next. rewrite M in Ad,Next. rewrite <-Nat.add_1_r in Next.
 destruct (unpaid_slot f P y v Ad Low Lo ltac:(intro One;apply Odd;pose proof (Nat.div_mod_eq u 2) as U2;clear - Date One U2;destruct v as [[g|g] [b|]];cbn in Date,One;lia) Ok At) as (l & Turn & After). rewrite M. exists l. rewrite <-Nat.add_1_r at 1.
 split;[exact (slot_row 1 l (le_n _) Next After)|]. split;[exact Due|]. split;[lia|]. intro T. eexists. split;[reflexivity|exact (Turn T)].
Qed.
End Slot.

(** * 4. The counter at the left end *)
(* Between two levels the words at the left end make the blocks of the next level. They count in pairs of visits, by one rule for every level. *)

(** ** tape_runs: Operations on a tape written as runs: write a register or take a gap. *)
(* A word of cells written in front of the runs R. *)
Definition wordRuns (cs : list Sym) (R : list run) : list run := fold_right (fun b => pushm b 1) R cs.
Lemma wordRuns_den cs R r : den (wordRuns cs R) r = cs *> den R r.
Proof. unfold wordRuns. induction cs as [|b cs IH]; [reflexivity|]. cbn [fold_right Str_app]. rewrite pushm_den, IH. reflexivity. Qed.
Lemma den_app A B r : den (A ++ B) r = den A (den B r).
Proof. induction A as [|[b n] A IH]; [reflexivity|]. cbn [app den]. rewrite IH. reflexivity. Qed.
(* Blanks in front of the runs R. *)
Definition gap (R : list run) : N := match R with (S0, g) :: _ => g | _ => 0%N end.
Definition take_gap (R : list run) (u : N) : option (list run) :=
  match R with (S0, g) :: R' => if (u <=? g)%N then Some (pushm S0 (g - u) R') else None | _ => None end.
Lemma take_gap_spec R u R2 r : take_gap R u = Some R2 -> den R r = [S0]^^(N.to_nat u) *> den R2 r.
Proof.
  destruct R as [|[[] g] R']; try discriminate. cbn [take_gap]. destruct (N.leb_spec u g); [|discriminate].
  intro E. injection E as <-. rewrite pushm_den. cbn [den]. rewrite lpow_add'. f_equal. f_equal. lia.
Qed.
(* The cells of a register, written in one pass over its letters: the evaluated runs do this at every step. *)
Fixpoint runs (X : list rt) (R : list run) : list run :=
  match X with
  | [] => R
  | Tp :: X' => pushm S0 1 (runs X' R) | T0 :: X' => pushm S1 3 (runs X' R) | T1 :: X' => (S0, 1%N) :: pushm S1 3 (runs X' R) end.
Lemma runs_den X R r : den (runs X R) r = flat X *> den R r.
Proof. induction X as [|[] X IH]; [reflexivity|..]; cbn [runs den]; rewrite ?pushm_den, IH; reflexivity. Qed.
Definition regR (X : list rt) (T : tailT) : list run := pushm S0 1 (runs X (wordRuns (tc T) [])).
Lemma regR_den X T r : den (regR X T) r = S0 >> flat X *> tc T *> r.
Proof. unfold regR. rewrite pushm_den, runs_den, wordRuns_den. reflexivity. Qed.
Definition lm_out (L0 : list run) (n : N) (X : list rt) (T : tailT) (R2 : list run) : rcfg :=
  (C, (S0, 2%N) :: (S1, n) :: L0, S1, regR X T ++ R2).
Lemma cfgR_eq l0 n X r : cfgR l0 n X r = (C, (base l0 n, S1, S0 >> flat X *> r)).
Proof. unfold cfgR, CHr. cbn [ls]. rewrite rs_flat. reflexivity. Qed.
Lemma lm_out_display L0 n X T R2 l r :
  denoteAt (lm_out L0 n X T R2) l r = cfgR (den L0 l) (N.to_nat n) X (tc T *> den R2 r).
Proof.
  unfold lm_out, denoteAt. rewrite cfgR_eq, den_app, regR_den. reflexivity.
Qed.

(** ** size_early: Formulas of the register sizes and costs on the early levels. *)
Local Open Scope Z_scope.
(* The same center determines both thresholds.
   The last turn of the previous level uses the second threshold. *)
Theorem widths m : let p := lp m in let a := aL m in let Q := S p in
  Tthr Q = 138 * a + 40 /\
  Tthr (S (S p)) = 3 * Z.of_nat p + 8 /\ 400 * a + 226 <= AP Q + 2.
Proof.
  intros p a Q.
  assert (EQ : Z.of_nat Q = 46 * a + 13) by (pose proof (lev_pa m) as E; fold p a in E; unfold Q; lia).
  pose proof (center_words 2 m (or_introl eq_refl)) as C. unfold a in *.
  split; [unfold Tthr;pose proof (C Q 1%nat 2%nat);lia|].
  split; [unfold Tthr;pose proof (C (S (S p)) 1%nat 1%nat);lia|].
  pose proof (room_bounds Q). pose proof (Lp_ge Q). lia.
Qed.

(** ** counter_word: One pass of the counter over the stack of an early level: a row of blanks goes in, the stack comes back with a free gap. *)
Local Open Scope nat_scope.
Local Open Scope sym_scope.
(* A fresh register leaves one pair of digits and is fresh again, one size smaller. The lost size raises its price. *)
Lemma drop_fresh q Y : let X := (Y - 6 * aL q - 2)%Z in 1 <= q -> (Y <= AP q + 2)%Z ->
  (X <= AP (S q) + 2)%Z /\ forall l r, freshReg (S q) X l r -[tm]->* freshReg q Y (pushMark l (6 * LpN (S q))) r.
Proof.
  intros X Hq Room. assert (Hi : (X <= AP (S q) + 2)%Z).
  { pose proof (room_bounds (S q)). pose proof (room_bounds q). pose proof (Lp_ge (S q)). unfold X. lia. }
  split;[exact Hi|]. intros l r. exact (stands_fresh (y:=X) Y Hq ltac:(unfold X;lia) Room (fresh_stands q X l r Hi)).
Qed.

(** ** counter_cycle: The parts of the counter: the two prices of a round trip, the stack of marks that the trips leave, and the start of a visit. *)
Local Open Scope Z_scope.
(* THE COUNTER in front of the left end: a register of p + 1 letters and one of p letters hand a row of blanks to each other. The price of the first
   one is `price` at S i in round trip i, and the second one takes its marker at the price s + 6 aL p less four times that. *)
Definition nextPrice q s A := s + 6 * aL q - 4 * A.
(* THE STACK OF THE LIST. Each round trip leaves one mark. The price of the register that takes the marker fixes it. *)
Fixpoint visK (p : nat) (K : list N) (w s : Z) (k : nat) : list N := match k with O => K | S i => mark (S p) (price w s (S i)) :: visK p K w s i end.
Local Open Scope nat_scope.
(* A VISIT stands in front of a whole train of one size less: a fresh register of price Y over the stack K. The start of a level is visit 0. *)
Definition Start (p : nat) (K : list N) (Y : Z) (Fb : N) (R : side) : Q * tape :=
  freshReg (S p) Y (pile K) (train Long p (N.to_nat Fb) R).
(* It may take any part of the blanks in front of it as its own; the others belong to the tape behind it. *)
Lemma Start_split p K Y f g R : Start p K Y (f + N.of_nat g) R = Start p K Y f ([S0]^^g *> R).
Proof. unfold Start. rewrite N2Nat.inj_add, Nat2N.id, train_zeros. reflexivity. Qed.

(** ** counter_pass: Two registers at the left end hand a row of blanks to each other. What one round does to the pair, when a register keeps letters, and the
   round trips of a level. *)
Local Open Scope sym_scope.
(* TWO WAYS TO ARRIVE. A row of n blanks behind the stack K leads to a fresh register over the stack K', either with the row in its gap (Leads), so that its
   price is c - n, or in front of a marker with the row behind it, at a price Y that the row does not change (Waits). The row has at least lo blanks. *)
Definition Leads (K K' : list N) (q : nat) (c lo : Z) : Prop := forall (n : nat) v, (lo <= Z.of_nat n)%Z -> (c - Z.of_nat n <= AP q + 2)%Z ->
  ready (pile K) ([S0]^^n *> v) -[tm]->* freshReg q (c - Z.of_nat n) (pile K') v.
Definition Waits (K K' : list N) (q : nat) (Y lo : Z) : Prop := forall (n : nat) v, (lo <= Z.of_nat n)%Z ->
  ready (pile K) ([S0]^^n *> v) -[tm]->* freshReg q Y (pile K') (mk6 *> [S0]^^n *> v).
(* A row that leads to a register is also a mark on the stack: then the register waits behind that mark. *)
Lemma lead_waits {K K' M c lo} (T : N) lo' : Leads K K' M c lo -> (lo <= Z.of_N T)%Z -> (c - Z.of_N T <= AP M + 2)%Z -> Waits (T :: K) K' M (c - Z.of_N T) lo'.
Proof. intros Lead Lo Room n v _. rewrite <- (N_nat_Z T) in *. exact (evstep_trans _ _ _ _ (walk_mark _ _ _) (Lead _ _ Lo Room)). Qed.
(* A fresh register whose gap pays the whole toll falls. What is left of its gap lies behind the train. *)
Lemma falls q B l g X : 1 <= q -> (B + 2 * aL q + 4 + Z.of_nat g = 0)%Z -> freshReg q B l X -[tm]->+ ready l (openTrain Long q g X).
Proof.
  intros Hq E. pose proof (toll_nonneg q). pose proof (L_A q).
  refine (dies K1 q Hq _ _ g X _). unfold tollL, AP in *. lia.
Qed.
(* TWO REGISTERS in front of the left end, of M letters over the stack K1 and of q letters over K2. A row in front of K2 turns to the first one at the
   price A, and it waits there. A row in front of K1 turns to the second one. The numbers s and M + q never change: neither in a round trip nor when the
   sizes change. The number s is what the register of the stop leaves to its reader (turnsAt), and every row has at least 4 (M + q) blanks. *)
Definition PairAt (M q : nat) (K1 K2 : list N) (s A : Z) : Prop := let L := (4 * Z.of_nat (M + q))%Z in
  Leads K1 K2 q (s + 6 * aL M + 6 * aL q - A) L /\ Waits K2 K1 M A L.
(* The other register falls. A row of h blanks leaves a gap g behind a
   train of Q markers. Every extra blank goes straight into this gap. *)
Definition turnsAt M Q K A s := forall h g X, (4 * Z.of_nat (M + Q) <= Z.of_nat h)%Z ->
  (Z.of_N g = Z.of_nat h + A - s - 6 * aL M - 2 * aL Q - 2)%Z ->
  ready (pile K) ([S0]^^h *> X) -[tm]->* freshReg M A (pile K) (train Long Q (N.to_nat g) X).
Theorem counter_pair_turn M q K1 K2 (s A : Z) : 1 <= q -> M <= 5 * q -> PairAt M q K1 K2 s A -> turnsAt M (S q) K1 A s.
Proof.
  intros Hq Bal [Lead Wait] h g X H0 G. rewrite Lp_S in G. pose proof (Lp_ge q). pose proof (room_bounds q).
  eapply evstep_trans; [exact (Lead h X ltac:(lia) ltac:(lia))|].
  eapply evstep_trans; [exact (progress_evstep _ _ _ (falls q (s + 6 * aL M + 6 * aL q - A - Z.of_nat h) _ (N.to_nat g) X Hq ltac:(lia)))|]. exact (Wait (N.to_nat (6 * LpN q)) _ ltac:(lia)).
Qed.
(* KEEPING A LETTER. At a positive even price a register takes a marker with the gap of size q and keeps the new letter. Then shiftY q A is its price in
   front of the next marker, and its token has grown by 3 A. If it keeps e letters in this way, in front of markers of the sizes e + q down to q + 1, then keptY
   is its last price, and keptMark is the mark that it leaves when it uses up the letter of the next marker. *)
Definition shiftY (q : nat) (A : Z) : Z := 4 * A - 2 - Z.of_N (6 * LpN q).
Fixpoint keptY (e q : nat) (A : Z) : Z := match e with O => A | S i => keptY i q (shiftY (S i + q) A) end.
Fixpoint keptMark (e q : nat) (m : N) (A : Z) : N := let m' := Z.to_N (Z.of_N m + 3 * A) in
  match e with O => m' | S i => keptMark i q m' (shiftY (S i + q) A) end.
(* What a fresh register of M letters needs for this. *)
Definition canTake (e M q : nat) (A : Z) : Prop := Z.even A = true /\ (A <= AP M + 2)%Z /\ (0 < keptY e q A)%Z.
(* The marks that the other register gives up, one size for every letter kept. *)
Fixpoint givenUp (e q : nat) (K : list N) : list N := match e with O => K | S i => givenUp i q ((6 * LpN (S i + q))%N :: K) end.
Lemma kept_pos e q A : (0 < keptY e q A -> 0 < A)%Z.
Proof. revert A. induction e as [|e IH]; intros A H; [exact H|]. specialize (IH _ H). unfold shiftY in IH. lia. Qed.
Lemma shift_even q A : Z.even (shiftY q A) = true.
Proof. unfold shiftY. rewrite N2Z.inj_mul, !Z.even_sub, !Z.even_mul. reflexivity. Qed.
Lemma counter_keeps {M q Y m l R c} : 1 <= q -> Z.even Y = true -> (0 < shiftY q Y)%Z -> stands M Y m l (mk6 *> [S0]^^(N.to_nat (6 * LpN q)) *> R) c ->
  exists c', c -[tm]->* c' /\ stands (S M) (shiftY q Y) (Z.to_N (Z.of_N m + 3 * Y)) l R c'.
Proof.
  intros Hq Ev Pos St. unfold shiftY in *. pose proof (Lp_ge q) as L.
  assert (Od : Z.odd Y = false) by (rewrite <- Z.negb_even, Ev; reflexivity).
  pose proof (marker_contact (M := M) (Y := Y) (m := m) (l := l) (R := R) (c := c) (6 * LpN q) (Z.to_N (Z.of_N m + 3 * Y))) as O. cbv zeta in O.
  rewrite Od, !Z.add_0_r in O. exact (O ltac:(split; [lia|split; [lia|rewrite Od; discriminate]]) St ltac:(lia)).
Qed.
(* A register in front of a whole train takes e + 1 of its markers and keeps e letters. *)
Theorem counter_takes e : forall M q A m l Fb R c, let V := (4 * keptY e q A + 6 * aL (e + S M) - 6 * aL q)%Z in
  Z.even A = true -> (0 < keptY e q A)%Z -> (V <= AP (e + S M) + 2)%Z -> stands M A m l (train Long (S (e + q)) Fb R) c ->
  c -[tm]->* freshReg (e + S M) V (pushMark l (keptMark e q m A)) (train Long q Fb R).
Proof.
  induction e as [|e IH]; intros M q A m l Fb R c V Ev Pos Room St.
  - unfold V in *. cbn [keptY keptMark Nat.add] in *. replace (6 * aL q)%Z with (Z.of_N (6 * LpN q)) in Room |- * by lia.
    exact (even_marker (6 * LpN q) (Z.to_N (Z.of_N m + 3 * A)) Pos Ev Room St ltac:(lia)).
  - destruct (counter_keeps (q := S e + q) ltac:(lia) Ev (kept_pos e q _ Pos) St) as (c' & Run & St').
    unfold V in *. replace (S e + S M) with (e + S (S M)) in * by lia. exact (evstep_trans _ _ _ _ Run (IH _ _ _ _ _ _ _ _ (shift_even _ _) Pos Room St')).
Qed.
(* THE PAIR WHILE THE FIRST REGISTER KEEPS LETTERS. It has S M letters and the token m so far. For a fresh register m is the block of its size. *)
Definition HeldAt (M q : nat) (K1 K2 : list N) (s A : Z) (m : N) (L : Z) : Prop := Leads K1 K2 q (s + Z.of_N m + 6 * aL q - A) L /\
  forall (n : nat) v, (L <= Z.of_nat n)%Z -> exists c, ready (pile K2) ([S0]^^n *> v) -[tm]->* c /\ stands M A m (pile K1) (mk6 *> [S0]^^n *> v) c.
(* Each letter that the first register keeps costs the second one a letter. The number s stays. *)
Lemma keep_letter M q K1 K2 (s A : Z) m (L : Z) : 1 <= q -> Z.even A = true -> (0 < shiftY (S q) A)%Z -> (L <= 6 * aL (S q))%Z -> HeldAt M (S q) K1 K2 s A m L ->
  HeldAt (S M) q K1 ((6 * LpN (S q))%N :: K2) s (shiftY (S q) A) (Z.to_N (Z.of_N m + 3 * A)) L.
Proof.
  intros Hq Ev Pos Hl [Lead Hold]. assert (A0 : (0 < A)%Z) by (unfold shiftY in Pos; lia). split.
  - intros n v N U. destruct (drop_fresh q _ Hq U) as (Hi & Drop). eapply evstep_trans; [|exact (Drop _ _)].
    replace (_ - 6 * aL q - 2)%Z with (s + Z.of_N m + 6 * aL (S q) - A - Z.of_nat n)%Z in Hi |- * by (unfold shiftY; lia). exact (Lead n v N Hi).
  - intros n v _. destruct (Hold (N.to_nat (6 * LpN (S q))) (mk6 *> [S0]^^n *> v)) as (c & Run & St); [lia|].
    destruct (counter_keeps (q := S q) ltac:(lia) Ev Pos St) as (c' & Run' & St'). exists c'. split; [exact (evstep_trans _ _ _ _ (walk_mark _ _ _) (evstep_trans _ _ _ _ Run Run'))|exact St'].
Qed.
(* THE ROUND. The first register takes e + 1 markers and keeps e letters, and the second one comes back with e letters less. Its row is the mark that the
   first one has left, so the next wait works with any number of blanks. With e = 0 this is half a trip of the counter, and the last round of a level has e = 0
   or 1. *)
Theorem round e M q K1 K2 (s A : Z) : let B := nextPrice q s (keptY e q A) in 1 <= M -> e + q <= 5 * M -> e + M <= 5 * q -> canTake e M q A -> (B <= AP q + 2)%Z ->
  PairAt M (e + q) K1 K2 s A -> PairAt q (e + M) (givenUp e q K2) (keptMark e q (6 * LpN M) A :: K1) s B.
Proof.
  intros B HM B1 B2 (Ev & Top & Pos) Room [Lead Wait]. destruct M as [|M]; [lia|]. unfold PairAt. set (L := (4 * Z.of_nat (S M + (e + q)))%Z) in *.
  replace (4 * Z.of_nat (q + (e + S M)))%Z with L by (unfold L; lia). pose proof (Lp_ge (S M)). pose proof (Lp_ge q) as Q0.
  assert (Held : HeldAt M (e + q) K1 K2 s A (6 * LpN (S M)) L).
  { split; [replace (s + Z.of_N (6 * LpN (S M)))%Z with (s + 6 * aL (S M))%Z by lia; exact Lead|].
    intros n v N. eexists. split; [exact (Wait n v N)|exact (fresh_stands M A _ _ Top)]. }
  assert (Lo : (L <= Z.of_N (6 * LpN (S M)))%Z) by (unfold L; lia). assert (Hq : (L <= 24 * Z.of_nat q + 24)%Z) by (unfold L; lia). assert (1 <= q) by lia.
  clearbody L. clear Lead Wait Top HM B1 B2 H Q0. unfold B in *. clear B. revert Lo Held. generalize (6 * LpN (S M))%N as m. revert M K2 A Ev Pos Room.
  induction e as [|e IH]; intros M K2 A Ev Pos Room m Lo Held.
  - destruct Held as [Lead Hold]. cbn [keptY keptMark givenUp Nat.add] in *. split.
    + replace (s + 6 * aL q + 6 * aL (S M) - nextPrice q s A)%Z with (4 * A + 6 * aL (S M))%Z by (unfold nextPrice; lia).
      intros n v N U. destruct (Hold n v N) as (c & Run & St). rewrite <- (Nat2N.id n) in St. rewrite <- (nat_N_Z n) in U |- *.
      exact (evstep_trans _ _ _ _ Run (even_marker (N.of_nat n) (Z.to_N (Z.of_N m + 3 * A)) Pos Ev U St ltac:(lia))).
    + pose proof (lead_waits (Z.to_N (Z.of_N m + 3 * A)) L Lead) as W. replace (_ - Z.of_N (Z.to_N (Z.of_N m + 3 * A)))%Z with (nextPrice q s A) in W by (unfold nextPrice; lia).
      exact (W ltac:(lia) Room).
  - replace (S e + S M) with (e + S (S M)) by lia. pose proof (kept_pos e q _ Pos) as P1. apply (IH _ _ _ (shift_even _ _) Pos Room); [unfold shiftY in P1; lia|].
    exact (keep_letter M (e + q) K1 K2 s A m L ltac:(lia) Ev P1 ltac:(pose proof (Lp_ge (S (e + q))); lia) Held).
Qed.
(* A VISIT. A row of h blanks in front of K1 makes the second register fall, and the first one takes e + 1 markers of its train. An ordinary visit is e = 0. *)
Theorem turn_takes e M q K1 K2 (s A : Z) h g X : let V := (4 * keptY e q A + 6 * aL (e + M) - 6 * aL q)%Z in
  1 <= M -> 1 <= q -> M <= 5 * (e + q) -> canTake e M q A -> (V <= AP (e + M) + 2)%Z -> PairAt M (e + q) K1 K2 s A ->
  (4 * Z.of_nat (M + S (e + q)) <= Z.of_nat h)%Z -> (Z.of_N g = Z.of_nat h + A - s - 6 * aL M - 2 * aL (S (e + q)) - 2)%Z ->
  ready (pile K1) ([S0]^^h *> X) -[tm]->* freshReg (e + M) V (pile (keptMark e q (6 * LpN M) A :: K1)) (train Long q (N.to_nat g) X).
Proof.
  intros V HM Hq Bal (Ev & Top & Pos) Room P H G. destruct M as [|M]; [lia|].
  exact (evstep_trans _ _ _ _ (counter_pair_turn _ (e + q) _ _ _ _ ltac:(lia) Bal P h g X H G) (counter_takes e M q A _ _ _ X _ Ev Pos Room (fresh_stands M A _ _ Top))).
Qed.
Section Trips.
Variables (p : nat) (K : list N) (w s : Z).
Local Notation A i := (price w s (S i)).
Local Notation B i := (nextPrice p s (A i)).
(* A ROUND TRIP is two rounds without a letter kept. It needs both prices, and the next one has to fit. *)
Definition tripOK (i : nat) : Prop := canTake 0 (S p) p (A i) /\ canTake 0 p (S p) (B i) /\ (A (S i) <= AP (S p) + 2)%Z.
(* Only the stack of the list is known later. *)
Definition Pair (k : nat) : Prop := exists K2, PairAt (S p) p (visK p K w s k) K2 s (A k).
Theorem trips k : 1 <= p -> Pair 0 -> (forall i, i < k -> tripOK i) -> Pair k.
Proof.
  intros Hp P0. induction k as [|k IH]; intro Ok; [exact P0|]. destruct (IH (fun i Hi => Ok i (Nat.lt_lt_succ_r _ _ Hi))) as [K2 P].
  destruct (Ok k (le_n _)) as (EA & EB & Room). assert (E : A (S k) = nextPrice (S p) s (B k)) by (unfold nextPrice;rewrite Lp_S;cbn [price];lia).
  eexists. rewrite E in Room |- *. exact (round 0 p (S p) _ _ s _ Hp ltac:(lia) ltac:(lia) EB Room (round 0 (S p) p _ _ s _ ltac:(lia) ltac:(lia) ltac:(lia) EA (proj1 (proj2 EB)) P)).
Qed.
End Trips.

(** ** fall_early_value: The value and the counter of a fresh register behind a train, as formulas in the gap. *)
Lemma exitV_4 q M Y : (exitV q M Y mod 4 = 0)%Z.
Proof. unfold exitV, shortE. lia. Qed.
(* Keeping the next letter reads the first marker now, leaving the same overflow. *)
Lemma one_letter q M Y : exitV q (S M) (shiftY q Y)=exitV (S q) M Y.
Proof.
  pose proof (L_A q). unfold exitV, shortE, shiftY. cbn [afterValue]. do 3 f_equal. rewrite (fourS (S M)). lia.
Qed.
(* ONE MARKER MORE. A counter with the constant s takes the register from the price A to nextP M s A, and it then falls through one marker
   more. This multiplies its value by 16 and the rest of its row by 4, up to terms in s. *)
Definition nextP (M : nat) (s A : Z) : Z := (4 * A - 24 * p4 M - 3 * s + 6)%Z.
Theorem one_more q M s A : (exitV (S q) M (nextP M s A) = 16 * exitV q M A + 384 * (p4 q * (s - 2)) + 76 /\
  exitRow (S q) M (nextP M s A) - exitV (S q) M (nextP M s A) = 4 * (exitRow q M A - exitV q M A) + 3 * s - 22)%Z.
Proof.
  pose proof (exitV_15 q M A) as V. pose proof (exitV_15 (S q) M (nextP M s A)) as V'. pose proof (Lp_Z M) as LM.
  rewrite Nat.add_succ_r, !fourS, p4plus in *. unfold exitRow. rewrite (Lp_S q). unfold nextP in *.
  set (u := (p4 M)%Z) in *. set (v := (p4 q)%Z) in *. split; lia.
Qed.
(* So it overflows when it finds room for its whole life behind the train. *)
Theorem fresh_row M q Y l (g : N) PE f R : crosses q M Y -> (M + q + 3 = PE)%nat -> Z.of_N g = (exitV q M Y + spill PE + Z.of_nat f)%Z ->
  freshReg M Y l (train Long q (N.to_nat g) R) -[tm]->+
  ready l ([S0]^^(Z.to_nat (exitRow q M Y)) *> (WOv PE ++ [S0]^^f) *> R).
Proof.
  intros C <- E. pose proof C as (_ & _ & Top & _). pose proof (bias_bounds M) as BB. pose proof (four_pos q) as Q0. unfold AP in Top.
  assert (Gap : (4 <= Z.of_N g)%Z).
  { pose proof (exitV_15 q M Y) as V15. pose proof (Tthr_range (M + q + 3)) as [T0 _].
    pose proof (Z.mul_le_mono_nonneg_l Y (2 * p4 (S M)) (p4 q) ltac:(lia) ltac:(rewrite fourS; lia)) as Up. rewrite Z.mul_shuffle3, (Z.mul_comm (p4 q)), <- p4plus in Up.
    replace (q + S M)%nat with (S (M + q)) in Up by lia. unfold spill in E. pose proof (Z.square_nonneg (p4 q)). lia. }
  destruct (leaves_walk f (fresh_fall g l R C Gap) E) as (_ & Run).
  rewrite Str_app_assoc. exact Run.
Qed.

(** ** counter_seed: The table of an early level with its two columns, and the step that makes the next table from it. *)
(* The head stands in front of the ground, with the runs V behind it. The evaluated table uses 192 blanks at the left end. *)
Definition readyRuns (V : list run) : rcfg := (C, stackN KA ++ [(S0,192%N)], S1, pushm S0 2 V).
Lemma readyRuns_den V r : denoteAt (readyRuns V) 0inf r = ready (pile []) (den V r).
Proof. unfold readyRuns, denoteAt. rewrite pushm_den, den_app, stackN_den. cbn [den]. rewrite zeros_inf. reflexivity. Qed.
(* An early level is its number m and the marks A of its stack. Its size is a function of m, as the start price and the constant of
   its counter are (register_late). *)
Definition lvSt (m : nat) (A : list N) : Prop := Pair (lp m) A (startY m) (landY m) 0.
(* Level m is given by the tail K that both stacks keep and by one time t. The register that reads t meets a marker at the price
   Z = readY m and records the token t + 3 Z + 24, which is the other number of the table. *)
Definition shifted (m : nat) (t : Z) : Z := t + 3 * readY m + 24.
Definition tokensA (m : nat) (K : list N) (t : Z) : list N := Z.to_N (shifted m t) :: K.

(** ** counter_table: The table gives, for a row of x blanks, the register that reads it. Its law, and how the counter of the level starts from it. *)
Local Open Scope Z_scope.
(* A row of x blanks and a marker in front of the stack K make a register that stands in front of the marker, with M+1 pairs of digits and the price Y.
   It leaves the mark T. *)
Definition rowStands (K : list N) (M : nat) (T x Y : Z) : Prop := forall (G : nat) X, exists c,
  stands M Y (Z.to_N T) (pile K) (trailR [N.of_nat G] X) c /\
  ready (pile K) ([S0]^^(Z.to_nat x) *> mk6 *> [S0]^^G *> X) -[tm]->* c.
(* A table column on a stack K. The input x turns to a stop, and the overflow there leaves a row of a blanks. That row
   turns to the same stop, and the child reads the register that lands there. Its time T does not depend on x. It reads T itself at the
   price 2 Y - 3, where Y is the constant of the level, and every blank more costs one. *)
Theorem prefix_law P M q K A Y x : let V := exitV q M A in let a := exitRow q M A in let T := childToken P a (Y - 2) in
  (M + q + 3 = S P)%nat -> crosses q M A -> turnsAt M q K A Y -> 4 * Z.of_nat (M + q) <= a -> 1 <= Y -> Y <= V + 2 ->
  15 * (Y - 2) < 44 * p4 (S P) -> a + Y + 8 * aL P + bias (2 * P + 2) + 16 <= x ->
  rowStands K (2 * P + 2) T x (T + 2 * Y - 3 - x).
Proof.
  intros V a T EM CX HT A2 HY YV Y1 Low H R.
  pose proof (room_next P P ltac:(lia)) as Cost. pose proof (bias_bounds (2 * P + 2)) as Bi.
  set (gs := Z.to_nat (x - a - Y - Tthr (S P))). assert (Gs : Z.of_nat gs = x - a - Y - Tthr (S P) /\ 0 <= x - a) by (pose proof (proj1 (Tthr_range (S P))); lia).
  destruct Gs as [Gs Xa].
  assert (Row:a=V-A+6*aL M+2*aL q+8) by reflexivity.
  pose proof (fun X => HT (Z.to_nat x) (Z.to_N (V-Y+6+(x-a))) X ltac:(lia) ltac:(clear - A2 YV Xa Row;lia)) as T1.
  pose proof (fun X => HT (Z.to_nat a) (Z.to_N (V-Y+6)) X ltac:(lia) ltac:(clear - A2 YV Row;lia)) as T2.
  pose proof (fun X => fresh_row M q A (pile K) (Z.to_N (V - Y + 6 + (x - a))) (S P) gs X CX EM ltac:(fold V; unfold spill; lia)) as O1. fold a in O1.
  pose proof (fresh_fall (Z.to_N (V - Y + 6)) (pile K) (WOv (S P) *> [S0]^^gs *> mk6 *> [S0]^^H *> R) CX ltac:(lia)) as Ar. rewrite EM in Ar.
  destruct (leaves_child (P := P) (V := V) (g := Z.to_N (V - Y + 6)) gs ltac:(lia) ltac:(lia) ltac:(lia) ltac:(clear - Gs Cost Low H Bi; unfold parentFee, priceOf; lia) Ar) as (c & Run & St).
  fold V a in St. replace (V + 4 - Z.of_N (Z.to_N (V - Y + 6))) with (Y - 2) in St by lia. fold T in St. exists c. split.
  - replace (T + 2 * Y - 3 - x) with (priceOf (2 * P + 2) (Z.of_nat gs - parentFee P - childPrice P (Y - 2))).
    { cbn [trailR]. rewrite Nat2N.id. exact St. }
    unfold parentFee, T, childToken. rewrite (priceOf_sub _ (_ - _)). pose proof (FF_LpN P). pose proof (Lp_S P). lia.
  - apply progress_evstep. eapply evstep_progress_trans; [exact (T1 _)|]. eapply progress_trans; [exact (O1 _)|]. rewrite Str_app_assoc. eapply evstep_progress_trans; [exact (T2 _)|exact Run].
Qed.
(* THE TWO COLUMNS of the table of level m: the tail K takes a row of x blanks, and the price falls with x. *)
Definition prefixAt (m : nat) (K : list N) (t x : Z) : Prop := rowStands K (lp m) t x (t + readY m - x).
(* One law gives every column from t on. *)
Definition tableAt (m : nat) (K : list N) (t : Z) : Prop := 4 <= t /\ forall x, t <= x -> prefixAt m K t x.
Section NextG.
Variables (m : nat) (K : list N) (t : Z).
Local Notation p' := (lp m).
Local Notation Q := (S p').
Local Notation KAg := (tokensA m K t).
Hypothesis Tab : tableAt m K t.
(* The register that reads the shorter row meets the marker at the odd price readY m and lands. It records the token shifted m t and starts
   fresh, whatever is behind the gap. *)
Lemma run_short : Leads (Z.to_N t :: K) KAg Q (4 * readY m + 24 + 6 * aL Q) 4.
Proof.
  intros H X HH Room. destruct Tab as (T6 & PA).
  destruct (PA t (Z.le_refl _) H X) as (c & St & R1). rewrite <- Z_N_nat in R1.
  assert (Od : Z.odd (readY m) = true) by (unfold readY; apply Z.odd_spec; exists (20 * aL m + 6); lia).
  pose proof (pow4_lin Q) as Pw.
  rewrite Z.add_simpl_l in St.
  pose proof (one_marker (M := p') (Y := readY m) (m := Z.to_N t) (l := pile K) (R := X) (c := c) (N.of_nat H) (Z.to_N (shifted m t))) as O.
  cbv zeta in O. rewrite Od, nat_N_Z in O.
  exact (evstep_trans _ _ _ _ (walk_mark _ _ _) (evstep_trans _ _ _ _ R1 (O ltac:(unfold fits, readY, lp in *; repeat split; lia) St Room ltac:(unfold shifted, readY; lia)))).
Qed.
(* THE TABLE IS THE ROUND TRIP BEFORE THE FIRST ONE, with the same s and at the price startY = Z + 6: the contact at the odd price Z counts as an even one
   at Z + 6. The second register comes at the price B of this trip. It is too large for a fresh one from level one on. It stands on one letter more and loses
   a size at its marker, and it leaves the mark and the price of an even contact at B all the same (lost_size). *)
Theorem memo_nextG : lvSt m (tokensA m K t).
Proof.
  pose proof (Lp_ge Q) as L. pose proof (Lp_S p') as LQ. destruct (widths m) as (Low & _ & U). pose proof Tab as (T6 & PB).
  set (B := nextPrice p' (landY m) (startY m)). set (T := mark p' B).
  assert (ET : Z.of_N T = 6 * aL p' + 3 * B) by (unfold T,mark,B,nextPrice,startY,landY,readY,lp in *; lia).
  assert (E : price (startY m) (landY m) 1 = 4 * readY m + 24 + 6 * aL Q - Z.of_N T) by (cbn [price]; unfold B,nextPrice,startY,landY,readY in *; lia).
  exists (T :: Z.to_N t :: K). unfold PairAt. cbn [visK]. rewrite E. split.
  - intros n v Size Room. destruct (PB (shifted m t) ltac:(unfold shifted,readY;lia) n v) as (c & St & Run). rewrite <-Z_N_nat in Run.
    replace (landY m+6*aL Q+6*aL p'-_ - Z.of_nat n) with (4*B+6*aL p'-Z.of_nat n) in Room|-* by (unfold B,nextPrice,startY,landY,readY in *;lia).
    pose proof (lost_size (p:=p') (m:=Z.to_N t) (l:=pile K) (R:=v) (c:=c) (Y:=t+readY m-shifted m t) n) as Lost. cbv zeta in Lost.
    replace (t+readY m-shifted m t+6*aL p'+2) with B in Lost by (unfold B,nextPrice,shifted,startY,landY,readY;lia).
    refine (evstep_trans _ _ _ _ (walk_mark _ _ _) (progress_evstep _ _ _ (evstep_progress_trans _ _ _ _ Run (Lost _ _ _ _ Room St)))).
    all: clear - Size Low T6 L; pose proof (Lp_ge m); unfold shifted,readY,lp in *;lia.
  - apply (lead_waits T _ run_short); [unfold B,nextPrice,startY,landY,lp in *;lia|]. rewrite <- E. cbn [price]. unfold startY,landY. lia.
Qed.
End NextG.

(** ** counter_level: The numbers of an early level depend only on the number of the level. *)
Local Open Scope nat_scope.
Local Open Scope sym_scope.
(* The last visit keeps a letter exactly when the level before is odd. Level zero counts as its own predecessor. *)
Definition extra m := negb (Nat.even (Nat.pred m)).
Definition lastJ m := S (listEnd (m+2)).
Local Open Scope Z_scope.
Lemma lp_pos m : (1 <= lp m)%nat.
Proof. unfold lp. lia. Qed.

(** ** counter_level_numbers: The sizes of a level compared with its unit P = 4^p, and every round trip before the last gap has prices that fit. *)
Lemma double_power p n : p4 (2 * p + n) =
  p4 n * (p4 p * p4 p).
Proof. replace (2 * p + n)%nat with (n + (p + p))%nat by lia. rewrite !p4plus. reflexivity. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat).
Local Notation p := (lp m0).
Local Notation a := (aL m0).
Local Notation P := (p4 (lp m0)).
(* The unused places at the last visit are precisely the end of the strip. *)
Lemma last_width : (S m0 + 2*lastJ m0 + (if extra m0 then 1 else if Nat.eqb m0 0 then 3 else 2) = p)%nat.
Proof.
  pose proof (proj2 (list_count (m0+2))) as E. rewrite P0K_real in E. unfold lastJ,extra. destruct m0 as [|m]; [reflexivity|].
  replace (S m+2-3)%nat with m in E by lia. pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)).
  cbn [Nat.pred Nat.eqb]. destruct (Nat.even m) eqn:Ev;[apply Nat.even_spec in Ev as [q Q]|rewrite <-Nat.negb_odd in Ev;apply Bool.negb_false_iff,Nat.odd_spec in Ev as [q Q]];cbn [negb];lia.
Qed.
(* THE UNIT of a level is P = 4 ^ p. All its lengths are numbers in P, and p and a are small against it. *)
Lemma lev_L : 6 * aL (p - 1) = 2 * P - 2 /\ 6 * aL p = 8 * P - 2 /\ 6 * aL (S p) = 32 * P - 2 /\ 6 * aL (S (S p)) = 128 * P - 2.
Proof.
  pose proof (p4_pred p (lp_pos m0)) as E. pose proof (L_A (p - 1)). pose proof (L_A p). pose proof (L_A (S p)) as L1. pose proof (L_A (S (S p))) as L2.
  rewrite fourS in L1, L2. rewrite fourS in L2. lia.
Qed.
(* THE SIZES OF A LEVEL: its number, its length a, the letters p of its register, the unit P = 4 ^ p and the square of P. Each is small against the next. *)
Lemma level_sizes : let Q := P * P in Z.of_nat p = 46 * a + 12 /\ 4 * Z.of_nat m0 + 1 <= a /\ 1000000 * (a + 1) <= P /\ 3 * Z.of_nat p + 1 <= P /\ 1000000 * P <= Q /\ 1000000 * Q <= Q * Q.
Proof.
  intro Q. pose proof (lev_pa m0). pose proof (lev_am m0). pose proof (unit_big m0) as B.
  assert (S : 1000000 * P <= Q) by (apply Z.mul_le_mono_nonneg_r; lia).
  repeat (split; [lia|]). apply Z.mul_le_mono_nonneg_r; lia.
Qed.
(* THE COUNTER of a level: the price of round trip i is visitY m0 (S i), and visit j has four times visitY m0 j. *)
(* A round trip before the last gap has both prices, and the next one fits. *)
Theorem level_trips i : (i < listEnd (m0+2))%nat -> tripOK p (startY m0) (landY m0) i.
Proof.
  intro Hi. destruct lev_L as (_ & L0 & L1 & _). destruct level_sizes as (Pa & Am & Big & _).
  pose proof (room_bounds p) as [U0 _]. pose proof (room_bounds (S p)) as [U1 _].
  pose proof (visit_scale (m0+2) (S i) Hi) as U. rewrite Nat.add_sub in U. pose proof (visitY_15 m0 (S i)) as Y0.
  pose proof (visitY_S m0 i) as Y1. pose proof (visitY_S m0 (S i)) as Y2. pose proof (visitY_pos m0 i) as Y3. unfold startY in Y3.
  unfold tripOK, canTake, nextPrice. cbn [keptY]. change (price _ _) with (visitY m0). unfold landY.
  rewrite Y1 at 1. rewrite !Z.even_sub, !Z.even_add, !Z.even_mul. repeat split; lia.
Qed.
End Real.
#[local] Unset Default Proof Using.

(** ** counter_visit: The visits of the counter on an early level: the counter value, the price and the row of each visit. *)
(* The register of visit j has the price 4 visitY m j + 24 4^p, for the start as for every other. *)
Definition visitP m j := 4 * visitY m j + 24 * p4 (lp m).
Definition visitV m j := exitV (lp m) (S (lp m)) (visitP m j).
(* The row that visit j leaves, and the blanks behind the train that it reads. The start has the counter 0, visit j has j + 1. *)
Definition visitN m j := exitRow (lp m) (S (lp m)) (visitP m j).
Definition visitU m j : N := Z.to_N (visitV m j + 6 * Z.of_nat (lp m) + 20).
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat).
Local Notation p := (lp m0).
Local Notation a := (aL m0).
Local Notation k := (listEnd (m0+2)).
Local Notation P4 := (p4 (lp m0)).
Local Notation Q := (p4 (lp m0) * p4 (lp m0)).
(* The overflow has the smaller center size at the next level. *)
Lemma spill_val : spill (2 * p + 4) = 6 * Z.of_nat p + 20.
Proof.
  pose proof (proj1 (P0K_words (m0+2))) as C. rewrite P0K_real in C.
  unfold spill,Tthr. replace (2*p+4)%nat with (S (2*p+3)) by lia. rewrite C. lia.
Qed.
Lemma visit_price j : 15 * visitV m0 j = 4096 * Q - 1920 * (P4 * visitY m0 j) - 76.
Proof.
  unfold visitV. rewrite exitV_15. replace (S (S p + p)) with (2 * p + 2)%nat by lia. rewrite double_power.
  unfold visitP. change (p4 2) with 16. ring.
Qed.
(* A visit that runs: it crosses, its value is between 170 and 274 times 16^p, and its row leaves blanks in front of the next visit. *)
Lemma visit_room j : (j <= k)%nat ->
  crosses p (S p) (visitP m0 j) /\
  170 * Q <= visitV m0 j <= 274 * Q /\ Q <= visitN m0 j.
Proof.
  intro Hj. destruct (lev_L m0) as (_ & L0 & L1 & _). pose proof (level_sizes m0).
  pose proof (visit_scale (m0+2) j Hj) as U. rewrite Nat.add_sub in U. pose proof (visitY_15 m0 j).
  assert (Y1 : 4 * visitY m0 j <= 3 * P4) by lia. pose proof (Z.mul_le_mono_nonneg_l _ _ P4 ltac:(lia) Y1) as M.
  pose proof (visit_price j). pose proof (visitY_pos m0 j) as Y0. unfold startY in Y0. assert (0 <= P4 * visitY m0 j) by (apply Z.mul_nonneg_nonneg; lia).
  pose proof (room_bounds (S p)) as [R _].
  unfold visitN,exitRow. fold (visitV m0 j). unfold visitP. split; [|split;lia].
  unfold crosses. rewrite Z.even_add, !Z.even_mul. repeat split; lia.
Qed.
(* The same overflow works at every visit, including the last. Only the combined size and value matter. *)
Theorem visit_fresh j M q Y l R : crosses q M Y -> (M+q = 2*p+1)%nat ->
  exitV q M Y = visitV m0 j -> 0 <= visitV m0 j ->
  freshReg M Y l (train Long q (N.to_nat (visitU m0 j)) R) -[tm]->+
  ready l ([S0]^^(Z.to_nat (exitRow q M Y)) *> WOv (2*p+4) *> R).
Proof.
  intros C N E V. pose proof (fresh_row M q Y l (visitU m0 j) (2*p+4) 0 R C ltac:(lia)
    ltac:(rewrite E,spill_val;unfold visitU;lia)) as Run. rewrite Str_app_assoc in Run. exact Run.
Qed.
End Real.
#[local] Unset Default Proof Using.

(** ** counter_visit_gap: The row of each visit pays for the next visit and leaves one gap in the list. *)
Notation visitF m j := (visitU m (S j) + N.of_nat (4 + Z.to_nat (GK (m + 2) j)))%N.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat).
Local Notation p := (lp m0).
Local Notation a := (aL m0).
Local Notation kap := (m0 + 2)%nat.
Local Notation P4 := (p4 (lp m0)).
(* The gap of a visit in the price of that visit. *)
Theorem GK_val j : GK (m0 + 2) j = (1920 * P4 + 12) * visitY m0 j - (30720 * a + 10016) * P4 - 596 * a - 196.
Proof. unfold GK. rewrite Nat.add_sub. ring. Qed.
(* The moving part of GK cancels that of 15 V - 12 y at every visit. *)
Lemma level_balance j :
  GK kap j + 15 * visitV m0 j + 384 * P4 * (landY m0 - 2) + 32 * P4
  - 12 * visitY m0 j + 4 * landY m0 + 6 * Z.of_nat p + 88 = 4096 * (P4 * P4).
Proof. pose proof (visit_price m0 j). pose proof (lev_pa m0). rewrite GK_val. unfold landY. lia. Qed.
(* THE GAP OF A VISIT. The row of visit j turns and leaves blanks in front of visit j + 1. That visit reads visitU of them.
   The others stand on the tape as gap j of the list. *)
Theorem visit_free j : 0 <= visitV m0 (S j) ->
  visitY m0 (S j) + visitN m0 j - landY m0 - 6 * aL (S p) - 8 * aL p - 4 = Z.of_N (visitF m0 j).
Proof.
  intro V. pose proof (level_balance j). pose proof (visit_price m0 j). pose proof (visit_price m0 (S j)) as Next. rewrite visitY_S in Next.
  pose proof (GK_low kap j). pose proof (visitY_S m0 j). pose proof (lev_pa m0). pose proof (lev_L m0).
  unfold visitU,visitN,exitRow. unfold landY in *. fold (visitV m0 j). unfold visitP. lia.
Qed.
Variables (TA : list N).
Hypothesis St : lvSt m0 TA.
Local Notation gapVisK := (visK p TA (startY m0) (landY m0)).
(* FROM VISIT TO VISIT. The row of visit j, with any blanks more, turns to the register of visit j + 1. This register may keep e letters. *)
Theorem visit_turns e q j h g X : let Y := visitY m0 (S j) in let V := 4 * keptY e q Y + 6 * aL (e + S p) - 6 * aL q in p = (e + q)%nat -> (1 <= q)%nat ->
  canTake e (S p) q Y -> V <= AP (e + S p) + 2 -> (j <= listEnd (m0+2))%nat -> 0 <= visitV m0 (S j) ->
  visitN m0 j <= Z.of_nat h -> Z.of_N g = Z.of_N (visitF m0 j) + Z.of_nat h - visitN m0 j ->
  ready (pile (gapVisK j)) ([S0]^^h *> X) -[tm]->*
  freshReg (e + S p) V (pile (keptMark e q (6 * LpN (S p)) Y :: gapVisK j)) (train Long q (N.to_nat g) X).
Proof.
  intros Y V' Sp Hq Take Room J V H G. destruct (visit_room m0 j J) as (_ & _ & N). pose proof (visit_free j V) as F.
  pose proof (level_sizes m0). destruct (lev_L m0) as (_ & L0 & L1 & _).
  destruct (trips p TA (startY m0) (landY m0) j (lp_pos m0) St (fun i Hi => level_trips m0 i (Nat.lt_le_trans _ _ _ Hi J))) as [K2 W].
  rewrite Sp in W at 2. change (price _ _ (S j)) with Y in W.
  apply (turn_takes e (S p) q _ _ _ _ h g X ltac:(lia) Hq ltac:(pose proof (lp_pos m0); lia) Take Room W); [lia|rewrite <- Sp; unfold Y; lia].
Qed.
Theorem visit_next j h g X : (S j <= listEnd (m0+2))%nat -> visitN m0 j <= Z.of_nat h -> Z.of_N g = Z.of_N (visitF m0 j) + Z.of_nat h - visitN m0 j ->
  ready (pile (gapVisK j)) ([S0]^^h *> X) -[tm]->* Start p (gapVisK (S j)) (visitP m0 (S j)) g X.
Proof.
  intros J H G. destruct (visit_room m0 (S j) J) as ((_ & _ & Room & _) & V & _). destruct (lev_L m0) as (_ & L0 & L1 & _). pose proof (proj1 (level_trips m0 j J)) as Take.
  assert (E : visitP m0 (S j) = 4 * visitY m0 (S j) + 6 * aL (S p) - 6 * aL p) by (unfold visitP; lia).
  unfold Start. rewrite E in Room |- *. pose proof (level_sizes m0).
  exact (visit_turns 0 p j h g X eq_refl (lp_pos m0) Take Room ltac:(lia) ltac:(lia) H G).
Qed.
End Real.
#[local] Unset Default Proof Using.

(** ** counter_stop: The register that ends an early level: its size, its train, and the row of blanks that it leaves. *)
(* THE LAST VISIT AND THE STOP. The register before the stop is visit lastJ of the counter. If b holds, it has taken two markers and kept a letter: it
   has a letter more and a marker less than at the other levels, and its price is four times as large. Its letters and markers are 2 p + 1 together.
   THE STOP is the visit after it, with the same letters and one marker more. All that follows reads only its value, its word and its count. *)
Section Stop.
Variables (b : bool) (m : nat).
Local Notation p := (lp m).
Definition lastY : Z := visitY m (lastJ m).
(* The register keeps e letters, and the other one has lastQ letters left. All numbers of the round are those of round for this e. *)
Local Notation e := (Nat.b2n b).
Definition lastQ : nat := p - e.
Definition stopM : nat := e + S p.
Definition lastP : Z := 4 * keptY e lastQ lastY + 6 * aL stopM - 6 * aL lastQ.
Definition stopQ : nat := S lastQ.
Definition stopP : Z := nextP stopM (landY m) lastP.
(* When they overflow, they leave rows of lastA and stopA blanks. *)
Definition lastA : Z := exitRow lastQ stopM lastP.
Definition stopA : Z := exitRow stopQ stopM stopP.
(* The last register leaves one mark on the stack, and the register that shares the tape with it comes back at the price backP. *)
Definition lastMark : N := keptMark e lastQ (6 * LpN (S p)) lastY.
Definition stepTail (A : list N) : list N := lastMark :: visK p A (startY m) (landY m) (listEnd (m+2)).
Definition backP : Z := nextPrice lastQ (landY m) (keptY e lastQ lastY).
(* What the last round needs: its prices are even and positive, and they fit. *)
Definition roundOK : Prop := canTake e (S p) lastQ lastY /\ canTake 0 lastQ stopM backP /\ stopP <= AP stopM + 2.
Lemma last_split : p = (e + lastQ)%nat /\ (1 <= lastQ)%nat.
Proof. pose proof (lev_pa m). unfold lastQ. destruct b; cbn [Nat.b2n]; lia. Qed.
Lemma stop_width : (stopM + stopQ = 2 * p + 2)%nat.
Proof. pose proof last_split. unfold stopM, stopQ. lia. Qed.
(* THE LAST ROUND. Its register takes e + 1 markers, and the other one takes one marker. What remains is the turn to the stop. *)
Theorem last_turns A : roundOK -> Pair p A (startY m) (landY m) (listEnd (m+2)) -> turnsAt stopM stopQ (stepTail A) stopP (landY m).
Proof.
  intros (Take & Back & Room) [K2 Pair]. pose proof (lev_pa m) as Hp. pose proof (lev_am m). destruct last_split as [Split Q1]. assert (E1 : (e <= 1)%nat) by (destruct b; cbn; lia).
  assert (Next : stopP = nextPrice stopM (landY m) backP).
  { unfold stopP, nextP, nextPrice, backP, lastP, nextPrice. pose proof (L_A stopM). lia. }
  rewrite Next in Room |- *. rewrite Split in Pair at 2.
  exact (counter_pair_turn stopM lastQ _ _ _ _ Q1 ltac:(unfold stopM; lia) (round 0 lastQ stopM _ _ _ _ Q1 ltac:(unfold stopM; lia) ltac:(unfold stopM; lia) Back Room
    (round e (S p) lastQ _ _ _ _ ltac:(lia) ltac:(lia) ltac:(lia) Take (proj1 (proj2 Back)) Pair))).
Qed.
End Stop.
Definition stepTime (b : bool) (m : nat) : Z := childToken (2 * lp m + 4) (stopA b m) (landY m - 2).
Notation levelTail m := (stepTail (extra m) m).
Notation levelTime m := (stepTime (extra m) m).
Section PinchG.
Variables (m : nat) (K : list N) (t : Z).
Local Notation p' := (lp m).
Local Notation Q := (S (lp m)).
Local Notation A := (tokensA m K t).
Hypothesis Tab : tableAt m K t.
Local Notation start := (4 * startY m + 24 * p4 p').
(* THE STEP TO VISIT 0 is a turn of the counter as well. The row a turns to the second register, and its price is so low that it is fresh at once. It falls,
   and the first one takes the marker behind the gap of size p', at the odd price of the table. The g blanks that are left lie behind the train. *)
Theorem pinch_gap (a g G : nat) X : Z.of_nat a = t + 8 * aL p' + readY m + 6 + Z.of_nat g -> ready (pile K) ([S0]^^a *> mk6 *> [S0]^^G *> X) -[tm]->+ Start p' A start (N.of_nat g) (mk6 *> [S0]^^G *> X).
Proof.
  intros Ea. destruct (widths m) as (Low & _ & U). pose proof (Lp_S p') as L1. pose proof (Lp_ge p') as L.
  pose proof (room_bounds p') as [R0 _]. pose proof (room_bounds Q) as [R1 _]. destruct (lev_L m) as (_ & L0 & _). destruct Tab as (T6 & Col).
  destruct (Col (Z.of_nat a) ltac:(unfold readY in Ea;lia) G X) as (c & St & Run). rewrite Nat2Z.id in Run. cbn [trailR] in St. rewrite Nat2N.id in St.
  set (B := t + readY m - Z.of_nat a + 6 * aL p' + 2). assert (P1 : (1 <= p')%nat) by (unfold lp; lia).
  eapply evstep_progress_trans; [exact Run|]. eapply evstep_progress_trans; [exact (stands_fresh (P := p') B P1 eq_refl ltac:(unfold B; lia) St)|].
  eapply progress_evstep_trans; [exact (falls p' B _ g _ P1 ltac:(unfold B; lia))|]. unfold Start. rewrite Nat2N.id.
  replace start with (4 * readY m + 24 + 6 * aL Q - Z.of_nat (N.to_nat (6 * LpN p'))) by (unfold startY, readY; lia).
  apply (run_short m K t Tab (N.to_nat (6 * LpN p')) (train Long p' g _)); unfold readY,lp in *; lia.
Qed.
End PinchG.

(** ** counter_even_word: In numbers: the last visit and the stop of a level at both parities, and the round that changes the sizes on an even early level. *)
(* The register of the stop reads the growth of the input since the last visit, and its gap is the one that the table of the level leaves for the
   row of that visit. *)
Definition stopY m0 : Z := stopA (extra m0) m0 - lastA (extra m0) m0 + landY m0 - 2.
(* A register that keeps letters overflows at the same value as the one that keeps none. *)
Lemma kept_value e : forall q M A, exitV q (e + M) (4 * keptY e q A + 6 * aL (e + M) - 6 * aL q) = exitV (e + q) M (4 * A + 6 * aL M - 6 * aL (e + q)).
Proof.
  induction e as [|e IH]; intros q M A; [reflexivity|]. replace (S e + M)%nat with (e + S M)%nat by lia. cbn [Nat.add]. rewrite <- one_letter. etransitivity; [exact (IH q (S M) _)|].
  f_equal. unfold shiftY. cbn [Nat.add]. rewrite (Lp_S M). lia.
Qed.
Section Stop.
Variables (m0 : nat).
Local Notation p := (lp m0).
Local Notation a := (aL m0).
Local Notation b := (extra m0).
Local Notation P := (p4 (lp m0)).
Local Notation y := (lastY m0).
Local Notation V := (exitV (lastQ b m0) (stopM b m0) (lastP b m0)).
Local Notation A := (lastA b m0).
(* THE PARITY in these numbers is one factor c: the letter that the last register of an even level keeps multiplies by 4. *)
Local Notation c := (if b then 4 else 1).
Lemma last_num : c * p4 (lastQ b m0) = P /\ p4 (stopM b m0) = 4 * c * P /\
  keptY (Nat.b2n b) (lastQ b m0) y = c * y - (if b then 8 * P else 0) /\ lastP b m0 = 4 * c * y + (if b then 94 else 24) * P.
Proof.
  destruct (lev_L m0) as (L' & L0 & L1 & L2). pose proof (p4_pred p (lp_pos m0)) as E. unfold lastP, stopM, lastQ.
  destruct b; cbn [Nat.b2n Nat.add keptY]; rewrite ?Nat.sub_0_r, !fourS; unfold shiftY; [replace (S (p - 1)) with p by (pose proof (lp_pos m0); lia)|]; lia.
Qed.
(* At the last visit the larger term has one place left at a positive
   even level, two at an odd level and three at zero. The smaller term
   has at least four places left and still covers the linear cost of keeping a letter. At level zero it is needed: the larger term alone is 15/8 of P, and the
   stop crosses only from 2 P on. *)
Lemma last_size : let w := 15*y-240*a-78 in (if b then 150 else 11)*(P+Z.of_nat p)<=5*w /\ 8*w<=(if b then 243 else 63)*P.
Proof.
  cbv zeta. replace (15*y-240*a-78) with (growth m0 (lastJ m0)) by (pose proof (visitY_15 m0 (lastJ m0)); unfold lastY; lia). rewrite growth_size.
  pose proof (last_width m0) as T. set (j:=(2*lastJ m0)%nat) in *.
  pose proof (pow4_lin j) as L. pose proof (lev_am m0). pose proof (lev_pa m0).
  assert (Even:b=true -> (2<=m0)%nat) by (destruct m0 as [|[|m]]; [discriminate|discriminate|lia]).
  pose proof (scale_p4 4 j p ltac:(destruct b,(Nat.eqb_spec m0 0);lia)).
  pose proof (f_equal p4 T) as Scale. rewrite p4plus in Scale.
  destruct (Nat.eqb_spec m0 0) as [->|N].
  - cbn [extra Nat.pred Nat.even negb] in *. rewrite p4plus in Scale|-*. change (p4 1) with 4 in *. change (p4 3) with 64 in Scale. lia.
  - destruct b; [change (p4 1) with 4 in Scale|change (p4 2) with 16 in Scale]; lia.
Qed.
(* The value is the one of visit lastJ at both parities. *)
Lemma last_price : V = visitV m0 (lastJ m0) /\ 15 * V = 4096 * (P * P) - 1920 * (P * y) - 76 /\ 3 * (A - V) = (24 * c + 8) * P - 12 * c * y + 16.
Proof.
  pose proof (visit_price m0 (lastJ m0)) as V0. fold y in V0. destruct last_num as (Q' & M' & _ & Pr).
  assert (E:V=visitV m0 (lastJ m0)).
  { unfold lastP, stopM. etransitivity; [exact (kept_value (Nat.b2n b) _ (S p) y)|]. rewrite <- (proj1 (last_split b m0)). unfold visitV. f_equal. unfold visitP,lastY. destruct (lev_L m0) as (_ & L0 & L1 & _). lia. }
  split;[exact E|]. split;[lia|]. unfold lastA,exitRow. pose proof (L_A (stopM b m0)). pose proof (L_A (lastQ b m0)). destruct b;lia.
Qed.
Local Notation ka := (m0+2)%nat.
Local Notation e := (listEnd ka).
Definition stopDebt := if b then 36 * (y + P * (8 * landY m0 - 18)) else 0.
(* THE LAST MARKER. From the last visit to the stop the train has one marker more. *)
Theorem last_turn : let V' := exitV (stopQ b m0) (stopM b m0) (stopP b m0) in
  V' = 16 * V + 384 * (p4 (lastQ b m0) * (landY m0 - 2)) + 76 /\ stopA b m0 - V' = 4 * (A - V) + 3 * landY m0 - 22.
Proof using Type. exact (one_more _ _ _ _). Qed.
(* At the last visit, the next gap and the input to the stop have a fixed sum up to the cost of keeping a letter. *)
Theorem stop_balance : stopY m0 + GK ka (lastJ m0) + 3 * pK ka + 11 + stopDebt = 4096 * (P * P).
Proof.
  unfold stopY, stopDebt. destruct last_turn as [V1 A1]. destruct last_num as [EQ _]. destruct last_price as (Eq & _ & R).
  pose proof (level_balance m0 (lastJ m0)) as H. fold y in H. rewrite <- Eq in H.
  rewrite (P0K_real m0). destruct b; rewrite <- EQ in *; lia.
Qed.
(* THE END OF A LEVEL IN NUMBERS. The value of the last visit, the last gap and the input to the stop are linear in the product P y, up to terms that are
   small against Q = P P. So the one bound for the last price (last_size), times P, gives all their ranges. *)
Theorem end_limits : let M:=15*GK ka e+dK ka in let Q:=P*P in
  (0<=40*stopDebt<=Q /\ (if b then 3600*Q+12<=M<=3648*Q else 264*Q<=M<=948*Q)) /\
  (10*Q<=V<=(if b then 18 else 255)*Q /\ P<=A-V<=38*P /\ A mod 4=0) /\
  200*Q<=stopY m0<=3815*Q /\ stopY m0+2*GK ka e<=3850*Q /\ (b=true -> stopY m0<=257*Q).
Proof.
  cbv zeta. destruct last_size as (L & U). destruct (level_sizes m0) as (Pa & Am & B & _ & Sq & _).
  pose proof (Z.mul_le_mono_nonneg_l _ _ P ltac:(lia) L) as PL. pose proof (Z.mul_le_mono_nonneg_l _ _ P ltac:(lia) U) as PU. pose proof (Z.mul_le_mono_nonneg_l _ _ P ltac:(lia) B) as PB.
  pose proof (GK_val m0 (lastJ m0)) as G. fold y in G. pose proof stop_balance as R. unfold lastJ in G,R. rewrite GK_S in G,R.
  destruct last_price as (_ & VP & Row). pose proof (exitV_4 (lastQ b m0) (stopM b m0) (lastP b m0)) as V4. pose proof (P0K_real m0) as EP.
  assert (0<=P*a) by (apply Z.mul_nonneg_nonneg; lia). rewrite Pa in PL. unfold dK in *. rewrite Nat.add_sub in *. unfold stopDebt,landY in *.
  split; [clear VP Row V4 R EP|split; [split; [clear G R EP Row V4|clear G R EP VP PL PU PB]|clear VP Row V4]]; destruct b; lia.
Qed.
Definition stop_limits := proj1 end_limits.
Definition last_range := proj1 (proj2 end_limits).
Definition stop_range := proj2 (proj2 end_limits).
(* The price fixes the residue and leaves ample room for the gap.
   The change of the excess over the value is given by last_turn. *)
Lemma stop_input : stopY m0 mod 4 = 0 /\ stopY m0 + 1000 * P <= exitV (stopQ b m0) (stopM b m0) (stopP b m0) + 4.
Proof.
  destruct last_turn as [V1 T]. pose proof (level_sizes m0). pose proof last_range.
  unfold stopY,landY in *. destruct b;lia.
Qed.
(* The final visit and the stop have the same number of letters. One
   price interval supplies the crossing bound for both train lengths. *)
Lemma last_crosses : crosses (lastQ b m0) (stopM b m0) (lastP b m0) /\
  crosses (stopQ b m0) (stopM b m0) (stopP b m0).
Proof.
  pose proof (level_sizes m0). destruct last_size as (Lo & Hi). pose proof (last_split b m0) as [Split Q1].
  destruct last_num as (R & EM & _ & Pr). pose proof (room_bounds (stopM b m0)) as [U _]. pose proof (L_A (stopM b m0)) as L. rewrite EM in L.
  assert (M1 : (1 <= stopM b m0)%nat) by (unfold stopM; lia). assert (Mp : Z.of_nat (stopM b m0) <= Z.of_nat p + 2) by (unfold stopM; destruct b; cbn [Nat.b2n]; lia).
  unfold crosses,stopQ,stopP,nextP,landY. rewrite fourS,EM,Pr. clear Split.
  destruct b; repeat split; try (repeat rewrite ?Z.even_add,?Z.even_sub,?Z.even_mul; reflexivity); lia.
Qed.
(* The last round runs at both parities. *)
Theorem round_ok : roundOK b m0.
Proof.
  destruct last_size as (Lo & Hi). destruct last_num as (R & _ & K & _). pose proof (level_sizes m0). destruct (lev_L m0) as (_ & _ & L1 & _).
  pose proof (proj1 (proj2 (proj2 (proj2 last_crosses)))) as Top. pose proof (proj1 (room_bounds (S p))) as U1.
  pose proof (proj1 (room_bounds (lastQ b m0))) as UQ. pose proof (L_A (lastQ b m0)) as LQ. pose proof (proj1 (last_split b m0)) as Split.
  assert (Even : Z.even y = true) by (unfold lastY,lastJ; rewrite visitY_S, !Z.even_sub, !Z.even_mul; reflexivity).
  unfold roundOK, canTake, backP, nextPrice, landY in *. cbn [keptY]. rewrite K. split; [split; [exact Even|]|split; [split|exact Top]].
  2: rewrite !Z.even_sub, !Z.even_add, !Z.even_mul; destruct b; reflexivity.
  all: clear Top Even; destruct b; lia.
Qed.
End Stop.

(** ** start_train_move: The evaluator for the run from the blank tape and for the first table. One move takes a register over many turns in a gap. It reads the
   word of the register and checks it by writing the register back. It guesses the word at the end of the gap and checks that the difference
   of the values is paid for. Where no register can turn, the evaluator takes one step of the machine or one run of equal cells. *)
Local Open Scope N_scope.
(* Guess the digits of a register. Runs of three ones count zero digits.
   The remainder and any last zeros determine the ending. Bound the
   lengths before expanding the runs. *)
Fixpoint digits (rr:list run) : list nat * tailT :=
 match rr with
 | (S0,a)::(S1,j)::rest =>
   if (a <=? 8) then
     let q:=j/3 in let m:=j mod 3 in
     if q =? 0 then ([],if a =? 1 then t011 else t0011)
     else if q <=? 100000 then
       let '(ds,T):=if m =? 0 then digits rest else ([],if m =? 1 then t1 else t11) in
       (N.to_nat a :: repeat 0%nat (N.to_nat q - 1) ++ ds,T)
     else ([],tE)
   else ([],tE)
 | _ => ([],tE)
 end.
(* Read the letters back from their digits. The result is checked. *)
Fixpoint runLetters (D : list nat) : list ps :=
  match D with
  | a :: b :: D' => match a, b with
    | O, O => pC | O, S O => pD | O, _ => pDp | _, O => pA | _, S O => pB | _, _ => pBp end :: runLetters D'
  | _ => [] end.
(* The low digit of the last letter, if it stands in the tail *)
Definition lowDigit (T : tailT) : option nat := match T with t11 => Some 0%nat | t011 => Some 1%nat | t0011 => Some 2%nat | _ => None end.
(* The low digit may belong to the tail. Guess a head digit if the rest
   after the initial two has even length. Use 1 for a missing digit. *)
Definition readReg (rr : list run) :=
 match rr with
 | (S0,3)::rest =>
   let '(dg,T) := digits ((S0,2)::rest) in
   let d:=tl dg in
   let '(h,a,D2):=match d with x::xs=>if Nat.even (length d) then (1%nat,x,xs) else (0%nat,1%nat,d) | []=>(0%nat,1%nat,[]) end in
   let '(v,w):=match lowDigit T with Some b =>(true,runLetters (D2++[b])) | None=>(false,runLetters D2) end in
   Some (v,match T with tE=>true | _=>false end,h,a,w)
 | _=>None end.
(* A guess is checked by writing the register back on the tape. *)
Fixpoint strip (prefix rr:list run) : option (list run) :=
 match prefix,rr with
 | [], _ => Some rr
 | (a,u)::p,(b,v)::r => if sym_eqb a b && (u =? v) then strip p r else None
 | _,_ => None end.
Lemma strip_ok p rr r : strip p rr = Some r -> rr=p++r.
Proof.
 revert rr. induction p as [|[a u] p IH];intros rr E;[injection E as ->;reflexivity|].
 destruct rr as [|[b v] rr];[discriminate|]. cbn [strip] in E.
 destruct (sym_eqb_spec a b) as [->|];[|discriminate]. destruct (N.eqb_spec u v) as [->|];[|discriminate].
 exact (f_equal (cons (b,v)) (IH _ E)).
Qed.
(* The place of a word from the end, letter by letter: the number of words of its length, the place, and whether each letter may stand there. *)
Fixpoint rank (w : list ps) : Z * Z * bool :=
  match w with
  | [] => (1, 1, true)
  | x :: v => let '(l, n, ok) := rank v in
    (4 * l + 1, share l x + n, ok && match x with pA => 1 <? n | pBp | pDp => n =? 1 | _ => true end)
  end%Z.
Lemma rank_ok w : let '(l, n, ok) := rank w in l = aL (length w) /\
  (ok = true -> (1 <= n <= l)%Z /\ w = topWord (length w) (Z.to_nat n)).
Proof.
  induction w as [|x v IH]; [repeat split; lia|]. cbn [rank length Lp]. destruct (rank v) as [[l n] ok]. destruct IH as [L H]. split; [lia|]. intro E.
  apply andb_prop in E as [E M]. destruct (H E) as [B W]. split; [destruct x; cbn [share]; lia|]. rewrite W at 1. symmetry.
  apply word_front; [lia|destruct x; cbn [mayStand]; lia|destruct x; cbn [share]; lia].
Qed.
(* The base-four digits of the requested value give the letters. Keep k leading pA until the next
   digit is known. Where they have no room round up to the next number with zeros. *)
Fixpoint up (M : nat) (q : N) (k : nat) (acc : list ps) : list ps * N :=
  match M with
  | O => (repeat pA k ++ acc, q)
  | S m =>
    let a := N.land q 3 in let q := N.shiftr q 2 in
    if a =? 3 then
      if (if Nat.ltb (S k) (length acc) then true else Z.of_nat (S k) <? snd (fst (rank acc)))%Z then up m q (S k) acc
      else up m (N.succ q) 0%nat (repeat pD (S (k + length acc)))
    else up m q 0%nat (pairOf a :: repeat pA k ++ acc)
  end.
(* A value below zero asks for the first word, from which the register ends: a mark and the last word, whose letters A are written at once (top_front). *)
Definition guess (M : nat) (t : Z) : list ps * N :=
  if (t <? 0)%Z then (pDp :: repeat pA (M - 6) ++ topWord (Nat.min 5 (pred M)) (M - 5), 0) else up M (Z.to_N ((t + 3) / 4)) 0%nat [].
Definition frame v h a w := enc (regD v (lead h a) w).
(* One jump. The letters are tested last, as most registers stand in front of an object and cannot turn. The places of the two words give the
   number of turns, and each turn leaves three cells on the left. *)
Definition atRegister (c : rcfg) : option rcfg :=
  match c with
  | (C, (S0,m) :: (S1,n) :: ll, S1, rr) =>
    if m =? 2 then match readReg rr with
    | Some (v, z, h, a, w) =>
      let T := if z then tE else t1 in
      if Nat.leb a 1 && Nat.leb 1 (h + a) && Nat.leb 1 (length w) then
        match strip (regR (frame v h a w) (tin v T w)) rr with
        | Some tail =>
          let '(X, q) := guess (length w) (worth [a] w - Z.of_N (gap tail)) in
          let b := if Nat.eqb a 0 && (q =? 1) then 0%nat else 1%nat in
          let u := Z.to_N (worth [a] w - worth [b] X) in
          if (0 <? u) && Nat.eqb (length X) (length w) then
            match rank w, rank X, take_gap tail u with
            | (l, j, true), (_, k, true), Some R2 =>
              let i := (Z.of_nat b * l + k - (Z.of_nat a * l + j))%Z in
              if (0 <? i)%Z then Some (lm_out ll (3 * Z.to_N i + n) (frame v h b X) (tin v T X) R2) else None
            | _, _, _ => None end
          else None
        | None => None end
      else None
    | None => None end else None
  | _ => None end.
Theorem atRegister_ok c d l r : atRegister c = Some d -> denoteAt c l r -[tm]->* denoteAt d l r.
Proof.
  destruct c as [[[q0 ll] s] rr]. destruct q0, s, ll as [|[[] m] [|[[] n] ll]]; try discriminate. cbn [atRegister].
  destruct (N.eqb_spec m 2) as [->|]; [|discriminate]. destruct (readReg rr) as [[[[[v z] h] a] w]|]; [|discriminate]. cbv zeta. set (T := if z then tE else t1).
  destruct (_ && _)%bool eqn:B; [|discriminate]. apply andb_prop in B as [B Q]. apply andb_prop in B as [A H]. apply Nat.leb_le in A, H, Q.
  destruct (strip _ _) as [tail|] eqn:S; [|discriminate]. apply strip_ok in S as ->. destruct (guess _ _) as [X q].
  set (b := if (_ && _)%bool then 0%nat else 1%nat). assert (Hb : (b <= 1)%nat) by (unfold b; destruct (_ && _)%bool; lia). clearbody b.
  destruct (_ && _)%bool eqn:B; [|discriminate]. apply andb_prop in B as [U L]. apply N.ltb_lt in U. apply Nat.eqb_eq in L.
  pose proof (rank_ok w) as Ow. pose proof (rank_ok X) as OX. destruct (rank w) as [[l0 j] []]; [|discriminate]. destruct (rank X) as [[l1 k] []]; [|discriminate].
  destruct Ow as [-> Ow], OX as [-> OX]. destruct (Ow eq_refl) as [J W], (OX eq_refl) as [J1 W1]. rewrite L in J1, W1.
  destruct (take_gap _ _) as [R2|] eqn:G; [|discriminate]. set (i := (_ - _)%Z). destruct (Z.ltb_spec 0 i) as [I|]; [|discriminate]. intro Y. apply Some_inj in Y as <-.
  rewrite (lm_out_display ll n (frame v h a w) (tin v T w) tail), (take_gap_spec _ _ _ r G), lm_out_display.
  destruct (descend (length w) b (Z.to_nat k) Hb ltac:(lia) (Z.to_nat i) a (Z.to_nat j) ltac:(lia) ltac:(unfold i in *; clear - I J J1; lia)) as (t & _ & _ & V & _ & Run).
  rewrite <- W, <- W1 in V, Run.
  replace (N.to_nat (3 * Z.to_N i + n)) with (3 * Z.to_nat i + N.to_nat n)%nat by lia. replace (N.to_nat (Z.to_N _)) with t by lia.
  apply Run; [exact H|destruct v, z; cbn [inOK]; first [intros ->; cbn in Q; lia|tauto]].
Qed.
(* One move of a register, or else one step of the machine or one run of equal cells. *)
Definition run_step (c : rcfg) : rcfg := match atRegister c with Some d => d | None => macro c end.
Theorem steps_ok n c d l r : Pos.iter run_step c n = d -> denoteAt c l r -[tm]->* denoteAt d l r.
Proof.
  intros <-. apply Pos.iter_invariant with (Inv := fun d => denoteAt c l r -[tm]->* denoteAt d l r); [|apply evstep_refl].
  intros d H. apply (evstep_trans _ _ _ _ H). unfold run_step. destruct (atRegister d) as [e|] eqn:E; [exact (atRegister_ok _ _ l r E)|apply macro_ok].
Qed.

(** ** counter_levels: Every early level from the evaluated table of level number zero. *)
Local Open Scope Z_scope.
(* The first level has no tail, and this is its time. *)
Definition t2 : Z := 1949534393817876555141531980629348593.
(* THE BASE of the levels, run by Coq. From the shortest row of the table the register comes to one blank in front of the marker.
   In a longer row it stands at the same place and the other blanks are in front of it. *)
Definition word2 : list ps := repeat pD 57 ++ [pA;pC].
Definition count2 : N := Z.to_N (t2-235).
Lemma run_table : Pos.iter run_step (readyRuns [(S0,Z.to_N t2)]) 176107 =
  lm_out (stackN KA) count2 (regP [1%nat] word2) t1 [(S0,1%N)].
Proof. match goal with |- _ = ?x => vm_cast_no_check (eq_refl x) end. Qed.
Theorem first_table : tableAt 0 [] t2.
Proof.
  assert (Low : 4 <= t2) by (apply Z.leb_le;reflexivity). split; [exact Low|]. intros x X G R. set (e := Z.to_nat (x-t2)).
  pose proof (steps_ok _ _ _ 0inf ([S0]^^e *> mk6 *> [S0]^^G *> R) run_table) as Run.
  assert (One : forall a n r, den [(a,n)] r = [a]^^(N.to_nat n) *> r) by reflexivity.
  rewrite readyRuns_den, lm_out_display, stackN_den, !One, !lpow_add' in Run.
  destruct (of_word K1 1 59 (51 - Z.of_nat e) word2 (N.of_nat (1+e)) ltac:(right;lia) ltac:(lia) eq_refl
    ltac:(change (worth [1%nat] word2) with 52;lia)) as (y & Ry & At & Cells).
  change (cellsW word2) with 58%N in Cells. cbn [tofs] in Cells.
  set (s := atSize K1 1 59 (51-Z.of_nat e)) in *.
  assert (S : priced K1 (S (lp 0)) (t2+readY 0-x) = s).
  { unfold priced, s. change (readY 0) with 53. change (S (lp 0)) with 59%nat. f_equal. unfold e. lia. }
  exists (cfgS s y (pile []) (N.to_nat count2) ([S0]^^(1+e) *> mk6 *> [S0]^^G *> R)). split.
  - unfold stands. rewrite S. eexists. cbn [trailR]. rewrite Nat2N.id.
    split; [exact (holds (G:=N.of_nat (1+e)) (N.to_nat count2) Ry eq_refl ltac:(rewrite Nat2N.id; reflexivity))|].
    assert (Z.of_N count2 = t2-235) by reflexivity. change (readY 0) with 53. change (lp 0) with 58%nat. unfold e in *. lia.
  - rewrite At.
    replace (Z.to_nat x) with (N.to_nat (Z.to_N t2) + e)%nat by (unfold e;lia). exact Run.
Qed.
Lemma FF_P4 p : FF (2 * p + 4) = 4096 * (p4 p * p4 p).
Proof.
  unfold FF. rewrite <- Nat.add_assoc. exact (double_power p 6).
Qed.
(* With a small enough value the first marker can be taken, and the same
   estimate bounds the token even with an arbitrary linear remainder. *)
Lemma table_price p y R : let F := FF p in 0 <= y -> 1000 * (y+1) <= F -> 0 <= R <= 20 * F ->
  15*y < 44*p4 (S p) /\ 4*(F*F)+100*F <= 3*(childPrice p y+R) <= 5*(F*F)-100*F.
Proof.
  intros F Y F0 RR. pose proof (child_price p y) as E. fold F in E.
  assert (F=4*p4 (S p)) by (unfold F, FF; rewrite <-fourS; f_equal; lia).
  pose proof (Z.mul_le_mono_nonneg_l _ _ F ltac:(lia) F0). pose proof (Z.mul_nonneg_nonneg F y ltac:(lia) Y). lia.
Qed.
(* THE LEVEL. The parity of its number chooses the register of the stop (stopM, stopQ, stopP) and the mark of the last round.
   Nothing else about the step depends on it. *)
Section Level.
Variables (m0 : nat).
Local Notation b := (extra m0).
Local Notation F := (FF (2 * lp m0 + 4)).
Theorem level_stop : crosses (stopQ b m0) (stopM b m0) (stopP b m0) /\ 100000 * (aL m0 + 1) <= F /\
  landY m0 + 48 * Z.of_nat (lp m0) + 160 <= exitV (stopQ b m0) (stopM b m0) (stopP b m0) /\ landY m0 + 8 * Z.of_nat (lp m0) + 8 <= stopA b m0 <= F /\ (b = true -> 14 * stopA b m0 <= F).
Proof.
  split;[exact (proj2 (last_crosses m0))|].
  pose proof (FF_P4 (lp m0)). pose proof (level_sizes m0).
  pose proof (stop_input m0). pose proof (stop_range m0). pose proof (last_range m0).
  unfold stopY,landY in *. destruct b; lia.
Qed.
Theorem level_time : 15*(landY m0-2) < 44*p4 (S (2*lp m0+4)) /\
  4*(F*F)+100*F <= 3*levelTime m0 <= 5*(F*F)-100*F.
Proof.
  destruct level_stop as (_ & Big & _ & A & _). pose proof (FF_LpN (2*lp m0+4)).
  unfold stepTime,childToken. rewrite <- (Z.add_opp_r (childPrice _ _)), <- !Z.add_assoc.
  pose proof (lev_am m0). apply table_price; unfold landY in *; lia.
Qed.
Variables (TA : list N).
Hypothesis St : lvSt m0 TA.
Theorem level_turns : turnsAt (stopM b m0) (stopQ b m0) (stepTail b m0 TA) (stopP b m0) (landY m0).
Proof using St. exact (last_turns b m0 TA (round_ok m0) (trips (lp m0) TA _ _ _ (lp_pos m0) St (level_trips m0))). Qed.
(* A table column of the level. The input has to pay for the row of the overflow and for three quarters of F. *)
Theorem level_prefix x : 4 * stopA b m0 + 3 * F <= 4 * x -> prefixAt (S m0) (levelTail m0 TA) (levelTime m0) x.
Proof using St.
  intro Low. destruct level_stop as (C & Big & V & A & _). pose proof (lev_pa m0) as Pa.
  assert (Y0 : 28 <= landY m0) by (unfold landY; lia).
  pose proof (prefix_law (2 * lp m0 + 4) (stopM b m0) (stopQ b m0) _ _ (landY m0) x ltac:(pose proof (stop_width b m0); lia) C level_turns ltac:(pose proof (stop_width b m0); unfold stopA in A; lia) ltac:(lia) ltac:(lia)
    (proj1 level_time)) as H.
  unfold prefixAt. replace (lp (S m0)) with (2 * (2 * lp m0 + 4) + 2)%nat by (pose proof (lp_S m0); lia). rewrite readY_S, Z.add_sub_assoc.
  apply H. fold (stopA b m0). unfold landY. pose proof (FF_LpN (2 * lp m0 + 4)). pose proof (Lp_S (2 * lp m0 + 4)).
  pose proof (bias_bounds (2 * (2 * lp m0 + 4) + 2)). lia.
Qed.
End Level.
(* Level m starts from a tail K and a time t, which the table of the level before leaves. *)
Definition levelT m := match m with O => t2 | S n => levelTime n end.
Fixpoint levelK m := match m with O => [] | S n => levelTail n (tokensA n (levelK n) (levelT n)) end.
Definition levelA m := tokensA m (levelK m) (levelT m).
Theorem level_table m : tableAt m (levelK m) (levelT m).
Proof.
  induction m as [|m Tab]; [exact first_table|]. pose proof (proj2 (level_time m)).
  destruct (level_stop m) as (_ & Big & _ & A & _). pose proof (lev_am m).
  split; cbn [levelT levelK]; [lia|]. intros x X. exact (level_prefix m _ (memo_nextG _ _ _ Tab) x ltac:(lia)).
Qed.
Theorem seq_runs m : lvSt m (levelA m).
Proof. exact (memo_nextG _ _ _ (level_table m)). Qed.
#[global] Opaque lp.

(** ** counter_last_visit: The last visit of an early level and the register that stops the level. *)
Section First.
Variables (m0 : nat).
Local Notation p := (lp m0).
Local Notation ka := (m0 + 2)%nat.
Local Notation b := (extra m0).
Local Notation P0 := (P0K ka).
Local Notation J := (listEnd ka).
Variables (TA : list N).
Hypothesis St : lvSt m0 TA.
(* The run may begin at any gap i0 through J. Visit j reads its own blanks. Behind them lies the list so far, from the gap i0 on, and its next gap stands in
   front of it. *)
Local Notation gaps i n := (map (fun i => Z.to_nat (GK ka i)) (rev (seq i n))).
Local Notation lastVisitAt j T := (Start p (visK p TA (startY m0) (landY m0) j) (visitP m0 j) (visitU m0 j) ([S0]^^4 *> T)).
Local Notation stack j := (pile (visK p TA (startY m0) (landY m0) j)).
(* A visit overflows, and its row comes back in front of the stack. *)
Lemma row_back j T : (j <= J)%nat -> lastVisitAt j T -[tm]->+ ready (stack j) ([S0]^^(Z.to_nat (visitN m0 j)) *> WOv (S P0) *> [S0]^^4 *> T).
Proof.
  intro Hj. destruct (visit_room m0 j Hj) as (C & W & _). replace (S P0) with (2 * p + 4)%nat by (pose proof (P0K_real m0); lia).
  exact (visit_fresh m0 j _ _ _ (stack j) ([S0]^^4 *> T) C ltac:(lia) eq_refl ltac:(pose proof (Z.square_nonneg (p4 p)); lia)).
Qed.
Section Visits.
Variable i0 : nat.
Hypothesis First : (i0 <= J)%nat.
(* Every visit adds its gap to the list. *)
Lemma to_visit R n : (i0 + n <= J)%nat -> lastVisitAt i0 R -[tm]->* lastVisitAt (i0 + n)%nat (memR P0 4 (gaps i0 n) R).
Proof using St. clear First.
  induction n as [|n IH]; intro Hn; [rewrite Nat.add_0_r; apply evstep_refl|]. specialize (IH ltac:(lia)). replace (i0 + S n)%nat with (S (i0 + n)) in * by lia.
  destruct (visit_room m0 _ (Nat.lt_le_incl _ _ Hn)) as (_ & _ & N). pose proof (level_sizes m0).
  eapply evstep_trans; [exact (evstep_trans _ _ _ _ IH (progress_evstep _ _ _ (row_back _ _ (Nat.lt_le_incl _ _ Hn))))|].
  eapply evstep_trans; [exact (visit_next m0 TA St (i0 + n) (Z.to_nat (visitN m0 (i0 + n))) (visitF m0 (i0 + n)) _ Hn ltac:(lia) ltac:(lia))|].
  rewrite Start_split, <- (lpow_add' _ 4), seq_S, rev_app_distr. apply evstep_refl.
Qed.
(* THE LAST VISIT is one more step. At a positive even level its register takes two markers and keeps a letter, elsewhere it takes one.
   Either way it overflows at the same value. Its row of lastA blanks stands in front of the list. *)
Theorem last_row R : lastVisitAt i0 R -[tm]->+
  ready (pile (levelTail m0 TA)) ([S0]^^(Z.to_nat (lastA b m0)) *> WOv (2*p+4) *> [S0]^^4 *> memR P0 4 (gaps i0 (S J - i0)) R).
Proof.
  pose proof (stop_width b m0) as Width. unfold stopQ in Width. destruct (last_split b m0) as [Sp Hq]. pose proof (proj1 (round_ok m0)) as Take.
  pose proof (proj1 (last_crosses m0)) as C. destruct (visit_room m0 J (le_n _)) as (_ & _ & N). pose proof (level_sizes m0).
  pose proof (proj1 (last_price m0)) as Value. pose proof (proj1 (proj1 (last_range m0))) as V. rewrite Value in V. unfold lastJ in V.
  eapply evstep_progress_trans; [|exact (visit_fresh m0 (S J) _ _ _ _ _ C ltac:(lia) Value ltac:(lia))].
  pose proof (to_visit R (J - i0) ltac:(lia)) as Go. replace (i0 + (J - i0))%nat with J in Go by lia. eapply evstep_trans; [exact Go|].
  eapply evstep_trans; [exact (progress_evstep _ _ _ (row_back _ _ (le_n _)))|].
  eapply evstep_trans; [exact (visit_turns m0 TA St _ _ J (Z.to_nat (visitN m0 J)) (visitF m0 J) _ Sp Hq Take (proj1 (proj2 (proj2 C))) (le_n _) ltac:(lia) ltac:(lia) ltac:(lia))|].
  rewrite N2Nat.inj_add, Nat2N.id, train_zeros, <- (lpow_add' _ 4). replace (S J - i0)%nat with (S (J - i0)) by lia. rewrite seq_S, rev_app_distr.
  replace (i0 + (J - i0))%nat with J by lia. apply evstep_refl.
Qed.
End Visits.
(* THE STOP. The row of the last visit turns to the register of the stop, as in the table, and this register passes the list. It meets the frozen word behind
   its gap and leaves a row of digits on the left side. Only the value of the row and its cells are known, whatever its digits are.
   Every later wake of the stop reads just these two numbers (row_rep). *)
Definition StopRow st := wokenRow (2 * p + 5) 1 (2 * p4 (2 * p + 6) - 4 - 2 * stopY m0) (lastA b m0 - 80 * aL m0 + 8 * Z.of_nat p + 6) st.
Theorem stop_real i0 R : (i0 <= J)%nat -> exists st, StopRow st /\ lastVisitAt i0 R -[tm]->+
  launch P0 (ls (pile (levelTail m0 TA)) st) (memR P0 4 (gaps i0 (S J - i0)) R).
Proof.
  intro I0.
  destruct (level_stop m0) as (CX & _). destruct (stop_input m0) as [Mod Room]. pose proof (stop_width b m0) as Wd. pose proof (stop_range m0) as YR.
  destruct (level_sizes m0) as (Pa & Am & PL & XP & PP & _). pose proof (last_range m0) as LR.
  pose proof (double_power p 6) as Q6. change (p4 6) with 4096 in Q6. destruct CX as (N1 & M1 & Hi & Ev & Lo).
  destruct (fresh_digits _ _ M1 Hi) as (x & G & Rx & Cells & At).
  set (g := N.to_nat (Z.to_N (exitV (stopQ b m0) (stopM b m0) (stopP b m0) + 4 - stopY m0))).
  assert (Hg : Z.of_nat g = exitV (stopQ b m0) (stopM b m0) (stopP b m0) + 4 - stopY m0 /\ 4 <= Z.of_nat g) by (unfold g; clear - Room XP; lia).
  pose proof (fall_step _ _ (stopP b m0) g N1 M1 ltac:(apply Z.even_spec in Ev as [z Ez]; exists z; clear - Ez; lia) Lo (proj2 Hg)) as Fall.
  replace (exitV _ _ _ + 4 - Z.of_nat g) with (stopY m0) in Fall by (clear - Hg; lia). replace (stopM b m0 + stopQ b m0 + 3)%nat with (2 * p + 5)%nat in Fall by (clear - Wd; lia).
  assert (Fresh : comes (priced K1 (stopM b m0) (stopP b m0)) (6 * aL (stopM b m0) - stopP b m0 + 4 * Z.of_nat (stopM b m0) + 8) (freshReg (stopM b m0) (stopP b m0))).
  { exists x, G, 2%nat. split; [exact Rx|]. split; [exact Cells|]. intros l r. rewrite At. apply evstep_refl. }
  destruct (stops (2 * p + 3) ltac:(clear; lia) (comes_step Fall Fresh) ltac:(clear - YR XP; lia)) as (st & Row & Run).
  exists st. unfold StopRow. split.
  - replace (S (2 * p + 5)) with (2 * p + 6)%nat in Row by lia.
    match type of Row with wokenRow _ _ _ ?c _ => replace (lastA b m0 - 80 * aL m0 + 8 * Z.of_nat p + 6) with c; [exact Row|] end.
    pose proof (wake_width (stopQ b m0)). cbn [length cells Dd]. unfold stopY, stopA, landY, exitRow in *. clear - Hg H Wd. lia.
  - assert (A2 : 0 <= lastA b m0) by (clear - LR PP XP;destruct b; lia).
    eapply progress_trans; [exact (last_row i0 I0 R)|].
    specialize (Run (pile (levelTail m0 TA)) (memR P0 4 (gaps i0 (S J - i0)) R)).
    replace (S (2 * p + 3)) with (2 * p + 4)%nat in Run by lia. rewrite <- (P0K_real m0), (debc_K ka) in Run.
    eapply evstep_progress_trans; [|exact Run].
    apply (level_turns m0 _ St); [clear - LR PP XP Pa PL Wd; destruct b; lia|clear - Room A2 XP;unfold stopY,stopA,exitRow in *;lia].
Qed.
End First.

(** * 5. A level *)
(* Two blocks make one visit of the trail, a row like the others, and the trail feeds the tower of rows. One induction carries all rows to their last visit;
   then the last register comes back over everything, and where it ends the next level opens. *)

(** ** level_death: An early level from its first row to its death, and the price of a level. *)
(* The turn in front of a level pays the toll of its train. *)
Definition turnPrice m := levelT m + 8 * aL (lp m) + readY m + 6.
(* THE PRICE OF A LEVEL from visit i on. This visit reads its own blanks, and the register that dies behind the last visit uses its toll more.
   The visits live on what they leave each other, so the death leaves the rest of the gap of visit i. *)
Definition startPrice (i n : nat) : Z := Z.of_N (visitU n i) + 4 + tollL (P0K (n + 2)).
(* A row in front of the tail pays the turn and the level up to its death. *)
Definition levelRowPrice (m : nat) : Z := turnPrice m + startPrice 0 m.
(* THE LEFT SIDE BELOW THE LIST OF A LEVEL: the row that the stop has left, on the stack of the level. Only the value and the cells of the row are known. *)
Definition stopped n (base:side) := exists st, base = ls (pile (levelK (S n))) st /\ StopRow n st.
Definition diesAt ka l (i gd : nat) (R : side) : Q * tape :=
  CHr (leftFrom ka i l) [] [Tp] (openTrain Short (P0K ka) gd R).
(* Each possible starting gap reaches the same register. It leaves the suffix beginning at that gap. *)
Theorem at_death i n Fb (g : nat) R : let p := lp n in (i <= listEnd (n+2))%nat -> Z.of_N Fb = startPrice i n + Z.of_nat g ->
  exists base, stopped n base /\ Start p (visK p (levelA n) (startY n) (landY n) i) (visitP n i) Fb R -[tm]->+ diesAt (n+2) base i g R.
Proof.
  intros p I E. set (P0 := P0K (n + 2)).
  pose proof (toll_nonneg P0). unfold startPrice in E. fold P0 in E |- *.
  assert (Pay : Z.of_nat (Z.to_nat (tollL P0) + g) = tollL P0 + Z.of_nat g) by lia.
  replace Fb with (visitU n i + N.of_nat (4 + (Z.to_nat (tollL P0) + g)))%N by lia. rewrite Start_split, lpow_add, Str_app_assoc.
  destruct (stop_real n _ (seq_runs n) i ([S0]^^(Z.to_nat (tollL P0) + g) *> R) I) as (st & Row & Run).
  eexists. split; [exact (ex_intro _ st (conj eq_refl Row))|]. eapply progress_trans; [|exact (dies KE P0 ltac:(unfold P0, P0K; lia) _ _ g R Pay)].
  eapply progress_evstep_trans; [exact Run|]. apply visit_loop; lia.
Qed.
(* A return with extra blanks can start the suffix at the following gap.
   Its own gap and the extra blanks pay the toll together. *)
Theorem row_death n j y g R : (S j<=listEnd (n+2))%nat -> visitN n j<=Z.of_nat y ->
 GK (n+2) j + Z.of_nat y - visitN n j = tollL (P0K (n+2)) + Z.of_nat g ->
 exists base,stopped n base /\ ready (pile (visK (lp n) (levelA n) (startY n) (landY n) j)) ([S0]^^y *> R) -[tm]->+
 diesAt (n+2) base (S j) g R.
Proof.
 intros J Y D.
 pose proof (GK_low (n+2) j).
 assert (F : Z.of_N (Z.to_N (startPrice (S j) n + Z.of_nat g)) = startPrice (S j) n + Z.of_nat g)
  by (pose proof (toll_nonneg (P0K (n+2))); unfold startPrice; lia).
 destruct (at_death (S j) n _ g R J F) as (base & St & Run). exists base. split; [exact St|].
 refine (evstep_progress_trans _ _ _ _ (visit_next n _ (seq_runs n) j y _ _ J Y _) Run).
 rewrite F. unfold startPrice. lia.
Qed.
(* A regular level from its first row to its death. *)
Theorem pinch_death m a gd R : (exists X,R = mk6 *> X) -> Z.of_nat a = levelRowPrice m + Z.of_nat gd ->
  exists base, stopped m base /\ ready (pile (levelK m)) ([S0]^^a *> R) -[tm]->+ diesAt (m+2) base 0 gd R.
Proof.
  intros (X & ->) Ha. unfold levelRowPrice,turnPrice in Ha.
  set (g := Z.to_nat (startPrice 0 m + Z.of_nat gd)). assert (E : Z.of_nat g = startPrice 0 m + Z.of_nat gd)
    by (unfold g,startPrice;pose proof (toll_nonneg (P0K (m+2)));lia).
  destruct (at_death 0 m (N.of_nat g) gd (mk6 *> X) (Nat.le_0_l _) ltac:(lia)) as (base & St & Run). exists base. split; [exact St|].
  exact (progress_trans _ _ _ _ (pinch_gap m _ _ (level_table m) a g 0 X ltac:(lia)) Run).
Qed.

(** ** root_shift: The trail is the row below the root. Two blocks make one visit. Every fourth visit
   goes on to the root, by the same law as the calls of the higher rows. *)
Local Open Scope nat_scope.
Section Trail.
Variables k s : nat.
Definition trailRow := levelRow k 0.
Definition trailSeed := firstK k (6+s).
Local Notation d := trailRow.
Local Notation r := trailSeed.
(* The pair visited at date h has the price of the row at that date. Its
   mass grows by 256 at every visit and by 1021 at every older marker. *)
Lemma trail_price h : firstK k (pairAt s h)=valueAt d r h 0.
Proof.
 unfold valueAt. rewrite Nat.sub_0_r. induction h as [|h IH];[unfold pairAt;rewrite Nat.add_0_r;reflexivity|].
 replace (pairAt s (S h)) with (pairAt s h+2) by (unfold pairAt;lia). cbn [Nat.iter nat_rect] in *.
 rewrite firstK_next,IH by (unfold pairAt;lia). reflexivity.
Qed.
Hypothesis K : 2<=k.
(* The bits of a level against its unit. *)
Lemma bits_unit : (2^pK k=8*p4 (lp (k-2)))%Z.
Proof. replace (pK k) with (3+2*Z.of_nat (lp (k-2)))%Z by (unfold P0K;lia). rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity. Qed.
(* THE MASS OF A PRICE at the visit h and the marker j, in powers of two. Visits and markers multiply it as in every row, by 256 and by 1021. The mass
   of the first price is exact, and a growth by 1021 instead of 1024 costs at most one bit per block of eight and a fifth (growth_bits). *)
Theorem trail_scale h j : j<=h -> let c:=capital d (valueAt d r h j) in let t:=Z.of_nat j in
 let n:=Z.of_nat (bitsAt k s h j) in let a:=(2^pK k)%Z in let X:=p4 (PK k) in
 (a*c<=255*17*X*2^n /\ 255*43*X*2^(n-t/8)<=4*(a*c))%Z.
Proof.
 intros E c t n a X. set (w:=(16^Z.of_nat (4+s)*(256^Z.of_nat (h-j)*1021^t))%Z). set (q:=p4 (lp (k-2))).
 assert (N:(2*Z.of_nat k+19+4*Z.of_nat (4+s)+8*Z.of_nat (h-j)+10*t=n)%Z) by (unfold n,bitsAt,pairAt,t;lia).
 assert (Mass:c=(17*5916*((360*aL (k-2)+207)*w)*((160*q+1)*(30720*(q*q)-1)))%Z).
 { unfold c. rewrite mass_mark. change (capital d r) with (vL 256 (crK k) (firstK k (6+s))).
   rewrite first_mass,GK_form,FF_pair,(proj1 (pair_scale k)) by lia. fold q. change (6+s-2) with (4+s). change (dlam d) with 256%Z.
   unfold gainAt,growth,w. change (muL 256) with 1021%Z. fold a t. ring. }
 destruct (growth_bits (Z.of_nat k) (Z.of_nat (4+s)) (Z.of_nat (h-j)) t ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (W & Hi & Lo).
 fold w in W,Hi,Lo. rewrite N in Hi,Lo. rewrite <-p4_eq,(uK_l k K) in Hi,Lo. rewrite Mass. clear Mass N.
 pose proof (lev_am (k-2)) as Am. pose proof (unit_big (k-2)) as Big. fold q in Big. set (l:=aL (k-2)) in *.
 set (u:=((160*q+1)*(30720*(q*q)-1))%Z). pose proof (four_pos (PK k)) as X0. fold X in X0.
 assert (U:(600*X<=a*u<=601*X)%Z).
 { unfold X,a. rewrite bits_unit,(proj2 (pair_scale k)). fold q. unfold u. clear - Big Am. assert (Q:(q*q<=q*q*q /\ 32*(q*q*q)<=q*q*q*q /\ q<=q*q)%Z) by nia. lia. }
 assert (V:(w<=l*w)%Z) by (clear - W Am;nia). clearbody c n a X w u l. clear - W Hi Lo X0 U V.
 (* Compare the coefficients first, then multiply by the scale. *)
 set (b:=((360*l+207)*w)%Z). assert (C:(0<=b /\ 5916*601*b<=255*2^n /\ 255*43*2^(n-t/8)<=4*17*5916*600*b)%Z) by (unfold b;clear - V W Hi Lo;lia).
 destruct C as (B & C0 & C1), U as (U0 & U1). clearbody b. clear - B C0 C1 U0 U1 X0.
 apply (Z.mul_le_mono_nonneg_l _ _ b B) in U0,U1. apply (Z.mul_le_mono_nonneg_r _ _ X (Z.lt_le_incl _ _ X0)) in C0,C1.
 split;lia.
Qed.
(* Each pair of bits that the width has to spare pays for a four. *)
Lemma mass_cap h j q : j<=h -> bitsAt k s h j+2*q<=P0K k -> (p4 q*capital d (valueAt d r h j)<=255*17*p4 (PK k))%Z.
Proof.
 intros E F. pose proof (proj1 (trail_scale h j E)) as Up. cbv zeta in Up. set (n:=Z.of_nat (bitsAt k s h j)) in *.
 assert (S:(p4 q*2^n<=2^pK k)%Z).
 { rewrite p4_eq. change 4%Z with (2^2)%Z. rewrite <-Z.pow_mul_r,<-Z.pow_add_r by (unfold n;lia). apply Z.pow_le_mono_r;lia. }
 pose proof (four_pos (PK k)). pose proof (four_pos q). apply (Z.mul_le_mono_nonneg_l _ _ (255*17*p4 (PK k)) ltac:(lia)) in S.
 apply (Z.mul_le_mono_nonneg_l _ _ (p4 q) ltac:(lia)) in Up. apply (Z.mul_le_mono_pos_l _ _ (2^pK k) ltac:(apply Z.pow_pos_nonneg;lia)). lia.
Qed.
(* The shift of the row is small against its scale. *)
Lemma shift_small : (1<=2^pK k /\ 75<=crK k /\ 1000*(2^pK k*crK k)<=p4 (PK k))%Z.
Proof.
 pose proof (unit_big (k-2)). pose proof (lev_am (k-2)). rewrite bits_unit,(proj2 (pair_scale k)). set (q:=p4 (lp (k-2))) in *.
 assert (C:(75<=crK k<=20000*q)%Z) by (unfold crK,dK;fold q;lia). split;[lia|]. split;[exact (proj1 C)|].
 pose proof (Z.mul_le_mono_nonneg_l _ _ q ltac:(lia) (proj2 C)). assert (Q:(1000000*(q*q)<=(q*q)*(q*q))%Z) by (apply Z.mul_le_mono_nonneg_r;clear - H H0;nia). lia.
Qed.
(* One count for all contacts: below the size the price pays for an ordinary visit, and from it on the price is above AP. The two bounds meet
   through seven older contacts. *)
Theorem price_index h j : j<=h -> let x:=valueAt d r h j in let P:=PK k in let n:=bitsAt k s h j in
 (n<P0K k -> callable P x /\ (x<=AP P)%Z) /\ (P0K k+j/8<=n -> (AP P<x)%Z).
Proof.
 intros E x P n. pose proof (L_A P). pose proof (bias_bounds P). pose proof (proj1 (A_big P (PK_large k))) as Big.
 destruct shift_small as (A1 & Sh). fold P in Sh. assert (Small:(1000*crK k<=p4 P)%Z) by (clear - A1 Sh;nia).
 assert (M:capital d x=(255*x+crK k)%Z) by reflexivity. split.
 - intro Day. pose proof (mass_cap h j 1 E ltac:(pose proof (pK_l k);unfold n,bitsAt in *;lia)) as Cap. change (p4 1) with 4%Z in Cap. fold x P in Cap.
   unfold callable,chargeAt,AP. lia.
 - intro Day. destruct (trail_scale h j E) as (_ & Lo). cbv zeta in Lo. fold n x P in Lo. pose proof (Nat2Z.inj_div j 8).
   assert (A:(2^pK k<=2^(Z.of_nat n-Z.of_nat j/8))%Z) by (apply Z.pow_le_mono_r;lia). apply (Z.mul_le_mono_nonneg_l _ _ (255*43*p4 P) ltac:(lia)) in A.
   assert (Above:(255*43*p4 P<=4*capital d x)%Z) by (apply (Z.mul_le_mono_pos_l _ _ (2^pK k) ltac:(apply Z.pow_pos_nonneg;lia));lia).
   unfold AP. lia.
Qed.
(* The mass of the first price is a large multiple of four, so the trail starts with an odd number of at least six, like every row. *)
Lemma trail_viable : viable d r.
Proof.
 pose proof (lev_am (k-2)) as Am. pose proof (unit_big (k-2)) as Big.
 split;[split;[exact (PK_large k)|]|].
 { unfold trailRow. cbn [levelRow dlam dkap]. unfold crK,dK. lia. }
 pose proof (first_mass k (6+s) ltac:(lia)) as M. rewrite FF_pair in M. unfold vL in M. fold r in M. set (i:=6+s-2) in M.
 pose proof (GK_low k i) as Low. pose proof (four_pos (S (P0K k))) as F. split.
 - pose proof (Z.mul_le_mono_nonneg_l 1 (30*(4*p4 (S (P0K k)))-1) (15*GK k i+dK k) ltac:(unfold dK;lia) ltac:(lia)).
   unfold crK,dK in *. lia.
 - rewrite GK_form in M. unfold crK in M. set (z:=((160*p4 (lp (k-2))+1)*growth (k-2) i*(30*(4*p4 (S (P0K k)))-1))%Z).
   replace (17*493*_*_)%Z with (4*(25143*z))%Z in M by (unfold z;ring). lia.
Qed.
(* The machine in front of the gaps A of the row at the date h, where the pair of that visit is next. *)
Definition trailState l : visitState := fun A h=>listAt k (pairAt s h) l A.
Theorem trail_service l M : (forall j,j<M -> S (pairAt s j)<=listEnd k) -> serves (PK k) (rowIn d r) M (trailState l).
Proof.
 intros F h J A c At. specialize (F h J). pose proof (trail_price h) as Price.
 pose proof (marker_band d r h 0 trail_viable) as Low. change (valueAt d r h 0) with (rowIn d r h) in *. unfold firstK in Price. unfold trailState in *. replace (pairAt s (S h)) with (pairAt s h+2) by (unfold pairAt;lia).
 set (i:=pairAt s h) in *. destruct (pair_fee k _ F) as (Cost & _). destruct (pair_fee k (i-2) ltac:(lia)) as (Top & _). pose proof (four_pos (PK k)). split;[lia|].
 replace (rowIn d r h) with (Z.of_nat (Z.to_nat (tok1 k (i-2)))-pairCost k i)%Z by lia. exact (pair_at k i (Z.to_nat (tok1 k (i-2))) l A c F ltac:(lia) At).
Qed.
(* At visit h the slot lies at the marker h/2. Its count bounds the time of every kind of visit, at a gap or a word. *)
Lemma visit_budget h : let n:=bitsAt k s h (h/2) in (n<P0K k -> ordinary d r h) /\ (ordinary d r h -> n<P0K k+h/2/8).
Proof.
 intro n. destruct (price_index h (h/2) ltac:(pose proof (Nat.Div0.mul_div_le h 2);lia)) as (Early & Late). fold n in Early,Late. split.
 - intro Day. apply ordinary_call;[exact trail_viable|]. exact (proj1 (Early Day)).
 - intro Paid. pose proof (proj1 (price_range d r h Paid)) as A. change (dP d) with (PK k) in A. unfold rowPrice in A. lia.
Qed.
End Trail.
(* THE END OF THE TRAIL is its row after the last visit j, with the n
   markers that the head has passed and the exposed one. X stands behind. *)
Definition marksLeft k s j n := passGaps (trailRow k) (trailSeed k s) (S j) n++[sixGap (PK k)].
Definition trailTailAt k s j n l X := trailState k s l (trailR (marksLeft k s j n) X) (S j).
(* Both opening kinds can pay for the trail. The bounds on the cut
   use the regular opening at level three. *)
Theorem trail_window m : let o:=childAt m in let k:=S m+2 in let s:=origin o in let a:=1-s in
 let j:=lastVisit m in let F:=4^(S m) in
 let h:=4*bound_age m+(8+2*a) in
 funded (trailRow k) (trailSeed k s) h /\
 (h<S j /\
  (forall t,ordinary (trailRow k) (trailSeed k s) t -> t+8<14*F+2*a) /\
  121*F+16*a<=8*S j+52 /\ S j+9<=16*F+2*a).
Proof.
 intros o k s a j F h. assert (A:s<=1) by (unfold s;destruct o;repeat constructor).
 assert (O:a+s=1) by (unfold a;lia).
 pose proof (bound_exact m) as Age. pose proof (level_scale k (S m) eq_refl) as Budget.
 rewrite Nat.pow_succ_r' in Budget.
 split.
 { split;[apply trail_viable;lia|].
   assert (Fits:exists q n,14*h<=3*q<=14*h+2 /\ PK k=q+n).
   { exists ((14*h+2)/3),(PK k-(14*h+2)/3). pose proof (Nat.div_mod_eq (14*h+2) 3). pose proof (Nat.mod_upper_bound (14*h+2) 3 ltac:(lia)).
     pose proof (list_count k). unfold h,k,PK in *. lia. }
   destruct Fits as (q & n & Q & Size).
   pose proof (mass_cap k s ltac:(lia) 0 0 (3+q) (le_n _) ltac:(unfold bitsAt,pairAt,h,k in *;lia)) as Cap.
   exists 4,n. cbn [trailRow levelRow dlam dP]. split;[discriminate|]. split;[|lia]. apply (Z.mul_le_mono_pos_l _ _ _ (four_pos q)).
   rewrite Size,!p4plus in Cap. change (p4 3) with 64%Z in Cap.
   change (valueAt (trailRow k) (trailSeed k s) 0 0) with (trailSeed k s) in Cap. unfold capital in *. cbn [trailRow levelRow dlam dkap] in *.
   pose proof (Z.mul_pos_pos _ _ (four_pos q) (four_pos n)). lia. }
 assert (Level:3+s<=k) by (unfold k,s,o;destruct m;[exact (le_n _)|];unfold origin;destruct (childAt _);lia). unfold h.
 destruct (last_visit m) as (_ & _ & Count & _). pose proof (proj1 (trail_ends m)). fold o s k in Count. fold j in Count. unfold bitsAt,pairAt in Count.
 unfold F. rewrite Nat.pow_succ_r'. unfold k in *. split;[lia|]. split;[|lia].
 intros t Paid. pose proof (proj2 (visit_budget k s ltac:(lia) t) Paid) as High.
 pose proof (Nat.div_mod_eq t 2). pose proof (Nat.mod_upper_bound t 2 ltac:(lia)). pose proof (Nat.Div0.mul_div_le (t/2) 8).
 unfold bitsAt,pairAt in High. unfold k in *. lia.
Qed.

(** ** row_tenth: The tenth visit of the contact row, and the descent from the opening through all rows up to it. *)
(* The first crossing of the far side leaves a suffix of size s to s+2.
   The second adds the size of the next register and one. *)
Definition secondTail q (Tail:nat->Prop) p := (11<=p /\ p+5<=q) /\ forall x,S p+q<=x<=S p+q+2 -> Tail x.
Lemma leaf_answers {Stop} P s R Open : P+5<=s ->
 (forall a p v,s<=p<=s+2 -> priceBand p v -> Open v (farWord true a p)) ->
 (forall l src,Stop l R src -> suffix_crosses s l src) -> answers Stop (payment P Open) R.
Proof.
 intros H Keep Leaf l c Hold. destruct (Leaf l c Hold) as (a & p & v & Fits & Good & Run).
 exists (farWord true a p),v. split;[|exact (progress_evstep _ _ _ Run)].
 exact (conj (price_room P p _ ltac:(lia) Good) (Keep a p v Fits Good)).
Qed.
(* The second crossing returns the seed of the next register and the
   suffix that stays behind it. *)
Definition lastCall C Tail v T := (Z.of_nat v<=64*p4 (2*C+1))%Z /\ tailAt Tail T.
Lemma second_cross C Tail T : tailAt (secondTail (S C) Tail) T -> answers (rowStop true (S C)) (payment C (lastCall C Tail)) T.
Proof.
 intros (s & p & <- & Scale & Fits). pose proof Scale as (L & High).
 apply (leaf_answers C (S p+S C) _ _ ltac:(lia)).
 - intros a y v Size (_ & Hi). split;[|exists a,y;exact (conj eq_refl (Fits y Size))].
   pose proof (compare_p4 y (2*C+1) ltac:(lia)). pose proof (four_pos (2*C+1)). lia.
 - exact (fun l src=>direct_leaf s p (S C) l src Scale).
Qed.
(* The gap must pay for a word even after losing 64 scales. It must
   also leave the next register in range for its first crossing. *)
Definition firstPrice P v :=
 roomy P (Bare (N.of_nat v),None) /\ (Z.of_nat v<=8*p4 (Pnx P))%Z.
Lemma wide_price P p v : 2*P+8<=p -> S (S p)<=Pnx P -> priceBand p v -> firstPrice P v.
Proof.
 intros Small Large (V & W). pose proof (four_pos P) as Pos. pose proof (compare_p4 _ _ Large).
 pose proof (scale_p4 8 (P+P) p ltac:(lia)) as L. rewrite p4plus in L.
 unfold firstPrice. cbn [roomy slotFloor]. split;[pose proof (Z.mul_le_mono_nonneg_r 1 (p4 P) (p4 P) ltac:(lia) ltac:(lia));lia|rewrite !fourS in *;lia].
Qed.
(* A loose row asks with its first visit: it merges and stops in what stands behind it. A wide gap pays for a block, and its call asks. *)
Definition loose P D v T := (2*Z.of_nat v<=p4 (PEof P))%Z /\ answers (rowStop false (PEof P)) D T.
Definition row_tenth_wide P D v T := firstPrice P v /\ answers (rowStop true (S (Pnx P))) D T.
(* What a row asks before it makes its own first call, by the number a of markers that it has then. On a line it is loose, a contact row starts inside a block,
   and an ordinary row is loose first and then makes a whole block. *)
Definition starts P a New := match a with 0=>loose P New | 1=>row_tenth_wide P New | _=>loose P (row_tenth_wide P New) end.
Theorem first_call d r U a (B:visitState) M Open c :
 let P:=dP d in let C:=Pnx P in let New:=payment C Open in
 ordinary d r U -> a<=2 -> 2*a+4<=U -> serves P (rowIn d r) M B -> 2*a+5<=M -> opened P (starts P a New) c (fun Y=>B Y 0) ->
 opened C Open c (fun Y=>overV B d r a Y 0).
Proof.
 intros P C New Paid Few HU Flat HM Above. pose proof (viable_size _ _ (proj1 Paid)) as RP.
 destruct (pay_first P _ c _ ltac:(unfold P;lia) Above) as (T & v & W & c0 & (_ & First) & Placed0 & Fall & Here). clear Above.
 change (B (rowAt d r 0 (WithTrain W,None) T) 0 c0) in Here.
 pose proof (fun u H=>shorter d r U u Paid H) as F.
 (* The first merge, at date 0, and what the call of a block asks. *)
 assert (First1:forall D,loose P D v T -> exists T' y mid,D y T' /\ c0 -[tm]->+ mid /\ B (rowAt d r 1 (Bare (N.of_nat y),None) T') 1 mid).
 { intros D (Low & Ans). exact (answered (loose_exit d r U v W Paid ltac:(lia) Low Placed0 T c0 _ (proj2 (Flat 0 ltac:(lia) _ _ Here))) Ans). }
 assert (Asks:forall h D y R x k src,h<=U -> row_tenth_wide P D y R -> called B d r h (N.of_nat y) x k R src ->
   exists T' u mid,D u T' /\ src -[tm]->+ mid /\ B (rowAt d r h (Bare (N.of_nat u),None) T') h mid).
 { intros h D y R x k src Hh ((_ & Top) & Ans) (_ & Call & Stop). refine (answered Call (fun l c1 H=>Ans l c1 (Stop (F h Hh) _ _ _ _ H))). rewrite nat_N_Z. exact Top. }
 assert (Answer:exists T' y mid,New y T' /\ c0 -[tm]->+ mid /\ B (rowAt d r (localDate a 0) (Bare (N.of_nat y),None) T') (localDate a 0) mid).
 { destruct a as [|[|[|a]]];[exact (First1 New First)| | |lia].
   - assert (Full:roomy P (WithTrain W,None)) by (destruct First as ((Room & _) & _);cbn [roomy] in Room|-*;unfold placed in Placed0;lia).
     exact (Asks 3 New v T _ _ c0 ltac:(lia) First (block d r 0 W _ eq_refl (F 2 ltac:(lia)) Full Placed0 M B ltac:(lia) Flat T c0 Here)).
   - destruct (First1 _ First) as (T1 & y & c1 & Wide & Hit & At).
     destruct (Asks 5 New y T1 _ _ c1 ltac:(lia) Wide (four_rows d r 1 (N.of_nat y) eq_refl (F 4 ltac:(lia)) (proj1 (proj1 Wide)) M B ltac:(lia) Flat T1 c1 At))
       as (T' & u & dst & Good & Go & Back). exists T',u,dst. exact (conj Good (conj (progress_trans _ _ _ _ Hit Go) Back)). }
 destruct Answer as (T' & y & mid & (V & Opened) & Run & Back).
 set (h:=localDate a 0) in *.
 assert (Call:ordinary d r (h+3)) by (apply (shorter _ _ _ _ Paid);unfold h,localDate;lia).
 assert (Room:roomy P (Bare (N.of_nat y),None)).
 { pose proof (seven_sizes (P+P) C ltac:(unfold C,Pnx;lia)) as Bound.
   rewrite p4plus in Bound. cbn [roomy slotFloor]. clear - V Bound. nia. }
 destruct (four_rows d r h (N.of_nat y) (local_odd a 0) Call Room M B ltac:(unfold h,localDate;lia) Flat _ _ Back) as (Send & Service & _). rewrite nat_N_Z in Send.
 replace (h+4) with (localDate a 1) in Service by (unfold h,localDate;lia).
 apply (opened_after _ _ _ _ _ (progress_trans _ _ _ _ Fall Run)). do 3 eexists. exact (conj (conj V Opened) (conj Send (deliver Service))).
Qed.
(* The first call returns at date seven. The contact row then makes
   ordinary visits up to date nine at level two and ten after that. *)
Theorem tenth_contact d r m Tail (B:visitState) c :
 let P:=dP d in let C:=Pnx P in let v:=returnFields d r 1 0 m in
 ordinary d r (m-1) -> 8<=m<=10 -> serves P (rowIn d r) 10 B -> opened P (starts P 1 (payment C (lastCall C Tail))) c (fun Y=>B Y 0) ->
 exists T u,tailAt Tail T /\ ranged (2*C+1) u /\ slotOK P v /\ pricesFit d r m (m/2) /\
 exists dst,c -[tm]->+ dst /\ B (rowAt d r m v (tapeOf (singleton C u) T)) m dst.
Proof.
 intros P C v Paid H Flat Above.
 apply (first_call d r (m-1) 1 B 10 _ c Paid ltac:(lia) ltac:(lia) Flat ltac:(lia)) in Above.
 destruct (pay_first C _ c _ ltac:(unfold C,Pnx;lia) Above) as (T & y & u & c0 & (_ & Hi & Suffix) & Seed & Fall & Start). exists T,u.
 destruct (to_cut d r m 1 0 (R:=tapeOf (singleton C u) T) Paid ltac:(change (7<=m<=10);lia) Flat ltac:(lia) Start) as (_ & Slot & Fit & dst & Run & At).
 split;[exact Suffix|]. split;[unfold placed in Seed;unfold ranged;lia|]. split;[exact Slot|]. split;[exact Fit|].
 exists dst. exact (conj (progress_evstep_trans _ _ _ _ Fall Run) At).
Qed.
(* A row with l rows behind it receives the price of the crossing and a
   promise for its loose visit, which opens the row behind it. Behind
   the contact the last register itself is opened. *)
Fixpoint tenth_opens (Tail:nat->Prop) l P {struct l} := match l with
 | 0=>lastCall P Tail
 | S a=>starts P (match a with 0=>1 | S _=>2 end) (payment (Pnx P) (tenth_opens Tail a (Pnx P))) end.
(* THE FIRST CROSSING of the far side opens the contact row, whatever register makes it: below the rows it is the one that the last row has sent,
   at level two the third register of the level, since the trail is the contact row. The second crossing then leaves a suffix in Tail. *)
Lemma first_cross {Stop} P s R Tail : let C:=Pnx P in 11<=s -> 2*P+8<=s -> s+6<=C -> (forall p x,s<=p<=s+2 -> S p+S C<=x<=S p+S C+2 -> Tail x) ->
 (forall l src,Stop l R src -> suffix_crosses s l src) -> answers Stop (payment P (tenth_opens Tail 1 P)) R.
Proof.
 intros C Nine Low High Fits Cross. apply (leaf_answers P s R _ ltac:(lia));[|exact Cross]. intros a p u Size Price.
 split;[exact (wide_price P p u ltac:(lia) ltac:(fold C;lia) Price)|]. apply second_cross. exists a,p.
 split;[reflexivity|]. split;[lia|exact (fun x=>Fits p x Size)].
Qed.
(* A line starts behind the first crossing, a regular level before it. *)
Definition replies Tail l P e G Rear := let Kept:=kept G Rear in let New:=payment P (tenth_opens Tail (S l) P) in
 (128*p4 e<=Z.of_nat G)%Z /\ (forall T,Kept true e T -> answers (rowStop true (S P)) New T) /\
 (0<l -> let h:=e+P+4 in (128*p4 h<=Z.of_nat G)%Z /\
   forall v T,priceBand h v -> Kept false h T -> New v T).
(* The deficit P-e shrinks by one per row. Its final value W-E
   determines the entry height of every preceding row. The opening gap
   pays at height E, so each earlier height is also paid for. *)
Lemma receives k m E G (o:bool) j v (Tail:nat->Prop) :
 let W:=PL k (S m) in let f:=E+W+4 in let s:=(if o then S v else v)+f in
 let R:=farWord o j v in
 11<=v /\ v+5<=f -> (128*p4 E<=Z.of_nat G /\ 64*Z.of_nat G<=p4 f)%Z ->
 2*W+8<=s /\ s+6<=Pnx W -> (forall x p,s<=p<=s+2 -> S p+S (Pnx W)<=x<=S p+S (Pnx W)+2 -> Tail x) ->
 forall l i e,let P:=PL k (S i) in i+l=m -> 12<=e -> e+l+8<=P -> E+P=e+W+l -> replies Tail l P e G (behind o R).
Proof.
 intros W f s R Far Gap Wide Fits l. induction l as [|l IH];intros i e P Depth Low High Balance.
 - assert (i=m) by lia. subst i. change P with W in Balance,High |- *. replace e with E in * by lia.
   split;[exact (proj1 Gap)|]. split;[|lia]. intros T Held.
   apply (first_cross W s T Tail ltac:(lia) ltac:(lia) ltac:(lia) (fun p x Size=>Fits x p Size)).
   intros L x. exact (far_cross o j v G (S W) E f L T x ltac:(lia) ltac:(unfold f;lia) Far Gap Held).
 - set (h:=e+P+4). set (g:=e+3*P+9). set (Kept:=kept G (behind o R)).
   destruct (IH (S i) g ltac:(lia) ltac:(unfold g;lia) ltac:(change (g+l+8<=Pnx P);unfold Pnx,g;lia)
     ltac:(change (E+Pnx P=g+W+l);unfold Pnx,g;lia)) as (Money & Front & _).
   assert (Fund:forall p,p<=g -> (128*p4 p<=Z.of_nat G)%Z) by (intros p Small;pose proof (compare_p4 p g Small);lia).
   assert (Paid:(128*p4 h<=Z.of_nat G)%Z) by (apply Fund;unfold h,g;lia).
   pose proof (scale_p4 4 h (PEof P) ltac:(unfold h,PEof;lia)) as Room.
   assert (Back:forall v T,priceBand h v -> Kept false h T -> payment P (tenth_opens Tail (S (S l)) P) v T).
   { intros u T Price Held. split;[exact (price_room P h u ltac:(unfold h;lia) Price)|].
     split;[unfold priceBand in Price;lia|]. intros L c Stop.
     destruct (rear_turns o R G false (PEof P) h g T ltac:(unfold h,PEof;lia) ltac:(unfold h,g,PEof;lia) Money Held _ _ Stop)
       as (U & y & (Band & Left) & Run).
     exists U,y. split;[|exact Run]. split;[exact (wide_price P g y ltac:(unfold g;lia) ltac:(unfold g,Pnx;lia) Band)|exact (Front U Left)]. }
   split;[apply Fund;unfold g;lia|]. split;[|exact (fun _=>conj Paid Back)]. intros T Held left src At.
   destruct (rear_turns o R G true (S P) e h T ltac:(lia) ltac:(unfold h;lia) Paid Held _ _ At)
     as (T' & u & (Value & Next) & Run).
   exists T',u. exact (conj (Back _ _ Value Next) Run).
Qed.
(* How level n+2 starts, for every n: the list has opened the trail, and the far side will answer for the n rows below the trail. *)
Definition registerAt o n base Tail c := let k:=n+2 in let P:=PK k in let C:=Pnx P in
 opened P (starts P (1-origin o) (payment C (tenth_opens Tail n C))) c (fun Y=>trailState k (origin o) base Y 0).

(** ** opening_root: How a level opens its trail, and the entry height before the root. *)
(* THE OPENING OF A LEVEL, from pair s: 0 on a regular level, 1 on a line. The register of pair s has a margin and dies somewhere behind the gap gd; its parent
   reads the gap that this leaves and dies as well, and the register behind it opens pair s+2. Then it crosses what lies behind the trail, and with its price
   the list opens the trail: the turn of pair s+4 is the one before the first date.
   The openings differ only in the two premises: what the first register leaves, and how the third one crosses it. *)
Theorem ascent k s L gd R (First New:nat->side->Prop) : let p:=P0K k in let P:=PK k in 2<=k -> s<=1 ->
 (forall e B,margin 3 (p4 (p-3)) K1 (2*wide p+1+1) 0 e -> (Z.of_nat B mod 4=3 /\ Z.of_nat B<=16*p4 p)%Z ->
  answers (fun l r=>holding e B l ([S0]^^gd *> r)) (fun y T=>(256*p4 (S p)<=Z.of_nat y)%Z /\ First y T) R) ->
 (forall y T h,First y T -> (Z.of_nat y-64*p4 (S p)<=Z.of_nat h<=Z.of_nat y /\ Z.of_nat h mod 4=Z.of_nat y mod 4)%Z ->
  answers (rowStop true (S P)) (payment P New) (train Short (S (S p)) h T)) ->
 opened P New (diesAt k L s gd R) (fun Y=>trailState k s L Y 0).
Proof.
 intros p P K Few Die Cross. pose proof (proj1 (list_count k)) as Long.
 destruct (open_pair k s ltac:(lia)) as (st & G & D & F & Start).
 destruct (first_exit p G (P0_min k) F) as (e & B & M & Bs & Go).
 destruct (Go (ls (leftFrom k (s+2) L) st) ([S0]^^gd *> R)) as (m & d & X & Run & Hold).
 destruct (Die e B M Bs _ _ Hold) as (T1 & y & (Y & Lf) & Fall).
 destruct (back_to_parent k st m y D X Y (leftFrom k (s+2) L) T1) as (u1 & h & Ub & Hb & H4 & Back).
 destruct (opening k s u1 ltac:(lia) Ub h L T1) as (c1 & Read & Held).
 replace (2*P0K k+3) with (S P) in Held by (unfold P,PK;lia).
 destruct (Cross y T1 h Lf (conj Hb H4) _ _ Held) as (R1 & v & Pay & Move). pose proof Pay as (V & _).
 apply (opened_after _ _ _ (ready (leftFrom k (s+2+2) L) ([S0]^^v *> R1))).
 { eapply progress_trans;[exact (Start L (train Short p gd R))|].
   eapply evstep_progress_trans;[exact Run|]. eapply evstep_progress_trans;[exact Fall|]. eapply evstep_progress_trans;[exact Back|].
   exact (progress_evstep_trans _ _ _ _ Read Move). }
 clear - K Few Long V Pay. pose proof (four_pos P).
 destruct (pair_fee k (s+2+2) ltac:(lia)) as (Cost & _). fold P in Cost.
 exists R1,v,(Z.of_nat v-pairCost k (s+2+2))%Z. split;[exact Pay|]. split;[lia|].
 unfold trailState. replace (pairAt s 0) with (s+2+2+2) by (unfold pairAt;lia). exact (pair_at k (s+2+2) v L R1 _ ltac:(lia) ltac:(lia) (evstep_refl _ _)).
Qed.
(* The first height is measured before the crossing at row 0. On a line
   the opening walks over two trains, ending at the corresponding exit height. *)
Definition firstHeight (o:bool) m :=
 if o then 5*lp (S m)+13 else next_size (P0K (S m+2)).
(* THE REGULAR OPENING. The first register stops in the gap gd. The third reads the short train and crosses the whole rear, and reaches the gap that is left.
   What it does there is the premise: at level two the gap is short, later it is long. *)
Theorem regular_opening ka L R d gd New : let p:=P0K ka in let P:=PK ka in 2<=ka -> (0<=d)%Z -> (3*p4 (S (wide p))+d<=Z.of_nat gd)%Z ->
 (forall g,(d<=Z.of_nat g<=Z.of_nat gd)%Z ->
  answers (fun l r=>toGap 3 (2*p) KE 1 (next_size p) l ([S0]^^g *> r)) (payment P New) R) ->
 opened P New (diesAt ka L 0 gd R) (fun Y=>trailState ka 0 L Y 0).
Proof.
 intros p P K D Room Far. pose proof (P0_min ka) as Pm. fold p in Pm.
 pose proof (seven_sizes p (wide p) ltac:(unfold wide;lia)) as C. pose proof (four_pos p) as Zp. rewrite fourS in Room.
 pose proof (fourS (2*p)) as W. replace (S (2*p)) with (wide p) in W by (unfold wide;lia).
 apply (ascent ka 0 L gd R (fun y T=>exists g,((p4 (wide p)<=4*Z.of_nat (y+2) /\ Z.of_nat y<=8*p4 (wide p)) /\ Z.of_nat y mod 4=1 /\ d<=Z.of_nat g<=Z.of_nat gd)%Z /\
   T=leftBy K1 1 (wide p) ([S0]^^g *> R)) New K (Nat.le_0_l _)).
 - fold p. intros old B M0 (B4 & Bs0) l e0 Hold.
   destruct (margin_end 3 _ K1 1 (wide p) 0 old (Z.lt_le_incl _ _ (four_pos _)) ltac:(unfold wide;lia) (le_n 1) ltac:(unfold top;lia) M0) as (V & -> & _ & Pay & Need).
   destruct (gap_end l gd R Hold (le_n 1) ltac:(unfold wide;lia) ltac:(lia)) as (y & Y & Die). destruct M0 as ((I & E & Res) & _). injection E as <-.
   unfold endGap in Y,Pay. cbn [tofs] in Y,Pay. unfold bres in Res.
   do 2 eexists. split;[split;[|eexists;split;[|reflexivity]]|exact (progress_evstep _ _ _ Die)].
   all:clear - Y Pay Res Need B4 Bs0 Room D C Zp;rewrite ?fourS;lia.
 - fold p P. intros y T h (g & (Band & Y4 & Gap) & ->) (Hb & H4) l c Stop. rewrite fourS in Hb. rewrite Y4 in H4.
   apply (Far g Gap). replace (wide p) with (S (2*p)) in Stop by (unfold wide;lia). replace (S P) with (2*p+3) in Stop by (unfold P,PK;fold p;lia).
   exact (pair_trains true (2*p) (next_size p) (q:=2*p+3) (n:=S (S p)) (h:=h) ltac:(clear - Pm;unfold next_size;lia)
     ltac:(clear - Hb H4 Band C Zp W;lia) Stop).
Qed.
(* The first ascent of a level. Behind the first gap lies the rear itself, so the register dies in that gap. The next one reads all that
   the two falls have left and dies there too. The trail then makes the first call of a row, at date 2.
   The answer pays four more visits, which give the root its seed. *)
Theorem regular_ascent m base R gd Tail : let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 replies Tail m (PL ka 1) q gd (behind false R) ->
 registerAt false (S m) base Tail (diesAt (S m+2) base 0 gd R).
Proof.
 intros ka p q (Big & Ans & _). assert (K:2<=ka) by (unfold ka;lia).
 pose proof (four_pos q) as Zq. pose proof (P0_min ka) as P. fold p in P.
 pose proof (compare_p4 (S (wide p)) q ltac:(unfold q,next_size,wide;lia)) as Early.
 refine (regular_opening ka base R (Z.of_nat gd-32*p4 q)%Z gd _ K ltac:(lia) ltac:(fold p;lia) _).
 fold p q. intros g (Far & Max) l c Pass.
 destruct (margin_gap Pass ltac:(lia) ltac:(unfold q,next_size;lia) ltac:(lia)) as (v & f & Price0 & Gap & Back).
 eexists _,v. split;[|exact (progress_evstep _ _ _ Back)]. split;[exact (price_room (PK ka) q v ltac:(unfold q,next_size,PK;fold p;lia) Price0)|]. split.
 - exact (wide_price (PK ka) q v ltac:(unfold q,next_size,PK;fold p;lia) ltac:(unfold q,next_size,Pnx,PK;fold p;lia) Price0).
 - apply Ans. exists f. split;[lia|reflexivity].
Qed.

(** ** contact_height: The heights of the register before and after the contact row, and the size of the suffix behind it. *)
Local Open Scope sym_scope.
(* Both widths use the next contact size W less p and thirteen cells.
   The shift gives room m + 4p = 16(T + 2F + 1) on the preceding level. *)
Definition room m := let k:=S m+2 in PL k (S m)-P0K k-13.
Definition tailWidth m x := 7*room m+2<=x<=8*room m+2.
(* The suffix behind the rows of level n+2. At level two it is what the run from the blank tape has left. *)
Definition suffixWidth n := match n with O=>fun p=>1883<=p<=1887 | S m=>tailWidth m end.
(* LEVEL n+2 BEGINS at c: the list opens the trail, and the far side answers for the n rows below it with a suffix of a known size. *)
Definition begins n c := exists base,stopped n base /\
 registerAt (childAt (pred n)) n base (suffixWidth n) c.
Definition endWin m q := room m<q /\ 2*q<=3*room m+2.
(* Centering the two size recurrences relates a contact both to the
   width available from the trail and to the next contact. *)
Lemma centered k i : k=i+2 ->
 let T:=PL k i in let F:=4^i in
 N.to_nat 368*F=3*P0K k+11 /\ 3*(F*(PK k+3))=3*T+F+8 /\
 room i+4*P0K k=16*(T+2*F+1).
Proof.
 intros K T F. set (W:=PL (S k) (S i)).
 pose proof (level_scale k i K) as P. pose proof (level_scale (S k) (S i) ltac:(lia)) as Q.
 rewrite Nat.pow_succ_r' in Q. fold F in P,Q.
 pose proof (size_at k i ltac:(lia)) as A. pose proof (size_at (S k) (S i) ltac:(lia)) as B.
 fold T W in A,B. rewrite (fourS k) in B. rewrite (fourS i) in B.
 assert (Fi:p4 i=Z.of_nat F) by (unfold F;rewrite Nat2Z.inj_pow;reflexivity).
 replace (p4 k) with (16*Z.of_nat F)%Z in A,B by (replace k with (2+i) by lia;rewrite p4plus,Fi;reflexivity).
 rewrite Fi in A,B. split;[exact P|]. split;[unfold PK;clear - A P;nia|].
 assert (R:W=16*T+32*F+40) by (clear - A B;nia).
 unfold room. change (S i+2) with (S (i+2)). rewrite <-K. fold W.
 pose proof (row_floor (S k) 1 (S i) ltac:(lia):Pnx (PK (S k))<=W) as Floor. unfold Pnx,PK in Floor. lia.
Qed.
(* The entry height is the row width plus its index, less a fixed amount.
   At the contact the height and the suffix together have room for two crossings. *)
Theorem window (o:bool) m q j : let k:=S m+2 in let e:=firstHeight o m in
 let P:=PL k 1 in endWin m q ->
 2*P0K k+22<=q-6 /\ forall G,(p4 (q-6)<=Z.of_nat G<=p4 (q+3))%Z ->
 replies (tailWidth m) m P e G (behind o (farWord o j q)).
Proof.
 intros k e P Win. set (W:=PL k (S m)). set (h:=e+W+m-P). set (f:=h+W+4).
 set (s:=(if o then S q else q)+f).
 (* A line starts at half the regular height, rounded up. *)
 assert (First:5*P0K k+10<=2*e /\ e<=5*P0K k+10).
 { unfold e,firstHeight,next_size. fold k.
   pose proof (P0K_real (S m)) as Scale. fold k in Scale. destruct o;lia. }
 pose proof (row_floor k 1 (S m) ltac:(lia):P<=W) as LP.
 assert (Few:2*m+200<=P0K k) by (pose proof (list_count k);lia).
 assert (H:h+P=e+W+m) by (unfold h;lia). assert (Exit:f=h+W+4) by reflexivity.
 unfold endWin,room in Win. cbv zeta in Win. fold k W in Win.
 assert (Root:P=8*P0K k+16) by (unfold P;cbn [PL];unfold Pnx,PK;lia).
 assert (Tight:q+f<=s<=S q+f) by (unfold s;destruct o;lia).
 split;[lia|]. intros G Gap.
 pose proof (seven_sizes h (q-6) ltac:(lia)) as Low.
 pose proof (seven_sizes (q+3) f ltac:(lia)) as High.
 assert (Paid:(128*p4 h<=Z.of_nat G /\ 64*Z.of_nat G<=p4 f)%Z) by (clear - Gap Low High;lia).
 refine (receives k m h G o j q (tailWidth m) _ Paid _ _ m 0 e eq_refl _ _ H).
 (* What remains are the two entry bounds and the widths of the two crossings. *)
 all: unfold tailWidth,room;fold k W P f s;unfold Pnx;clearbody e h f P W s;
      clear - Win LP Few H Exit First Root Tight;intros;lia.
Qed.

(** ** stack_rows: The rows of a level run through their turns down to the root, by one induction over the table. *)
Local Open Scope nat_scope.
(* After the last call, the parent can be a table row or the trail. *)
Section Slot.
Variables (d:ldat) (r:Z) (u a h:nat).
Hypotheses (Paid:ordinary d r (u-1)) (Tail:localDate a (S h)<=u<=localDate a (S h)+3).
Local Notation P := (dP d).
Let Pl := proj1 Paid.
Let RA := viable_size _ _ Pl.
Local Notation towerAP := AP.
Variable f : nat.
Hypothesis Cl : settled f d r u.
(* Three visits after the call an older word is behind the fee, and the two prices before the cut made its cost. At the other dates nothing is asked. *)
Lemma found : finds f P (returnFields d r a h u).
Proof.
 unfold returnFields. cbv zeta. remember (u-localDate a (S h)) as s eqn:S0. destruct s as [|[|[|[|s]]]];[exact I..| |lia].
 apply (cost_clear f P);first [apply (price_nonneg d r _ Pl)|apply Cl;lia].
Qed.
Local Notation v := (returnFields d r a h u).
Local Notation initialMarks := (a+2*S h).
(* The same induction takes a table row to its deadline and the trail to its last pair.
   At the cut the row can make its first turn if the price is too high. After one turn it can keep its slot. *)
Theorem to_deadline m A X c : u<=m ->
 (u<m -> within d r u=false) -> serves P (rowIn d r) m A -> overV A d r a X h c ->
 exists z l dst,c -[tm]->* dst /\ A (rowTape d r m z l X) m dst /\ rowList d r initialMarks m z l /\
 (S u<m -> exposed d r (pred m) z l) /\ (within d r u=false -> makesTurn d r u initialMarks m z l).
Proof.
 intros L.
 induction L as [|m L IH];intros Past Walk Start.
 - destruct (to_cut d r u a h (R:=X) Paid Tail Walk (le_n _) Start) as (Phase & Slot & Fit & dst & Run & At).
   assert (Date:1+2*initialMarks+phaseR v=u) by (rewrite Phase;unfold localDate in *;lia).
   exists (u/2),(slotList P v),dst. split;[exact Run|]. split;[exact At|].
   split;[exact (slot_state d r u initialMarks _ Date Slot Fit ltac:(lia))|]. split;[lia|].
   intro Stop. exact (slot_turn d r u initialMarks _ Date Pl Slot Fit f Cl Stop found).
 - destruct (IH (fun J=>Past (le_S _ _ J)) (fun j J=>Walk j (le_S _ _ J)) Start)
     as (z & l & mid & Go & At & _ & _ & One).
   destruct (Walk m (le_n _) _ _ At) as (Fee & _).
   destruct (One (Past (le_n_S _ _ L)) Fee) as (l1 & Row1 & Due & Exposed & Turn).
   destruct (Turn X) as (T & E & Head). rewrite E in At. pose proof (proj1 (usable d r m)) as Z.
   set (z1:=wideMarker d r m) in *. pose proof (Nat.Div0.mul_div_le m 2).
   pose proof (proj2 (emitted_tags d r m Pl) T) as Pass.
   destruct (visit (proj2 (Walk m (le_n _) _ _ At)) (passes_turn Pass Head)) as (dst & Run & Next). exists z1,l1,dst.
   split;[exact (evstep_trans _ _ _ _ Go (progress_evstep _ _ _ Run))|]. split;[exact Next|]. split;[exact Row1|].
   split;[exact (fun I=>Exposed (le_S_n _ _ I))|]. intros _. apply (kept_turn d r u initialMarks f Pl Cl (S m) z1 l1 (le_S _ _ L) Row1).
   pose proof (mark_grows d r m z1 Pl ltac:(lia)). split;[apply Nat.div_le_lower_bound;lia|lia].
Qed.
End Slot.

(** ** stack_tower: THE INDUCTION OVER THE ROWS: a row that is opened takes the rows behind it to their last visits and then goes to its own. All that is left
   is one list that a large register can read. *)
(* The rows from entry i up to the contact leave one list. At the contact width R the list can be read.
   Its cell count lies between the two costs at i, less the cost 13R+30 of the ten visits at the contact. *)
Definition behindRow P R j l :=
 P<=R /\ follows R l /\ j*(P+3)+3*P<=cellsOf l+13*R+30 /\ cellsOf l+13*R+30<=j*(P+4)+3*P.
Lemma empty_row R : behindRow R R 10 [].
Proof.
 split;[exact (le_n _)|]. split;[exact (follows_nil R)|]. cbn [cellsOf list_sum List.map fold_right]. lia.
Qed.
(* Counting each child visit at Pnx P+4 costs four passes of width P+3.
   Joining the lists therefore cancels the child deadline. *)
Lemma rise d r j h z l b R : let P:=dP d in localDate 2 (S h)<=j ->
 rowList d r (2+2*S h) j z l ->
 behindRow (Pnx P) R h b -> behindRow P R j ((marksOf (passGaps d r j z)++l)++b).
Proof.
 intros P Tail Row (Rn & Good & Low & High).
 destruct (whole_list d r _ j z l Row) as (G & C).
 destruct Row as (_ & Count & _).
 split;[change (P<=R);unfold Pnx in Rn;lia|]. split;[exact (follows_app R _ _ (follows_up _ _ _ Rn G) Good)|].
 rewrite cellsOf_app. change (dP d) with P in Count.
 assert (D:(1+2*(2+2*S h))*(P+3)+3*P=3*(Pnx P)+h*(Pnx P+4)+3) by (unfold Pnx;ring).
 assert (J:j*(P+4)=j*(P+3)+j) by ring. assert (H:h*(Pnx P+4)=h*(Pnx P+3)+h) by ring.
 clear - D J H Low High Count C Tail. unfold localDate,Pnx in *. lia.
Qed.
(* The first complete block of the trail begins at date 3, or 1 on a line. *)
(* With l rows above this row, the deadline plus three has leading
   coefficient 13 on the scale 4^l. At the contact this leaves only 10. *)
Definition dateBounds l m := bound_age l<m /\ m+3<14*4^l.
(* Four visits buy one call. At the table the first block starts at marker
   two. At the trail it starts at one or zero. The first call comes two
   dates earlier for each missing marker, hence the term 2a. *)
Theorem calendar a l u : a<=2 -> 4*bound_age l+(8+2*a)<u -> u-1+8<14*4^(S l)+2*a ->
 exists h,localDate a (S h)<=u<=localDate a (S h)+3 /\ dateBounds l h.
Proof.
 intros A Low High. exists ((u-localDate a 1)/4).
 pose proof (Nat.div_mod_eq (u-localDate a 1) 4). pose proof (Nat.mod_upper_bound (u-localDate a 1) 4 ltac:(lia)).
 rewrite Nat.pow_succ_r' in High. unfold dateBounds,localDate in *. lia.
Qed.
Section Tower.
Variable N:nat.
Local Notation k := (S N+2).
Local Notation towerRow i := (levelRow k i).
Local Notation R := (dP (towerRow (S N))).
Variable Tail:nat->Prop.
Local Notation P i := (dP (towerRow (S i))).
(* A row is opened. It makes its first call, which opens its child. Run the
   child through every row up to the contact, then take the row to its deadline.
   Only the last use, at the trail, needs to open up the returned list. *)
Theorem life : forall l i r a m B c,let d:=towerRow i in let b:=4*bound_age l+(8+2*a) in
 i+l=N -> a<=2 -> b<m -> (forall t,t<m -> ordinary d r t -> t+8<14*4^(S l)+2*a) ->
 funded d r b -> serves (dP d) (rowIn d r) m B ->
 opened (dP d) (starts (dP d) a (payment (P i) (tenth_opens Tail (S l) (P i)))) c (fun Y=>B Y 0) ->
 exists T' w h b z L dst,tailAt Tail T' /\ holdAt R w /\ dateBounds l h /\ localDate a (S h)<=m /\ behindRow (P i) R h b /\
 rowList d r (a+2*S h) m z L /\ (localDate a (S h)+4<m -> exposed d r (pred m) z L) /\
 c -[tm]->+ dst /\ B (rowTape d r m z L (tapeOf b (tapeOf w T'))) m dst.
Proof.
 fix IH 1. intros l i r a m B c d b I A Long Upper Fund All Found.
 destruct (cut_window _ _ _ m (paidBefore _ _ _ Fund) Long) as (Late & Limit & End & Past). set (u:=boundary_at _ m) in *.
 destruct (calendar a l u A Late (Upper (u-1) ltac:(lia) End)) as (h & Dates & Day).
 set (s:=rowSend d r a 0). set (C:=overV B d r a).
 pose proof (bound_exact l). unfold b in *.
 (* Four visits below pay for each visit above, both in money and on the tape. *)
 assert (Child:funded (towerRow (S i)) s (bound_age l)).
 { pose proof (shorter _ _ _ (localDate a 1+2) End ltac:(unfold localDate;lia)) as Pay.
   destruct (child_row d r a 0 Pay) as (Viable & Mass & _). replace (localDate a 0) with (S (2*a)) in Mass by (unfold localDate;lia).
   exact (funded_child d r (2*a) (bound_age l) _ Fund Viable Mass). }
 assert (Walk:serves (P i) (rowIn (towerRow (S i)) s) h C) by exact (parent_service d r a h u m End (conj (proj1 Dates) Limit) All).
 (* The contact makes ten visits. Every other child opens the next row. *)
 assert (Trip:exists T' w b dst,tailAt Tail T' /\ holdAt R w /\ behindRow (P i) R h b /\
    c -[tm]->+ dst /\ C (tapeOf b (tapeOf w T')) h dst).
 { pose proof (paidBefore _ _ _ Child) as Paid. destruct Day as (Low & High).
   assert (Next:opened (P i) (tenth_opens Tail (S l) (P i)) c (fun Y=>C Y 0)) by exact (first_call d r _ a B m _ c (paidBefore _ _ _ Fund) A ltac:(lia) All ltac:(lia) Found).
   destruct l as [|l];cbn [bound_age] in *.
   - replace i with N in * by lia.
     assert (h=10) by (cbn [Nat.pow] in High;lia). subst h.
     destruct (tenth_contact (towerRow (S N)) s 10 Tail _ c Paid ltac:(lia) Walk Next)
       as (T1 & u1 & Suffix & Band & (_ & Pay & Word) & (Len & Gs) & dst & Finish & At).
     unfold rowAt,rowTape in At. rewrite <-tapeOf_marks,<-!tapeOf_app in At.
     exists T1. eexists. exists (@nil obj),dst. split;[exact Suffix|]. split;[|exact (conj (empty_row R) (conj Finish At))].
     do 3 eexists. exists u1. split;[rewrite <-!List.app_assoc;reflexivity|]. split;[exact (viable_size _ _ (proj1 Paid))|].
     split;[exact Len|]. split;[exact Gs|]. split;[exact Pay|]. exact (conj Word Band).
   - destruct (IH l (S i) s 2 h C c ltac:(lia) (le_n _) Low (fun t D _=>ltac:(lia)) Child Walk Next)
       as (T2 & w & j & f & z & L & mid & Suffix & Hold & _ & Span & Behind & Row & _ & Finish & At).
     exists T2,w,((marksOf (passGaps (towerRow (S i)) s h z)++L)++f),mid.
     split;[exact Suffix|]. split;[exact Hold|]. split.
     + exact (rise _ _ _ _ _ _ _ _ Span Row Behind).
     + split;[exact Finish|]. rewrite !tapeOf_app,tapeOf_marks. exact At. }
 destruct Trip as (T' & w & f & mid & Suffix & Hold & Behind & Finish & At).
 pose proof (clear_after k i r u ltac:(lia) ltac:(lia)) as Clear.
 destruct (to_deadline d r u a h End Dates _ Clear m B _ mid Limit Past All At)
   as (z & L & dst & Up & Rest & Row & Exp & _).
 exists T',w,h,f. exists z,L,dst. split;[exact Suffix|]. split;[exact Hold|]. split;[exact Day|].
 split;[lia|]. split;[exact Behind|].
 split;[exact Row|]. split;[intros J;apply Exp;lia|]. split;[exact (progress_evstep_trans _ _ _ _ Finish Up)|exact Rest].
Qed.
End Tower.

(** ** wake_level_end: The register at the end of a level wakes the frozen word, and the cells up to the next marker. *)
Local Open Scope Z_scope.
Lemma GK_mod4 m0 j : GK (m0 + 2) j mod 4 = 0.
Proof. pose proof (GK_val m0 j). lia. Qed.
(* Without a head digit a register reads the train of a frozen word of size p down to the value zero. *)
Lemma reads_short p q Y x : let J := afterValue p Y in (1 <= p)%nat -> 2 <= J ->
  StepOKL (atSize KE 0%nat q (Y - 2)) (train Short p (N.to_nat x)) (tlenN (dtsN p) + (14 + N.to_nat x)) (atSize K1 0%nat ((2 + (q + p))%nat) (16 * J - 16 - Z.of_N x)).
Proof.
  intros J P L. pose proof (train_read KE p (2*q+1+0)%nat Y Short x (Row K1 false 2 16)
    ltac:(discriminate) (or_intror eq_refl) P eq_refl (N2Z.is_nonneg x) ltac:(discriminate) ltac:(fold J; lia)) as T.
  unfold atSize. replace (2*(2+(q+p))+1+0)%nat with (4+(2*p+(2*q+1+0)))%nat by lia. replace (16 * J - 16 - Z.of_N x) with (16 * (J - 2) + 16 - Z.of_N x) by lia. exact T.
Qed.
(* The register reads that train and one marker with H blanks behind it. *)
Lemma reads_stop p q Y x H : let q1 := (2 + (q + p))%nat in let V := 16 * afterValue p Y - 16 - Z.of_nat x in
  (1 <= p)%nat -> Z.of_nat x mod 4 = 1 -> 24 <= V -> V + 9 <= 4 * p4 q1 -> (6 <= H)%nat ->
  StepOKL (atSize KE 0%nat q (Y - 2)) (fun r => train Short p x (mk6 *> [S0]^^H *> r)) (trainMass p+(14+x)+(6+H)) (atSize K1 0%nat (S q1) (4 * V + 28 - Z.of_nat H)).
Proof.
  intros q1 V B Hx V1 V2 HH. pose proof (reads_short p q Y (N.of_nat x) B ltac:(unfold V in V1; lia)) as T. rewrite Nat2N.id, nat_N_Z in T. fold q1 V in T.
  pose proof (marker K1 (2*q1+1+0) V (N.of_nat H) ltac:(discriminate) ltac:(lia) ltac:(rewrite pow_dig by lia; lia)) as M.
  assert (O : Z.odd V = true) by (apply Z.odd_spec; exists ((V - 1) / 2)%Z; unfold V; clear - Hx; lia). unfold markPlus in M. rewrite O, nat_N_Z in M.
  unfold Read in M. rewrite Nat2N.id in M. unfold atSize. replace (2*S q1+1+0)%nat with (S (S (2*q1+1+0))) by lia. exact (StepOKL_trans _ _ _ _ _ _ _ T M).
Qed.

(** ** wake_level_count: The same end of a level in numbers: the cells in front of the word, and the value of the register that the left end starts there. *)
(* The size q of the register of a level, in the letters of the table of the level. *)
Notation qE m := (4 * lp m + 11)%nat.
(* THE UNIT of the last gaps and of the registers of a level: X = 4 ^ PK. A register of the size qE has the range 256 X. *)
Notation unitX m := (p4 (PK (m + 2))).
Lemma size_unit m : qE m = (PK (m + 2) + 3)%nat /\ p4 (S (qE m)) = 256 * unitX m /\
  let P := p4 (lp m) in unitX m = 65536 * (P * P * P * P).
Proof.
  pose proof (P0K_real m) as E. assert (Q : qE m = (PK (m + 2) + 3)%nat) by (unfold PK; lia). split; [exact Q|].
  replace (S (qE m)) with (4 + PK (m + 2))%nat by lia. split; [exact (p4plus 4 _)|].
  rewrite (proj2 (pair_scale (m + 2))), Nat.add_sub. reflexivity.
Qed.
Section LevelCount.
Variables (m0 : nat).
Local Notation p := (lp m0).
Local Notation a := (aL m0).
Local Notation F := (FF (2 * lp m0 + 4)).
(* The cells of the list and of the register at the stop: the input of the last visit, up to a term of the level, and the last gap. *)
Definition ClE : Z := lastA (extra m0) m0 - 264 * a + 3 * GK (m0 + 2) (listEnd (m0 + 2)) + 28 * Z.of_nat p + 32.
(* The last visit fixes both residues. Its size and the last gap also
   bound the cells that the next register must find. *)
Lemma stop_bounds : 0 <= ClE <= F - 1000 * (a + 1) /\ ClE mod 4 = 0 /\ levelTime m0 mod 4 = 1.
Proof.
  pose proof (last_range m0). pose proof (GK_mod4 m0 (listEnd (m0 + 2))).
  split.
  - destruct (level_sizes m0) as (Pa & _ & Big & _ & Sq & _).
    pose proof (GK_low (m0 + 2) (listEnd (m0 + 2))).
    pose proof (GK_cap (m0 + 2) (listEnd (m0 + 2)) (le_n _)) as Cap. rewrite (proj1 (pair_scale _)),Nat.add_sub in Cap.
    rewrite FF_P4. unfold ClE. destruct (extra m0);lia.
  - split;[unfold ClE;lia|]. pose proof (proj1 (stop_input m0)) as Y. unfold stopY in Y.
    unfold stepTime,childToken,childPrice. rewrite Lp_S. unfold landY in *. lia.
Qed.
(* F is the square root of the range of this register, and the numbers of the level are small against it. *)
Lemma unit_square : F * F = 256 * unitX m0 /\ 1000 * (a + 1) <= F.
Proof.
  destruct (size_unit m0) as (_ & <- & _). split; [unfold FF; rewrite <- p4plus; f_equal; lia|]. pose proof (proj1 stop_bounds). pose proof (lev_am m0). lia.
Qed.
(* THE REGISTER THAT THE LEFT END STARTS. It finds x blanks in front of a marker, whatever register has left them. If they are at most a ninth of its range
   of width 2z, up to F, then its value lies between 5/9 and 5/6 of this range. The first turn, a pinch and a child are the three cases. *)
Definition landingAt (x : Z) : Z := levelTime m0 + readY (S m0) - x - 2.
Theorem landing_law x : let z := 256 * unitX m0 in 0 <= x -> 9 * x <= 2 * z + 9 * F -> 10 * z <= 9 * landingAt x <= 15 * z.
Proof.
  cbv zeta. intros X0 X1. destruct unit_square as [E Big]. destruct (level_time m0) as [_ T]. rewrite E in T. pose proof (lev_am m0).
  unfold landingAt, readY. rewrite (aL_S m0). lia.
Qed.
End LevelCount.

(** ** pinch_register: The register that the left end starts at a pinch: its value, its margin and the gap that it leaves. *)
(* THE LEFT END STARTS A REGISTER. A register has ended and left a blanks and a marker. The left end answers with a new one in front of the
   marker and whatever stands behind it. *)
Theorem child_rep m a X : 4 * stopA (extra (S m)) (S m) + 3 * FF (2 * lp (S m) + 4) <= 4 * a ->
  let s := (atSize K1 1%nat (qE (S m)) (landingAt (S m) a)) in exists B c,
    Z.of_nat B = levelTime (S m) - landingAt (S m) a + 4 * Z.of_nat (qE (S m)) + 6 /\
    holding s B (pile (levelK (S (S m)))) (mk6 *> X) c /\
    ready (pile (levelK (S (S m)))) ([S0]^^(Z.to_nat a) *> mk6 *> X) -[tm]->* c.
Proof.
  intros F0 s0.
  destruct (level_prefix (S m) _ (seq_runs (S m)) a F0 O X) as (c & (B & Hold & E) & R).
  pose proof (lp_S (S m)) as EP. rewrite EP in Hold.
  unfold priced in Hold. match type of Hold with holding (atSize _ _ _ ?y) _ _ _ _ => replace y with (landingAt (S m) a) in Hold by (unfold landingAt; lia) end.
  exists B, c. pose proof (proj1 (level_table (S (S m))) : 4 <= levelTime (S m)) as T6. split; [unfold landingAt; lia|]. split; [exact Hold|exact R].
Qed.
Definition lastTok m := tok1 (S m + 2) (listEnd (S m + 2) - 1).
(* The pinch, the fold and the line start with one bound on the cells passed so far. The rear only needs that it lies
   below the altitude of a row. *)
Definition startCap m : Z := 4096 * p4 (PK (m + 2)).
(* THE PINCH. The row of the stop ends in front of the last token. A marker comes back, and behind it a train and a gap that can be read. The left
   end starts the next register in front of this train with a margin above and below. *)
Theorem pinch_law m base r : let k := (S m + 2)%nat in stopped (S m) base -> Nat.even m = false -> exists h b s B c,
  ranged (PK k) (N.of_nat h) /\ rN (N.of_nat h) = 1%nat /\ margin entry (p4 (PK k)) K1 (2 * (PK k + 3) + 1 + 1)%nat b s /\
  Z.of_nat B <= startCap (S m) /\ holding s B (pile (levelK (S (S m)))) (train Short (P0K k + 2) h r) c /\
  ready base ([S0]^^(Z.to_nat (lastTok m)) *> r) -[tm]->+ c.
Proof.
  intros k (st & -> & Row) Em. assert (He : extra (S m) = true) by (unfold extra; cbn [Nat.pred]; rewrite Em; reflexivity).
  destruct (last_range (S m)) as (V0 & V1 & _). rewrite He in V0, V1.
  destruct (level_sizes (S m)) as (Pa & Am & PL & XP & PP & SS).
  pose proof (proj1 (list_count k)) as LL.
  destruct (pair_fee k (listEnd k - 1) ltac:(lia)) as (T & T4 & _). change (tok1 k (listEnd k - 1)) with (lastTok m) in T,T4.
  pose proof (stop_range (S m)) as (Y & _ & Y2). specialize (Y2 He). pose proof (proj1 (stop_input (S m))) as Y4.
  destruct (size_unit (S m)) as (Qe & Unit & X1). cbv zeta in X1. fold k in Qe, Unit, X1. pose proof (P0K_real (S m)) as Kp. fold k in Kp.
  set (X0 := p4 (PK k)) in *. set (p := lp (S m)) in *. set (B := p4 p * p4 p) in *.
  assert (Q : p4 (2 * p + 6) = 4096 * B) by exact (double_power p 6).
  pose proof (Lp_Z (2 * p + 4)) as L. replace (S (2 * p + 4)) with (2 * p + 5)%nat in L by lia. rewrite (double_power p 5) in L. fold B in L. change (p4 5) with 1024 in L.
  unfold StopRow in Row. fold p in Row. rewrite He, Q in Row.
  rewrite <- (Z.mul_assoc B) in X1. fold B in X1.
  set (X := Z.to_nat (lastTok m)). assert (EX : Z.of_nat X = lastTok m) by (unfold X; lia). clearbody X.
  set (need := (endNeed 1%nat ((2 * p + 5)%nat) (2 * (4096 * B) - 4 - 2 * stopY (S m) - Z.of_nat X))).
  assert (Need : - need = lastTok m + 2 + 2 * stopY (S m) - 2 * (4096 * B) - 8 * aL (2 * p + 4) - 6)
    by (unfold need, endNeed; replace (2 * p + 5 - 1)%nat with (2 * p + 4)%nat by lia; lia).
  (* The row comes back as a register, which ends in the gap. *)
  set (L0 := pile (levelK (S (S m)))).
  destruct (comes_holds L0 r (row_rep (2 * p + 5) 1 _ _ _ X ltac:(clear; lia) (le_n 1) Row ltac:(pose proof (four_pos (PK k)) as Pos; clear - EX T Pos; lia))) as (c0 & B0 & Come & EB & Hold0).
  destruct (gap_end L0 0 r Hold0 (le_n 1) ltac:(clear; lia) ltac:(cbn [repeat]; fold need; clear - Need EX T Y Y2 L Q X1 PL PP XP SS Pa Am; lia)) as (a & Ya & End). cbn [repeat] in Ya, End. fold need in End.
  change (Z.of_nat 0 - need) with (- need) in End. unfold endGap in Ya. cbn [tofs] in Ya.
  set (h := Z.to_nat (- need)) in *.
  assert (Ba : Z.of_nat a <= 3 * (4096 * B)) by lia.
  pose proof (proj2 (unit_square (S m))) as A. pose proof (landing_law (S m) (Z.of_nat a)) as N. fold k p X0 in N, A. rewrite FF_P4 in A, N. fold B in A, N.
  specialize (N ltac:(clear; lia) ltac:(clear - Ba X1 SS PP PL Am; lia)).
  destruct (child_rep m (Z.of_nat a) (openTrain Short (P0K k + 2 - 1) h r)) as (C & c & EC & Hold & Run).
  - destruct (level_stop (S m)) as (_ & _ & _ & _ & Short). specialize (Short He). fold p in Short |- *. rewrite FF_P4 in *. fold B in Short |- *. lia.
  - set (I := landingAt (S m) (Z.of_nat a)) in *. fold k p X0 in EC.
    exists h, (bres I), (atSize K1 1%nat (qE (S m)) I), C, c. split; [unfold ranged, h; fold X0; lia|]. split; [unfold rN, h; lia|]. split.
    { rewrite <-Qe. apply born. unfold margin_held, reserve, center, zl, entry. rewrite pow_dig by lia.
      rewrite fourS in Unit. change (keep K1 X0) with (32 * X0). clear - Unit N Ba SS X1 XP PP. lia. }
    split; [unfold startCap; fold k X0 p; rewrite EC; unfold I,landingAt,readY;clear - Ba SS X1 XP PP; lia|].
    split; [rewrite <-open_train by (clear - Kp; lia); exact Hold|]. rewrite Nat2Z.id,open_train in Run by (clear - Kp; lia).
    eapply progress_evstep_trans; [exact (evstep_progress_trans _ _ _ _ Come End)|]. fold h. rewrite end_train.
    replace (2 * p + 5)%nat with (P0K k + 2)%nat by (clear - Kp; lia). exact Run.
Qed.

(** ** gap_level_ratio: The last marker decides between fold and child. *)
(* THE END OF LEVEL S m. The gap in front of the frozen word, the gap behind it, what the word needs to wake, and the value of the register
   of the stop when it has read the train of the woken word, before and after the gap in front is paid. *)
Definition gE (m : nat) : Z := tok1 (m + 2) (listEnd (m + 2) - 2) - 2 * GK (m + 2) (listEnd (m + 2)) - 9 * Z.of_nat (P0K (m + 2)) - 25.
Definition hE (m : nat) : Z := 3*(tollL (PK (m + 2)) - firstK (m + 2) (listEnd (m + 2) - 2)) + 12.
Notation wakeE m := (Z.of_N (wakeNeed (P0K (m + 2)) (P0K (m + 2)))).
Definition stopV (m : nat) : Z :=
  16 * afterValue (2 * lp m + 3) (4 * stopY m + 6 * GK (m + 2) (listEnd (m + 2)) + 36 * Z.of_nat (lp m) + 120 - 2 * p4 (2 * lp m + 4)) - 16.
Notation IE m := (stopV m - (gE m - wakeE m)).
(* THE BALANCE OF A LEVEL: the value of this register in the gap behind the word. Its sign decides between a fold and a child. *)
Definition endS (m : nat) : Z := 4 * IE m + 28 - hE m.
(* If it is negative, the register freezes, and these blanks are left behind its word. *)
Notation GE m := (Z.to_nat (- endS (S m) - 12 * Z.of_nat (lp (S m)) - 40)).
Section Level.
Variables (m0 : nat).
Notation ka := (m0 + 2)%nat.
Notation p := (lp m0).
Notation P := (p4 p).
Notation e := (listEnd ka).
Notation i := (e - 2)%nat.
Notation b := (extra m0).
Notation F := (FF (P0K ka)).
Notation debt := (stopDebt m0).
(* The first price of pair e already accounts for both the fee of the parent and the price of the child. *)
Lemma paid_gap : gE m0 - wakeE m0 = firstK ka e + childPrice (P0K ka) (price_at ka e) + 6 * pK ka + 20.
Proof.
  unfold firstK,pairCost,room_at,gE,parentFee,priceOf. fold (PK ka). rewrite (bias_PK ka). unfold PK. lia.
Qed.
Lemma front_price : IE m0 = 224 * unitX m0 - 6 * pK ka - 18 - firstK ka e - 4 * F * debt.
Proof.
  rewrite paid_gap. unfold stopV. apply (Z.mul_reg_l _ _ 15 ltac:(lia)).
  rewrite !Z.mul_sub_distr_l, Z.mul_shuffle3, fall_price, !double_power. change (p4 3) with 64. change (p4 4) with 256.
  pose proof (child_price (P0K ka) (price_at ka e)) as C. unfold price_at in C at 2.
  destruct (size_unit m0) as (_ & _ & X). cbv zeta in X. rewrite !FF_pair, (proj1 (pair_scale ka)), Nat.add_sub in C |- *.
  pose proof (stop_balance m0) as Y. unfold lastJ in Y. rewrite GK_S in Y. pose proof (P0K_real m0). lia.
Qed.
Lemma gap_room : wakeE m0 + 12 * Z.of_nat (qE m0) <= gE m0 /\ gE m0 <= 24 * unitX m0 /\
  (gE m0 - wakeE m0) mod 4 = 1 /\ 3 * wakeE m0 mod 4 = 0.
Proof.
  pose proof (proj1 (list_count ka)) as LL.
  destruct (pair_fee ka i ltac:(lia)) as (T & T4 & Big & _).
  pose proof (GK_cap ka e (le_n _)) as G. pose proof (pow4_lin (P0K ka)). pose proof (GK_low ka e). pose proof (GK_mod4 m0 e).
  pose proof (P0K_real m0). pose proof (lev_pa m0). pose proof (Lp_Z (P0K ka)) as L. rewrite fourS in L, G.
  unfold gE. rewrite (wake_sum _ _ (le_S _ _ (le_n _))), (proj1 (proj2 (P0K_words ka))). lia.
Qed.
(* The last gap determines the price of the last pair by the same law as every pair. *)
Notation t := (firstK ka i).
Notation C := (2*dK ka-75).
Lemma prices : hE m0 = 32 * unitX m0 - 18 * pK ka - 26 - 3 * t /\
  firstK ka e = 256 * t + 17 * C /\
  256*(15*firstK ka e+C) = 493*(15*GK ka e+dK ka)*(30*F-1).
Proof.
  pose proof (proj1 (list_count ka)) as LL. split; [unfold hE,tollL; rewrite (bias_PK ka); pose proof (L_A (PK ka)); unfold PK in *; lia|].
  split.
  - pose proof (firstK_next ka i ltac:(lia)) as T. replace (i+2)%nat with e in T by lia. unfold scG,crK,dK in *. lia.
  - pose proof (first_mass ka e ltac:(lia)) as V.
    replace e with (S (S i)) at 2 by lia. rewrite !GK_S. unfold vL,crK,dK in *. lia.
Qed.
(* After the last gap, 4 I + 28 - h is 864 X less the price at (e, 1), 6 pK + 18 and 16 F times the debt.
   The price step is 4 * (256 t + 17 C) - 3 t. At an even level the leading term alone beats 864 X by only 8217 X / 131072.
   Keep the lower bound on the gap mass sharp there. An upper bound on the debt suffices at both parities. *)
Theorem level_ratio : let X := unitX m0 in let need := wakeE m0 in let g := gE m0 in let h := hE m0 in let I := IE m0 in let s := endS m0 in
  1000000 * (Z.of_nat (qE m0) + 1) <= X /\ (need + 12 * Z.of_nat (qE m0) <= g /\ g <= 24 * X) /\ (g - need) mod 4 = 1 /\
  64 * X <= 25 * I <= 5500 * X /\ (128 * X <= 5 * h /\ h <= 32 * X) /\
  if Nat.even (Nat.pred m0) then 608 * X <= s <= 816 * X else 8217 * X < - 131072 * s /\ - 5 * s <= 64 * X.
Proof.
  intros X need g h I s.
  pose proof (P0K_real m0) as K. pose proof (level_sizes m0) as L.
  destruct (size_unit m0) as (_ & _ & U). fold X in U.
  destruct gap_room as (G0 & G1 & G4 & _). fold X need g in G0,G1,G4.
  destruct prices as (H & T & R). pose proof front_price as E. fold X I in E. fold X h in H.
  unfold s, endS. fold I h. rewrite FF_pair, (proj1 (pair_scale ka)), Nat.add_sub in R,E. clearbody X I g h need. clear s.
  assert (Mul : forall c d, c <= d -> P*P*c <= P*P*d) by (clear - L; intros; apply Z.mul_le_mono_nonneg_l; lia).
  destruct (stop_limits m0) as ((D0 & D1) & B). pose proof (Mul _ _ D0). pose proof (Mul _ _ D1).
  assert (D:1<=1000*dK ka<=P*P) by (unfold dK;rewrite Nat.add_sub;lia).
  unfold extra in B. destruct (Nat.even (Nat.pred m0)); destruct B as [U0 U1]; pose proof (Mul _ _ U0); pose proof (Mul _ _ U1); clear Mul.
  all: split; [clear H T R E G4; lia|]; split; [exact (conj G0 G1)|]; split; [exact G4|]; clear G0 G1 G4; lia.
Qed.
End Level.
(* THE RANGE OF A CHILD. The gap behind the frozen word, in units of the level. *)
Lemma child_gap m : Nat.even m = false -> 8216 * unitX (S m) <= 131072 * Z.of_nat (GE m) /\ 5 * Z.of_nat (GE m) <= 64 * unitX (S m).
Proof. intro E. destruct (level_ratio (S m)) as (Q0 & _ & _ & _ & _ & R). cbn [Nat.pred] in R. rewrite E in R. lia. Qed.
(* The child's register freezes behind x blanks. They hold the marker of the pinch, and the value that the left end starts there
   is the one of the landing law. *)
Theorem child_room m : Nat.even m = false -> let x := ClE (S m) + gE (S m) + 4 * IE (S m) - 1 in
  let z := 256 * unitX (S m) in 16 * FF (2 * lp (S m) + 4) <= x /\ landingAt (S m) x mod 4 = 0 /\ 10 * z <= 9 * landingAt (S m) x <= 15 * z.
Proof.
  intros He x. cbv zeta. destruct (level_ratio (S m)) as (Q0 & (G0 & G1) & GB & (I0 & _) & (_ & H1) & _). pose proof (child_gap m He) as R. unfold endS in R.
  destruct (stop_bounds (S m)) as ((C & CF) & C4 & T4). destruct (unit_square (S m)) as (EFF & A). destruct (gap_room (S m)) as (_ & _ & _ & B4).
  pose proof (lev_am (S m)) as Am.
  pose proof (Z.mul_le_mono_nonneg_r 1000 (FF (2 * lp (S m) + 4)) (FF (2 * lp (S m) + 4)) ltac:(lia) ltac:(lia)) as Low. rewrite EFF in Low.
  assert (Lo : 16 * FF (2 * lp (S m) + 4) <= x) by (unfold x; clear - G0 I0 C Low Am Q0; lia). split; [exact Lo|].
  split; [|apply landing_law; [clear - Lo Am A; lia|unfold x; clear - G1 H1 R CF Am Q0; lia]].
  unfold x,landingAt,readY. rewrite (aL_S (S m)). clear - T4 C4 GB B4. lia.
Qed.

(** ** level_wake: The register that wakes at the end of a level, its gap and its word, for both parities. *)
(* The first gap left by the stopped register. *)
Notation gapC m := (ClE (S m) + gE (S m) + 4 * IE (S m) - 1)%Z.
(* THE WOKEN REGISTER. At both parities the register of the stop wakes behind the frozen word, passes the marker and
   comes to this state in front of the list of the level. Where the level folds its value stays positive in the last gap and
   it goes on; where the level has a child the gap is too wide and it freezes. *)
Definition sEA (m : nat) : sst := (atSize K1 0%nat (S (qE m)) (endS m)).
Notation IcE m := (AP (qE (S m)-1) - Z.of_nat (GE m))%Z.
Notation scE m := (atSize K1 1%nat ((qE (S m) - 1)%nat) (IcE m)).
(* THE START OF A CHILD. The last register of an odd height freezes in the last gap, and the left end starts nextE in front of its word, with
   nextCount cells behind it. asleep is the word with the room GE behind it. When it wakes, it is the register scE. *)
Notation nextE m := (atSize K1 1%nat (qE (S m)) (landingAt (S m) (gapC m))).
Definition asleep m (r : side) : side := WOv (S (qE (S m))) *> tc t1 *> [S0]^^(GE m) *> r.
Definition nextCount m := levelTime (S m) - landingAt (S m) (gapC m) + 4 * Z.of_nat (qE (S m)) + 6.
(* The cells of the tape up to the list, with the register and the gap in front of it. *)
Definition wakeCost m := ClE m + gE m + hE m + 4 * Z.of_nat (S (qE m)) - 23.
(* THE LAST PAIR HAS GONE, and no token is left that could start a register. So the first gap is read by the left end itself (list_ends),
   and its count is needed exactly. The register passes one marker of the pair. The other t and the last gap only wait. *)
Theorem wake_join m base s j t r cf : let gs := tl (marksLeft (m + 2) s j (S t)) in
  stopped m base -> pairAt s (S j) = listEnd (m + 2) -> trailTailAt (m + 2) s j (S t) base r cf ->
  exists B c, Z.of_nat B = wakeCost m /\ holding (sEA m) B (pile (levelK (S m))) (trailR gs r) c /\ progress tm cf c.
Proof.
  intros gs (st & Base & Row) End Start. unfold trailTailAt, trailState, listAt in Start. rewrite End in Start.
  assert (Start' : cf -[tm]->* ready (leftFrom (m + 2) (listEnd (m + 2)) base)
    ([S0]^^(Z.to_nat (tok1 (m + 2) (listEnd (m + 2) - 2))) *> trailR (Z.to_N (hE m) :: gs) r)).
  { assert (Pair : (pairAt s j = listEnd (m + 2) - 2)%nat) by (unfold pairAt in *; lia).
    unfold hE. rewrite <- Pair, trail_price, Pair. exact Start. }
  clear Start. rename Start' into Start. subst base. clear End. clearbody gs. clear s j.
  set (ka := (m + 2)%nat) in *. set (P0 := P0K ka) in *. set (j := listEnd ka) in *.
  destruct (level_ratio m) as (Q0 & (G1 & _) & G2 & (G3 & G3') & (G4 & _) & _). destruct (size_unit m) as (_ & D & _). rewrite fourS in D. fold ka P0 in D, Q0, G1, G2, G3, G3', G4.
  pose proof (P0K_real m) as EP. fold ka P0 in EP.
  set (Y := stopY m) in *. destruct (level_sizes m) as (Pa & _ & PL & XX & PP & _).
  pose proof (stop_range m) as YR. fold Y ka j in YR.
  set (p := lp m) in *. set (P := p4 p) in *. set (q1 := (4 * p + 11)%nat) in *.
  (* the gap in front of the word and the gap behind it *)
  pose proof (GK_low ka j) as Low.
  set (x := Z.to_nat (gE m - Z.of_N (wakeNeed P0 P0))). assert (Ex : Z.of_nat x = gE m - Z.of_N (wakeNeed P0 P0)) by (unfold x; clear - G1; lia). rewrite <- Ex in G2, G3, G3'.
  set (h := Z.to_nat (hE m)). assert (Eh : Z.of_nat h = hE m) by (unfold h; clear - G4 Q0; lia). set (rr := trailR gs r).
  cbn [trailR] in Start. rewrite Z_N_nat in Start. fold h rr in Start.
  replace (Z.to_nat (tok1 ka (j - 2))) with (2 * Z.to_nat (GK ka j) + 9 * P0 + 25 + (N.to_nat (wakeNeed P0 P0) + x))%nat in Start
    by (pose proof (eq_refl : gE m = tok1 ka (j - 2) - 2 * GK ka j - 9 * Z.of_nat P0 - 25); clear - H Ex G1 Low; lia).
  (* The last block comes back in front of the word with this many blanks. *)
  set (row := (3 * Z.to_nat (GK ka j) + 9 * P0 + 29)%nat). assert (Eg : Z.of_nat row = 3 * GK ka j + 18 * Z.of_nat p + 56) by (unfold row; clear - EP Low; lia).
  assert (P6 : p4 (S (2 * p + 5)) = 4096 * (P * P)) by (replace (S (2 * p + 5)) with (2 * p + 6)%nat by (clear; lia); exact (double_power p 6)).
  pose proof (double_power p 4) as P4. fold P in P4. change (p4 4) with 256 in P4.
  (* the row of the stop is a register; it wakes the word, reads its train and passes the marker *)
  unfold StopRow in Row. fold p Y in Row.
  pose proof (row_rep (2 * p + 5) 1 _ _ _ row ltac:(clear; lia) (le_n 1) Row ltac:(clear - Eg; lia)) as Rx0.
  match type of Rx0 with comes (atSize _ _ _ ?v) _ _ => set (I0 := v) in * end.
  assert (E0 : I0 = 8192 * (P * P) - 4 - 2 * Y - Z.of_nat row) by (unfold I0; rewrite (double_power p 6); fold P; change (p4 6) with 4096; clear; lia). clearbody I0.
  pose proof (GK_cap ka j (le_n _)) as Cap. rewrite (proj1 (pair_scale _)),(Nat.add_sub m 2 : (ka - 2)%nat = m) in Cap.
  set (Y1 := 4 * Y + 6 * GK ka j + 36 * Z.of_nat p + 120 - 2 * p4 (2 * p + 4)).
  pose proof (wakes_frozen 1%nat (2 * p + 5) I0 (2 * p + 3) x Y1 (le_n 1) ltac:(clear; lia) ltac:(clear; lia)
    ltac:(rewrite E0, Eg; clear - YR Cap PL PP XX; lia)
    ltac:(replace (S (2 * p + 3)) with (2 * p + 4)%nat by (clear; lia); unfold Y1; rewrite (fourS (2 * p + 5)) in P6; rewrite E0, Eg; clear - P6; lia)) as One.
  assert (EV : 16 * afterValue (2 * p + 3) Y1 - 16 - Z.of_nat x = stopV m - Z.of_nat x) by reflexivity.
  pose proof (reads_stop (2 * p + 3) (S (2 * p + 5)) Y1 x h) as Step. replace (2 + (S (2 * p + 5) + (2 * p + 3)))%nat with q1 in Step by (unfold q1; clear; lia).
  rewrite EV in Step. specialize (Step ltac:(clear; lia) G2 ltac:(clear - Q0 G3; lia)
    ltac:(clear - D Q0 G3'; lia) ltac:(clear - G4 Eh Q0; lia)).
  rewrite Ex, Eh in Step. change (atSize K1 0%nat (S q1) _) with (sEA m) in Step.
  destruct (comes_holds (pile (levelK (S m))) rr (comes_step (step_join (step_front (fun r=>mk6 *> [S0]^^h *> r) One) Step) Rx0))
    as (c & B & Run & Q & Hold).
  exists B, c. split; [|split; [exact Hold|]].
  { rewrite Q, <- EP. pose proof (wake_width P0) as W. pose proof (wake_sum P0 P0 ltac:(lia)) as L.
    pose proof (proj1 (proj2 (P0K_words ka))) as Top. fold P0 in Top. rewrite Top in L.
    unfold wakeCost, ClE. fold q1 p ka j. clear - Ex Eh Eg EP Pa W L. lia. }
  eapply evstep_progress_trans; [exact Start|]. eapply progress_evstep_trans; [rewrite (left_end ka j 1) by (clear; unfold j; lia); exact (list_ends ka j _ (le_n _) _ _)|].
  fold P0 row. rewrite EP. exact Run.
Qed.
Theorem EB_join m base s j t r cf : let gs := tl (marksLeft (S m + 2) s j (S t)) in
  stopped (S m) base -> Nat.even m = false -> pairAt s (S j) = listEnd (S m + 2) -> trailTailAt (S m + 2) s j (S t) base r cf ->
  exists B c, Z.of_nat B = nextCount m /\ holding (nextE m) B (pile (levelK (S (S m)))) (asleep m (trailR gs r)) c /\ progress tm cf c.
Proof.
  intros gs St Em End HI.
  destruct (child_room m Em) as (Cost & _). destruct (level_ratio (S m)) as (Q0 & (G1 & _) & _). pose proof (child_gap m Em) as Room.
  destruct (wake_join (S m) base s j t r cf St End HI) as (B & c & Count & Hold & Run).
  destruct (widths (S (S m))) as (_ & Need & _).
  pose proof (lp_S (S m)) as Next. rewrite Next in Need.
  fold gs in Hold. set (rr := trailR gs r) in *.
  assert (Paid : endNeed 0%nat (S (qE (S m))) (endS (S m)) = - Z.of_nat (GE m)) by (unfold endNeed; clear - Need Next Room Q0; lia).
  destruct (gap_end _ 0 rr Hold (Nat.le_0_l _) ltac:(lia) ltac:(rewrite Paid; clear; lia)) as (X & CX & RF).
  rewrite Paid in RF. replace (Z.to_nat (Z.of_nat 0 - - Z.of_nat (GE m))) with (GE m) in RF by (clear; lia).
  unfold leftBy in RF. cbn [isV kT] in RF. rewrite stop_cells in RF.
  assert (F1 : 1 <= FF (2 * lp (S m) + 4)) by (pose proof (four_pos (2 * lp (S m) + 4 + 2)); unfold FF; lia).
  replace X with (Z.to_nat (gapC m)) in RF by (unfold endGap, endS, wakeCost in *; cbn [tofs] in CX; clear - Count CX Cost F1 G1; lia).
  destruct (child_rep m (gapC m) ([S1] *> rs (T1 :: fzr false (qE (S m))) ([S1] *> [S0]^^(GE m) *> rr))) as (Y & d & EY & New & Go);
    [pose proof (level_stop (S m)); clear - Cost F1 H; lia|].
  exists Y, d. split; [exact EY|]. unfold asleep. rewrite stopped_word in RF |- * by lia. split; [exact New|].
  exact (progress_trans _ _ _ _ Run (progress_evstep_trans _ _ _ _ RF Go)).
Qed.

(** ** level_kind: The four ends of a level: from where the last register comes back, and what it has in front of it. *)
Local Open Scope nat_scope.
Local Open Scope sym_scope.
(* HOW THE LAST REGISTER OF A LEVEL COMES BACK. A register stands in front of the stack with a known count. c = true: a pinch, a fold or a line. It is s itself,
   and X is behind it. c = false: a child. It stands in front of a frozen word, and s is the register as which this word will wake in front of X. *)
Definition begun (c:bool) m s X (dst:Q*tape) : Prop :=
 if c then exists B,(Z.of_nat B<=startCap m)%Z /\ holding s B (pile (levelK (S m))) X dst
 else s=scE (pred m) /\ exists B,Z.of_nat B=nextCount (pred m) /\ holding (nextE (pred m)) B (pile (levelK (S m))) (asleep (pred m) X) dst.
(* In both cases s is a register that some tape shows. *)
Lemma begun_rep {c m s X dst} : begun c m s X dst -> exists W G,Rep s W G.
Proof.
 destruct c;[intros (B & _ & [W G n R _ _]);exact (ex_intro _ W (ex_intro _ G R))|intros (-> & _)]. set (q:=(qE (S (pred m))-1)%nat).
 pose proof (Lp_ge q) as Lin. pose proof (L_A q) as Top.
 destruct (top_rep K1 q 3 (IcE (pred m)) (GE (pred m)) ltac:(unfold q;lia) ltac:(lia) ltac:(fold q;unfold AP,bias;lia)) as (W & R & _).
 exact (ex_intro _ W (ex_intro _ _ R)).
Qed.
(* It has read, or will read, the tape down to obj, and then P holds. *)
Definition meets c m (P:sst->Prop) obj dst := exists s X,reads_to s X obj P /\ begun c m s X dst.
Definition reaches c m P obj src := exists dst,src -[tm]->+ dst /\ meets c m P obj dst.
Theorem reaches_step c m (P Q:sst->Prop) (obj obj2:side) src : (forall s,P s -> reads_to s obj obj2 Q) ->
 reaches c m P obj src -> reaches c m Q obj2 src.
Proof.
 intros H (dst & Move & s & X & Read & B). exists dst. split;[exact Move|]. exists s,X. exact (conj (reads_bind Read H) B).
Qed.
Lemma reaches_at c m (P:sst->Prop) s X dst src : src -[tm]->+ dst -> begun c m s X dst -> P s -> reaches c m P X src.
Proof.
 intros Run B A. exists dst. split;[exact Run|]. exists s,X. exact (conj (reads_here s X P A) B).
Qed.
Local Open Scope Z_scope.
(* Even with the twelve blanks needed by the first marker, the child leaves 1/2048 of its range free. *)
Lemma kind_child_value m : Nat.even m=false -> let X:=p4 (PK (S m+2)) in let I:=IcE m in 112*X<=I /\ 16*(I+12)<=2047*X.
Proof.
 intros E X I. pose proof (proj1 (level_ratio (S m))) as Q0. pose proof (child_gap m E) as Rg. fold X in Q0,Rg.
 destruct (size_unit (S m)) as (Q & D & _). fold X in D. rewrite fourS in D.
 pose proof (bias_bounds (qE (S m)-1)) as C. pose proof (fourS (qE (S m)-1)) as L.
 replace (S (qE (S m)-1)) with (qE (S m)) in L by lia. unfold I,AP. lia.
Qed.
Theorem child_entry m g : let k:=(S m+2)%nat in
 Nat.even m=false -> 8*p4 (PK k)+28<=Z.of_N g<=64*p4 (PK k) ->
 exists d,Train (scE m) [g;sixGap (PK k)] d /\
  margin entry (p4 (PK k)) K1 (2*(PK k+4)+1+1)%nat 2 d.
Proof.
 intros k E (H1 & G). unfold sixGap.
 pose proof (kind_child_value m E) as Ib. cbv zeta in Ib. set (I:=IcE m) in *. clearbody I. fold k in Ib.
 destruct (size_unit (S m)) as (Q & _). fold k in Q. replace (qE (S m)-1)%nat with (PK k+2)%nat by lia.
 pose proof (L_A (PK k)) as D. set (X0:=p4 (PK k)) in *.
 pose proof (p4plus (PK k) 2) as Eq2. change (p4 2) with 16 in Eq2. fold X0 in Eq2.
 destruct (mark_K1 (PK k+2) I g ltac:(rewrite Eq2;lia) ltac:(lia)) as (c1 & C1 & D1 & V1).
 destruct (mark_K1 (S (PK k+2)) (4*I+c1-Z.of_N g) (6*LpN (PK k))%N ltac:(rewrite fourS,Eq2;lia) ltac:(lia)) as (c2 & C2 & D2 & V2).
 eexists. split;[exact (train_cons _ _ _ _ _ V1 (train_one _ _ _ V2))|].
 replace (PK k+4)%nat with (S (S (PK k+2))) by lia. match goal with |- margin _ _ _ _ _ (atSize _ _ _ ?V)=>set (J:=V);assert (R2:bres J=2%nat) by (unfold bres,J;lia) end.
 pose proof (born entry X0 K1 (2*S (S (PK k+2))+1+1)%nat J) as Go. rewrite R2 in Go.
 apply Go. unfold J,margin_held,reserve,center,zl,entry. rewrite pow_dig, !fourS,Eq2 by lia.
 change (keep K1 X0) with (32*X0). lia.
Qed.
Local Open Scope nat_scope.
Local Open Scope sym_scope.
Local Open Scope nat_scope.
Lemma reaches_after c m P obj src mid : src -[tm]->* mid -> reaches c m P obj mid -> reaches c m P obj src.
Proof. intros Run (dst & Move & At). exists dst. exact (conj (evstep_progress_trans _ _ _ _ Run Move) At). Qed.
(* The rest of the trail asks for a front in the set B, a reserve r and a width in this interval. It does not need the exact width. *)
Definition arrived (B:kd*nat->Prop) r lo P x s := exists st w,lo<=w<=3*P+20 /\ B st /\ frontAt r (p4 P) (fst st) (2*w+x) (snd st) s.
Local Notation level_kind_row k := (trailRow k).
Local Notation seed k s := (trailSeed k s).
(* If the count reaches the size at marker n, the register passes n markers and no more. *)
Lemma level_kind_last_row k s h n : 2<=k -> n<=7 -> n<=h/2 -> bitsAt k s h n=P0K k ->
 wideMarker (level_kind_row k) (seed k s) h=n /\ Forall (ranged (PK k)) (marksLeft k s h n).
Proof.
 intros K Few M H. pose proof (Nat.Div0.mul_div_le h 2). pose proof (trail_viable k s K) as V.
 destruct (reached_bar (level_kind_row k) (seed k s) h n M) as (Y & Le).
 { apply (price_index k s K h n);[|rewrite Nat.div_small];lia. }
 assert (W:wideMarker (level_kind_row k) (seed k s) h=n).
 { apply Nat.le_antisymm;[exact Le|]. apply Nat.nlt_ge. intro L.
   pose proof (proj2 (proj1 (price_index k s K h (wideMarker (level_kind_row k) (seed k s) h) ltac:(lia)) ltac:(unfold bitsAt in *;lia)) : (_<=AP (dP (level_kind_row k)))%Z). lia. }
 split;[exact W|]. apply Forall_app. split;[|exact (Forall_cons _ (six_bound (PK k) _ (le_S _ _ (le_n _))) (Forall_nil _))].
 rewrite <-W. exact (proj2 (proj1 (emitted_tags _ _ h V))).
Qed.
Lemma tail_marks m : let k:=S m+2 in let s:=startsAt m in let j:=lastVisit m in let n:=passed m in
 wideMarker (level_kind_row k) (seed k s) j=n /\ Forall (ranged (PK k)) (marksLeft k s j n).
Proof.
 intros k s j n. destruct (last_visit m) as (Room & _ & Last & _). pose proof (proj1 (trail_ends m)).
 exact (level_kind_last_row k s j n ltac:(unfold k;lia) ltac:(unfold n;lia) Room Last).
Qed.
Lemma level_kind_arrives c m (P Q:sst->Prop) T src : (forall s,P s -> Q s) -> reaches c m P T src -> reaches c m Q T src.
Proof. intros H. apply reaches_step. intros s M. exact (reads_here _ _ _ (H s M)). Qed.
(* THE PINCH. No pair is left, and the last turn has passed no marker. So the list of pairs is the next to go: its register comes back with a train
   behind it (pinch_law). *)
Theorem pinch_start m base s j R src : let k:=S m+2 in stopped (S m) base -> Nat.even m=false -> pairAt s (S j)=S (listEnd k) ->
 trailTailAt k s j 0 base R src -> reaches true (S m) (arrived enters entry (PK k+4) (PK k) 0) (trailR (marksLeft k s j 0) R) src.
Proof.
 intros k St Ew End Start. pose proof (proj1 (list_count k)) as Many. assert (PKe:PK k=2*P0K k+2) by reflexivity.
 unfold trailTailAt,trailState,listAt in Start. rewrite End,(left_end k (S (listEnd k)) 0 _ (Nat.add_0_r _)) in Start. replace (S (listEnd k)-2) with (listEnd k-1) in Start by lia.
 destruct (pinch_law m base (trailR (marksLeft k s j 0) R) St Ew) as (h & b & e & B & d & (Db1 & Db2) & Dr & Ms & EC & Hold & Run). fold k in Db1,Db2,Ms,Hold.
 refine (reaches_step true (S m) _ _ _ _ _ _ (reaches_at true (S m) _ e _ _ _ (evstep_progress_trans _ _ _ _ Start Run) (ex_intro _ B (conj EC Hold)) Ms)). intros s0 M0.
 refine (reads_bind (train_step entry entry (PK k) (p4 (PK k)) K1 (2*(PK k+3)+1) _ _ (P0K k+2) KE h _
   ltac:(clear - PKe;lia) ltac:(discriminate)
   M0 (fun _ H=>H) ltac:(change (4<=Z.of_nat h<96*p4 (PK k))%Z;clear - Db1 Db2;lia)) _). intros d1 D. apply reads_here.
 rewrite Dr in D. replace (2*(PK k+3)+1+2*(P0K k+2)+endGrowth (trainFront K1 _) KE) with (2*(2+(PK k+3+(P0K k+2)))+0) in D by (cbn [endGrowth trainFront];lia).
 exists (KV,1). eexists. split;[|split;[discriminate|exact D]]. clear - PKe. lia.
Qed.
(* THE FOLD, at every level, level two included: one pair is left, and the register of the last gap goes on with a positive value. It has read the first
   marker. *)
Theorem fold m base s j t r src : let k:=m+2 in stopped m base -> Nat.even (pred m)=true -> pairAt s (S j)=listEnd k ->
 trailTailAt k s j (S t) base r src ->
 reaches true m (arrived (fun st=>fst st=K1) 2 (PK k+4) (PK k) 0) (trailR (tl (marksLeft k s j (S t))) r) src.
Proof.
 intros k St Even End A. destruct (wake_join m base s j t r src St End A) as (B & c & Count & Hold & Wake).
 destruct (level_ratio m) as (Big & (_ & Hg) & _ & _ & (_ & Hh) & Value). rewrite Even in Value.
 pose proof (proj1 (stop_bounds m)) as C. unfold FF in C.
 destruct (size_unit m) as (Q & _). fold k in Q. pose proof (p4plus 4 (PK k)) as U. change (p4 4) with 256%Z in U. replace (4+PK k) with (PK k+4) in U by lia.
 refine (reaches_at true m _ _ _ _ _ Wake (ex_intro _ B (conj _ Hold)) _).
 - rewrite Count. pose proof (compare_p4 (2*lp m+4+2) (PK k) ltac:(unfold k,PK;pose proof (P0K_real m);lia)). unfold wakeCost,startCap. fold k in Big,Hg,Hh|-*. lia.
 - exists (K1,bres (endS m)),(PK k+4). split;[lia|]. split;[reflexivity|]. unfold frontAt,frontDigits. cbn [fst snd].
   replace (2*(PK k+4)+0+1) with (2*(PK k+4)+1+0) by lia. unfold sEA. rewrite Q. replace (S (PK k+3)) with (PK k+4) by lia.
   apply born. unfold margin_held,reserve,center,zl. rewrite pow_dig,U by lia.
   change (keep K1 (p4 (PK k))) with (32*p4 (PK k))%Z. change (unitX m) with (p4 (PK k)) in Value. lia.
Qed.
(* The register goes the way of the end that the level takes (trail_ends). At most three markers of the trail are left for it to read. *)
Theorem route_of m base X src : let k:=S m+2 in let c:=negb (childAt (S m)) in stopped (S m) base ->
 trailTailAt k (startsAt m) (lastVisit m) (passed m) base X src -> exists gs,length gs<=3 /\ Forall (ranged (PK k)) gs /\
 reaches c (S m) (arrived enters entry (PK k+4) (PK k) (1-origin c)) (trailR gs X) src.
Proof.
 intros k c St. destruct (last_visit m) as (_ & End & _). destruct (tail_marks m) as (Head & T). destruct (trail_ends m) as (Few & Even & Next).
 cbv zeta in End. fold k in End,Head,T. unfold c. rewrite Next. clear c Next. generalize dependent (lastVisit m). generalize (startsAt m). intros s j End Head T.
 destruct (passed m) as [|[|n]];[|lia|]; cbn [Nat.sub] in End; intro At.
 { exists (marksLeft k s j 0). split;[apply le_S,le_S,le_n|]. split;[exact T|]. refine (pinch_start m base s j X src St Even _ At). fold k. lia. }
 destruct n as [|[|n]];[| |lia].
 - exists (@nil N). split;[apply Nat.le_0_l|]. split;[constructor|]. set (x:=valueAt (level_kind_row k) (seed k s) j 1).
   pose proof (proj2 (proj2 (usable (level_kind_row k) (seed k s) j)) 1 ltac:(rewrite Head;repeat constructor)) as Low.
   change (x<=AP (PK k))%Z in Low.
   destruct (child_entry m (markGap (PK k) x) Even) as (d & Run & Front).
   { split;[pose proof (bias_bounds (PK k));pose proof (L_A (PK k));fold k;unfold markGap,tollL,AP in *;lia|].
     exact (proj2 (Forall_inv (Forall_inv_tail T))). }
   destruct (EB_join m base s j 1 X src St Even ltac:(fold k;lia) At) as (B & e & Count & Hold & Wake).
   refine (reaches_step false (S m) _ _ _ _ _ _ (reaches_at false (S m) (eq (scE m)) _ _ _ _ Wake (conj eq_refl (ex_intro _ B (conj Count Hold))) eq_refl)).
   intros e1 <-. apply (reads_step _ _ Run).
   exists (K1,2),(PK k+4). split;[lia|]. split;[discriminate|exact Front].
 - exists (tl (marksLeft k s j 3)). split;[exact (le_n 3)|]. split;[exact (Forall_inv_tail T)|].
   refine (level_kind_arrives _ _ _ _ _ _ _ (fold (S m) base s j 2 X src St Even ltac:(fold k;lia) At)). intros e (st & w & W & F & M).
   exists st,w. split;[exact W|]. split;[intro V;congruence|].
   exact (relax 2 _ _ _ _ _ _ _ (proj1 (Nat.leb_le 2 entry) eq_refl) (Z.le_refl _) M).
Qed.

(** ** contact_over: The register that comes back crosses the contact row, by one step for every kind of level. *)
Local Notation head := origin.
(* A level has ended: the register has read the whole tape, its size q is in the window of the level, and it has a margin.
   Its head digit as KE is 0 on a child (c = false) and 1 otherwise. *)
Definition ended (c:bool) n s := exists q k b,
 endWin n q /\ margin top 0 k (2*q+1+exitHead (origin c) k) b s.
(* After the last train the width y pays for the suffix of a register of size p.
   One to three extra cells determine the end window. *)
Lemma last_word c n r P kind p y b2 e :
 let h:=origin c in
 r<=top -> 11<=p<=S P -> (forall q,1-h+y+p+1<=q<=1-h+y+p+3 -> endWin n q) ->
 frontAt r (p4 P) KE (width h y) b2 e ->
 reads_to e (farWord true kind p) 0inf (ended c n).
Proof.
 intros h Top Range Win At. assert (H:h=0 \/ h=1) by (unfold h;destruct c;cbn;lia).
 destruct (crossed h KE y b2 kind 0 p) as (f & g) eqn:To.
 destruct (cross_left r P h 0 KE kind p y b2 f g Range ltac:(lia) (Nat.le_0_l _) ltac:(discriminate) To)
  as (_ & a & _ & Read). specialize (Read e 0inf At). rewrite zeros_inf in Read.
 assert (Size:1-h+y+p+1<=g<=1-h+y+p+3).
 { unfold crossed,inTrain in To. clear - To H. destruct kind,H as [-> | ->];cbn in To;injection To as <- <-;cbn;lia. }
 refine (reads_bind Read _). intros st (b1 & Good). apply reads_here.
 exists g,f,b1. split;[exact (Win g Size)|].
 exact (relax r _ _ 0 _ _ _ _ Top (Z.lt_le_incl _ _ (four_pos _)) Good).
Qed.
(* THE ONE READING OF A LEVEL: what the last visit leaves, up to the older word of the contact row of size T, then this word, the loose row and the suffix that
   the level before has left. Then only blanks are left. The part a is read at the scale P of the trail, b at T and q at the scale of the word. Each change of
   scale takes one unit of the reserve index, and so do the two in the last pair. Level two has one row, so P = T and b is empty. *)
Theorem read_level {c n r d e lo P T a b q g z kind p} (E B:kd*nat->Prop) : let A:=2*T+3 in let C:=Pnx T in let x:=1-head c in let l:=a++b++q in
 S (S r)<=2^d -> S (S (S (S r)))<=2^e -> S (S (S (S r)))<=top ->
 leads P E B a -> leads T B B b -> leads A B (fun st=>fst st<>K1 /\ enters st) q ->
 T+d+3<=lo+cellsOf a -> A+d+3<=lo+cellsOf (a++b) -> C+e+3<=lo+cellsOf l+A ->
 (forall t,paid t T g) -> ranged (2*C+1) z -> 11<=p<=S (2*C+1) ->
 (forall w v,lo+cellsOf l<=w -> 2*w<=2*(3*P+20)+3*cellsOf l -> x+w+A+C+p+6<=v<=x+w+A+C+p+9 -> endWin n v) ->
 forall s,arrived E r lo P x s -> reads_to s (tapeOf l (tapeOf (Word A g::singleton C z) (farWord true kind p))) 0inf (ended c n).
Proof.
 intros A C x l Rd Re Top FA FB FQ WT WA WC Paid Gap Range Win s (st & w & Width & Full & M).
 unfold l in *. rewrite !cellsOf_app in *. rewrite !tapeOf_app. set (X:=tapeOf (Word A g::_) _).
 refine (reads_bind (FA _ w x st s (tapeOf b (tapeOf q X)) Full M) _). intros e1 (s1 & w1 & F1 & W1 & M1).
 apply (raise d T) in M1;[|lia|lia].
 refine (reads_bind (FB _ w1 x s1 e1 (tapeOf q X) F1 M1) _). intros e2 (s2 & w2 & F2 & W2 & M2).
 apply (raise d A) in M2;[|exact Rd|lia].
 refine (reads_bind (FQ _ w2 x s2 e2 X F2 M2) _). intros e3 ((f & i) & v & (F & D) & Y & At).
 assert (WV:C+e+3<=v+A) by lia.
 (* The last pair: the older word, the marker of the loose row and its train. *)
 destruct (Paid (gapOpened f i)) as (Cap & Digit).
 assert (Front:markFront (leaveF f i) (rN (wordRest (gapOpened f i) A g))=K1) by (destruct f,i as [|[|[|i]]];try contradiction;reflexivity).
 assert (Grow:2<=growF f i<=3) by (clear;destruct f,i as [|[|i]];cbn;lia).
 pose proof (size_near (gapOpened f i) A) as Near.
 refine (reads_bind (read_frozen (S (S r)) (S (S (S r))) A (p4 C) f (2*v+x) i A e3 g _ ltac:(unfold A in *;lia) Cap D _ At) _).
 { intro t. apply (raise e);clear - Re WV Near Grow;lia. }
 intros e0 H. refine (reads_bind (mark_read _ _ _ _ _ _ e0 _ (six_bound C C ltac:(clear;unfold C,Pnx;lia)) H) _). intros e4 (b' & N & _).
 unfold wordRest in Front. rewrite Front in N.
 refine (reads_bind (train_step (S (S (S r))) (S (S (S (S r)))) C (p4 (2*C+1)) K1 _ b' e4 C K1 (N.to_nat z) _
   ltac:(unfold C,Pnx;lia) ltac:(discriminate) N _ _) _).
 { intro t. apply (raise e);clear - Re WV Near Grow;lia. }
 { change (4<=Z.of_nat (N.to_nat z)<96*p4 (2*C+1))%Z. rewrite N_nat_Z. unfold ranged in Gap. lia. }
 intros h Last.
 refine (last_word c n (S (S (S (S r)))) _ kind p (v+A+growF f i+C+3) (rN (N.of_nat (N.to_nat z))) h Top Range _ _).
 - intros t Z. apply (Win v t);[clear - Width W1 W2 Y;lia|clear - Width W1 W2 Y;lia|]. unfold x. clear - Z Grow. lia.
 - unfold width. cbn [endGrowth trainFront frontBehind] in Last.
   replace (2*(v+A+growF f i+C+3)+(1-head c)) with (S (S (2*v+x+2*(A+growF f i)))+2*C+4) by (unfold x;lia). exact Last.
Qed.
(* A level from level three on. *)
Corollary over_rows {c n P a b u R} : let k:=level (S n) in let T:=PL k (S n) in let l:=a++b in
 tailAt (tailWidth n) R -> holdAt T u -> P=PK k ->
 follows P a -> follows T b -> T+37<=P+4+cellsOf a ->
 2*T+P<=cellsOf l<=3*T ->
 forall s,arrived enters entry (P+4) P (1-head c) s -> reads_to s (tapeOf l (tapeOf u R)) 0inf (ended c (S n)).
Proof.
 intros k T l (kind & p & <- & Range) (gs & y & g & z & -> & Reg & Len & Tg & Fee & (Ry & Paid) & Band) EP Front Rows Far (Lo & Hi).
 pose proof (row_floor k 1 (S n) ltac:(lia):PL k 1<=T) as Floor. cbn [PL] in Floor. unfold Pnx,PK in Floor.
 pose proof (P0_min k) as Big.
 unfold PK in EP. unfold l in *. rewrite cellsOf_app in Lo,Hi.
 unfold tailWidth,room in Range. cbv zeta in Range. change (S n+2) with k in Range. fold T in Range.
 set (q:=marksOf gs++[gapMark (sixGap T);Trn T y]).
 assert (Cq:cellsOf q=T+8) by (unfold q;rewrite cellsOf_app,cellsOf_marks,Len;cbn;lia).
 assert (Cross:leads (2*T+3) enters (fun st=>fst st<>K1 /\ enters st) q).
 { apply (leads_app _ _ enters);[exact (follows_up T (2*T+3) _ ltac:(lia) (follows_gaps _ _ Tg) _ (le_n _))|].
   apply (leads_cons _ _ enters);[exact (follows_six T (2*T+3) [] ltac:(lia) (follows_nil _) _ (le_n _))|]. apply slot_train;[lia|exact Fee|].
   intros [f d] _. split;[destruct f,d as [|[|d]];discriminate|intros _;exact Ry]. }
 intros s At. pose proof (read_level (c:=c) (n:=S n) (r:=entry) (d:=8) (e:=8) (lo:=P+4) (P:=P) (T:=T) (a:=a) (b:=b) (q:=q) (g:=g) (z:=z) (kind:=kind) (p:=p) enters enters) as Read.
 cbv zeta in Read. rewrite !cellsOf_app,Cq in Read. rewrite (tapeOf_app _ (Word _ _::_)). fold q. rewrite <-tapeOf_app,<-app_assoc.
 refine (Read ltac:(apply Nat.leb_le;reflexivity) ltac:(apply Nat.leb_le;reflexivity) ltac:(apply Nat.leb_le;reflexivity) (Front _ (le_n _)) (Rows _ (le_n _)) Cross _ _ _ Paid Band _ _ s At);[clear - Far;lia|clear - Far Lo Floor EP Big;lia|clear - Far Lo Floor EP Big;unfold Pnx;lia|clear - Range Floor Big;unfold Pnx;lia|].
 intros w t Wl Wh Z. destruct (centered k (S n) eq_refl) as (Scale & _ & Next).
 unfold endWin. fold T in Next.
 clear - Z Floor Range Lo Hi Scale Next Wl Wh EP. destruct c;cbn [head] in Z;unfold Pnx in *;lia.
Qed.
(* LEVEL n+2, on the tape where its last register starts. This register will read the whole tape, until only blanks are behind it, and it has then the
   size and the price that `ended` asks for. What it leaves there is the suffix of the next level. On a child (n mod 4 = 2) it is still frozen. *)
Definition at_level n src := let c:=negb (childAt n) in meets c n (ended c n) 0inf src.

(** ** root_return: The trail after its last visit, and the register that comes back over all the rows. *)
Local Open Scope sym_scope.
(* At the last pair the row's exposed marker becomes the end of the
   trail. The trail alone reaches size T while four turns still remain.
   Joining the rows cancels four turns for each date q of the root. *)
Theorem slot_read m base q z L b R dst : let o:=childAt m in let k:=S m+2 in let P:=PK k in let j:=lastVisit m in
 let s:=origin o in let d:=trailRow k in let r:=trailSeed k s in let a:=1-s in let h:=localDate a (S q) in
 let T:=PL k (S m) in let F:=4^(S m) in
 121*F+16*a<=8*S j+52 -> S j+9<=16*F+2*a -> dateBounds m q -> behindRow (Pnx P) T q b ->
 rowList d r (a+2*S q) (S j) z L -> (h+4<S j -> exposed d r j z L) ->
 trailState k s base (rowTape d r (S j) z L (tapeOf b R)) (S j) dst ->
 exists l,trailTailAt k s j (passed m) base (tapeOf l R) dst /\
 (exists a c,l=a++c /\ follows P a /\ follows T c /\ T+37<=P+4+cellsOf a) /\ 2*T+P<=cellsOf l /\ cellsOf l+3<=3*T.
Proof.
 intros o k P j s d r a h T F First Top (_ & Date) (Base & Row & Lo & Hi) (_ & Size & _) Exp Stand.
 assert (SF:F=4*4^m) by apply Nat.pow_succ_r'.
 set (u:=S j-h). assert (V:h+4<S j /\ S j=h+u /\ u+4*q+14<=16*F /\ 9*F+32<=8*u /\ 15*F<=u+4*q+11)
   by (clear - SF Date First Top;unfold u,h,a,localDate in *;lia).
 destruct V as (Long & J & Less & More & Large). destruct (Exp Long) as (-> & w & -> & Read).
 assert (K:3<=k) by exact (le_n_S _ _ (Nat.le_add_l 2 m)).
 pose proof (proj1 (trail_ends m)) as Tag. destruct (tail_marks m) as (H & _).
 set (tag:=passed m) in *. fold o in H. fold k s j d r tag in H. rewrite H in *. exists (w++b). split.
 { unfold trailTailAt,marksLeft. rewrite trailR_app,tapeOf_app. exact Stand. }
 clear Stand.
 (* The row supplies P+3 cells at every date beyond h. *)
 change (dP d) with P in Size. change (cellsOf (gapMark (sixGap P)::w)) with (S (cellsOf w)) in Size.
 replace (1+2*(a+2*S q)) with h in Size by (unfold h,localDate;clear;lia). rewrite J,Nat.mul_add_distr_r in Size.
 destruct (centered k (S m) eq_refl) as (Scale & Balance & _). fold T F P in Scale,Balance.
 set (X:=P+3) in *.
 (* Since the next size plus four equals 4X, the q terms cancel. *)
 assert (Date4:q*(Pnx P+4)=4*q*X /\ q*(Pnx P+3)+q=4*q*X) by (unfold X,Pnx;split;ring).
 pose proof (Nat.mul_le_mono_r _ _ X Less) as High. pose proof (Nat.mul_le_mono_r _ _ X More) as Wide.
 pose proof (Nat.mul_le_mono_r _ _ X Large) as Low.
 rewrite ?Nat.mul_add_distr_r,<-!Nat.mul_assoc in High,Wide,Low.
 assert (PX:X=P+3 /\ P=2*P0K k+2) by (split;reflexivity).
 split.
 - destruct Read as (front & slot & -> & Front & Slot & Short). exists front,(slot++b). rewrite app_assoc. split;[reflexivity|]. split;[exact Front|].
   split;[exact (follows_app T _ _ (follows_up _ _ _ Base Slot) Row)|]. rewrite cellsOf_app in Size. change (cellsOf slot<=4*X) in Short.
   clear - Short Size Balance PX Wide Tag Scale SF. lia.
 - rewrite cellsOf_app. unfold Pnx in *. assert (A:a<=1) by (unfold a;lia). clearbody X F u h j tag P T a.
   clear - A Date SF Size Base Lo Hi Date4 High Low PX Balance Tag Top Scale. lia.
Qed.
(* The trail sets the deadline of the root and serves every visit.
   After the last one, its remaining pairs lead back over all the rows. *)
Theorem over_contact m src : begins (S m) src ->
 exists dst,src -[tm]->+ dst /\ at_level (S m) dst.
Proof.
 intros (base & St & Opened).
 change (childAt (pred (S m))) with (childAt m) in Opened. set (o:=childAt m) in *. set (k:=S m+2) in *. set (T:=PL k (S m)) in *.
 destruct (trail_window m) as (Fund & Day & Upper & First & Last). fold o in Fund,Day,Upper,First,Last.
 destruct (last_visit m) as (_ & _ & _ & Can). fold o in Can.
 pose proof (trail_service k (origin o) ltac:(lia) base (S (lastVisit m))
   (fun i H=>Can i (le_S_n _ _ H))) as Walk.
 destruct (life m (tailWidth m) m 0 (trailSeed k (origin o)) (1-origin o) _ _ src
   eq_refl ltac:(lia) Day (fun t _=>Upper t) Fund Walk Opened)
   as (R & u & q & L & z & f & mid & Tl & Hold & Date & _ & Rows & Markers & Exp & Finish & At).
 rewrite (row_size (S m+2) (S m)) in Hold,Rows.
 destruct (slot_read m base q _ _ _ _ mid First Last Date Rows Markers Exp At) as (l & Tail & (a & b & -> & Front & Slot & Far) & Size).
 unfold at_level. cbv zeta. set (c:=negb (childAt (S m))) in *.
 change (reaches c (S m) (ended c (S m)) 0inf src).
 destruct (route_of m base _ _ St Tail) as (gs & Few & G & Begin). fold c in Begin.
 refine (reaches_after _ _ _ _ _ _ (progress_evstep _ _ _ Finish) (reaches_step _ _ _ _ _ _ _ _ Begin)).
 rewrite <-tapeOf_marks,<-tapeOf_app,app_assoc.
 rewrite cellsOf_app in Size. fold k in Far,Size. fold T in Far,Size. apply (over_rows (c:=c) (n:=m) Tl Hold eq_refl (follows_marks _ _ _ G Front) Slot);rewrite !cellsOf_app,cellsOf_marks;change (level (S m)) with k;fold T;lia.
Qed.

(** ** level_price: The price of a level and the size of its register are the same number on two scales. *)
Local Open Scope Z_scope.
(* The first visit costs at most 274 times 16^p. Both starts pay the same toll.
   At zero blanks the landing law prices the turn up to the cost of its train. *)
Lemma credit_limit m : let p:=lp (S m) in let q:=P0K (S m+2) in
 tollL q<=700*(p4 p*p4 p) /\ 0<=levelRowPrice (S m)<=p4 (q+2) /\ startCap m<=p4 (q+2).
Proof.
 intros p q. pose proof (P0K_real (S m)) as P. pose proof (lp_S m) as Next. fold q p in P,Next.
 assert (Fee:tollL q<=700*(p4 p*p4 p)).
 { pose proof (Lp_Z q) as L. replace (S q) with (2*p+4)%nat in L by lia. rewrite double_power in L. change (p4 4) with 256 in L.
   unfold tollL. pose proof (bias_bounds q). lia. }
 split;[exact Fee|]. destruct (size_unit m) as (_ & Unit & _). rewrite <- Next, !fourS in Unit.
 pose proof (proj2 (unit_square m)) as Positive. pose proof (landing_law m 0 (Z.le_refl 0) ltac:(clear - Positive; pose proof (pow4_lin (PK (m+2))); pose proof (lev_am m); lia)) as Land. unfold landingAt in Land. pose proof (lev_am m).
 destruct (visit_room (S m) 0 ltac:(lia)) as (_ & V & _).
 pose proof (level_sizes (S m)) as Big. pose proof (lev_L (S m)) as L.
 pose proof (toll_nonneg q).
 unfold levelRowPrice,startPrice,visitU,turnPrice,levelT,startCap.
 fold p q in V,Big,L |- *.
 replace (q+2)%nat with (2*p+5)%nat by lia. rewrite double_power. change (p4 5) with 1024. lia.
Qed.

(** ** line_opening: HOW A LEVEL STARTS BEHIND A CHILD, in the order of the run: the parent of the child dies; the trips of the level begin, and the first one
   leaves a frozen register in front of the suffix; the list opens the trail across it. *)
Local Open Scope nat_scope.
(* THE PARENT. A contact with a frozen word whose wake is the whole life of the child: the woken register reads the tape X0 behind the gap F, comes to blank
   tape and leaves GG blanks. The gap F and the charge of the word fix its value and count. The parent then reads one digit pair more and dies. *)
Theorem parent_dies q I p F X0 len k h u D B l c : let s0:=(atSize K1 1%nat q I):sst in let own:=(Z.of_nat len + endGap k u D + 4*Z.of_nat p - 1 + topCost 2 p + Z.of_nat F)%Z in
 2<=p -> holding s0 B l (WOv (S p) *> tc t1 *> [S0]^^F *> X0) c -> bres I=0 -> 2<=q -> (0<=I)%Z ->
 (topCost 3 p<=topCost 2 p+Z.of_nat F)%Z ->
 StepD false (atSize K1 1 (p-1) (AP (p-1) - Z.of_nat F)%Z) (fun _=>X0) (fun _=>0inf) (atSize k h u D) len -> h<=1 -> 1<=u ->
 (4*I+10+8*aL q<=own)%Z ->
 exists X g,c -[tm]->+
  ready l ([S0]^^(X-2) *> train Short (S q) g (leftBy k h u 0inf)) /\
  (Z.of_nat X=Z.of_nat B+4*I-4*Z.of_nat q+8)%Z /\ (own=4*I+10+8*aL q+Z.of_nat g)%Z.
Proof.
 intros s0 own Hp Hold B0 Hq Low Space HS H1 HE Room.
 destruct (Z_of_nat_complete (own-(4*I+10+8*aL q))%Z ltac:(lia)) as (g & Eg0).
 assert (EZ:(own=4*I+10+8*aL q+Z.of_nat g)%Z) by lia. unfold own in EZ|-*. assert (EZ0:=EZ). clear own Room Eg0.
 assert (A:topCost 2 p=topCost 3 (p-1)).
 { clear - Hp. replace p with (1+(p-1)) at 1 by lia. exact (cost_split (p-1) 1 2 ltac:(lia) ltac:(pose proof (Lp_ge (p-1));lia)). }
 set (GG:=Z.to_nat (4*I+10+8*aL q+Z.of_nat g)). set (g0:=Z.to_nat (endNeed h u D)).
 assert (EG:(Z.of_nat GG=4*I+10+8*aL q+Z.of_nat g)%Z) by (clear - Low;unfold GG;lia). clearbody GG. rewrite <-(zeros_inf g0) in HS.
 assert (Im:impact true (fun _=>stop_tape false t1 (S p) ([S0]^^F *> X0)) (fun _=>leftBy k h u 0inf) (GG+3)).
 { rewrite <-(Nat2N.id (GG+3)). refine (stopped_impact true K1 p F _ (fun _=>X0) _ _ ltac:(cbn [train_size];lia) (fun _=>eq_refl) Space _). cbn [train_size].
   pose proof (wake_sum p (p-1) ltac:(lia)) as W. replace (Z.of_nat F-Z.of_N (wakeNeed (p-1) p))%Z with (-2*aL (p-1)-6-(AP (p-1)-Z.of_nat F))%Z
    by (pose proof (L_A (p-1));unfold AP,bias;lia).
   rewrite <-(zeros_inf (Z.to_nat (Z.of_nat g0-endNeed h u D))). refine (own_life (Y:=fun _=>0inf) g0 _ HS H1 HE ltac:(unfold g0;lia) _). pose proof (L_A (p-1)). unfold AP,bias. cbn [tofs]. lia. }
 clear Space EZ A HS.
 set (V1:=(4*I+2-Z.of_nat GG)%Z).
 assert (Step:StepD true s0 (fun _=>stop_tape false t1 (S p) ([S0]^^F *> X0)) (fun _=>leftBy k h u 0inf) (atSize KE 1 (S q) V1) (10+(GG+3))).
 { replace (atSize KE 1 (S q) V1) with (next (contact K1 0) s0 (Z.of_nat (GG+3))).
   - clear - Low B0 Hq Im EG. epose proof (contact_raw K1 (2*q+1+1) I (GG+3) _ _ ltac:(lia) ltac:(lia) ltac:(discriminate)) as Row.
     rewrite B0 in Row. exact (Row ltac:(cbn [need];lia) ltac:(discriminate) Im).
   - clear. unfold s0,atSize,next,valueOf,size. cbn [contact Nat.even kind turn more plus]. unfold V1. rewrite p4_1. f_equal;[f_equal|];lia. }
 rewrite <-stop_cells in Hold. destruct (pass_word (r:=0inf) Step Hold) as (d & Run & At).
 assert (Eg:(endNeed 1%nat (S q) V1=-Z.of_nat g)%Z) by (unfold endNeed;replace (S q-1) with q by lia;lia).
 destruct (gap_end l 0 _ At (le_n 1) ltac:(lia) ltac:(lia)) as (y & EX & RD). rewrite Eg in RD. replace (Z.to_nat _) with g in RD by lia. rewrite end_train in RD.
 exists (y+2),g. rewrite Nat.add_sub. split;[exact (progress_trans _ _ _ _ Run RD)|]. split;[unfold endGap,V1 in EX;cbn [tofs] in EX;lia|exact EZ0].
Qed.
(* THE FIRST TRIPS. A line starts with a wide gap, passes all visits but the first, and its death leaves the rest of the gap. *)
Local Open Scope Z_scope.
(* The word left by the first register and the short gap before it. *)
Definition lineFront p := (3*p+7)%nat.
Definition at_B m g r := leftBy K1 0 (S (lineFront (lp (S m)))) ([S0]^^g *> r).
Definition last_gap m gd := Z.of_nat gd mod 4=2 /\ Z.of_nat gd<=p4 (lineFront (lp (S m))+2).
Definition DeathGap (m:nat) base (g:nat) (rr:side) (dst:Q*tape) : Prop :=
 exists gd:nat,last_gap m gd /\ dst=diesAt (S m+2) base 1 gd (at_B m g rr).
(* A level starts in front of a train of p+2 markers, as a word of this size leaves it. The first gap a pays the turn and the first visit, with b left.
   The register of this visit keeps the value I, reads the whole train, which gives V, and freezes in the gap g. The b blanks and V are more than
   visit 0 leaves on a regular level. They pay the toll, and the level goes on from visit 1. *)
Theorem start_gap m (a g:nat) rr : let p:=lp (S m) in let A:=Z.of_nat a-levelT (S m) in let C:=p4 (lineFront p+2) in
 16*p4 p<=A<=128*p4 p -> A mod 4=0 -> C<=Z.of_nat g ->
 exists base dst h,stopped (S m) base /\
 ready (pile (levelK (S m))) ([S0]^^a *> train Short (S (S p)) g rr) -[tm]->+ dst /\
 Z.of_nat g-C<=Z.of_nat h<=Z.of_nat g /\ DeathGap m base h rr dst.
Proof.
 intros p A C Excess Mod Room. set (q:=S (S p)). set (x:=p4 p) in *. set (E:=visitV (S m) 0).
 destruct (level_sizes (S m)) as (Pa & Am & Big & Lin & X2 & _). pose proof (lev_L (S m)) as Lp1.
 destruct (visit_room (S m) 0 (Nat.le_0_l _)) as (Cross & EQ & _).
 pose proof (exitV_4 p (S p) (visitP (S m) 0) : E mod 4=0) as E4.
 pose proof (GK_mod4 (S m) 0) as V4. pose proof (GK_cap (S m+2) 0 (Nat.le_0_l _)) as E1. rewrite (proj1 (pair_scale _)),Nat.add_sub in E1. pose proof (GK_low (S m+2) 0) as Low.
 pose proof (proj1 (credit_limit m)) as Fee. fold p in Cross. fold p x E in Pa,Am,Big,Lin,X2,Lp1,EQ,E1,Fee.
 destruct (Z_of_nat_complete (Z.of_nat a-turnPrice (S m))) as (b & Eb);[unfold turnPrice,readY;fold p;clear - Excess Pa Am Big Lp1;unfold A in *;lia|].
 assert (B:x<=Z.of_nat b<=128*x /\ Z.of_nat b mod 4=1) by (rewrite <-Eb;unfold turnPrice,readY;fold p;clear - Excess Mod Pa Am Big Lp1;unfold A in *;lia). destruct B as (B1 & B4).
 pose proof (pinch_gap (S m) _ _ (level_table (S m)) a b (N.to_nat (6*LpN (S p))) (train Short (S p) g rr)
   ltac:(clear - Eb;unfold turnPrice in Eb;lia)) as Pinch.
 change (mk6 *> [S0]^^(N.to_nat (6*LpN (S p))) *> train _ _ _ _) with (train Short q g rr) in Pinch.
 (* The register of visit 0 reads the whole train and freezes in the gap. *)
 destruct (fresh_fall (N.of_nat b) (pile (levelA (S m))) (train Short q g rr) Cross ltac:(clear - B1 Pa Am Big;lia)) as (c1 & M1 & Run1 & H1 & Mass1).
 change (exitV _ _ _) with E in H1,Mass1. rewrite nat_N_Z in H1,Mass1. set (I:=E+4-Z.of_nat b) in *.
 set (V:=16*afterValue q (I+2)-16). set (z:=(2+(S p+p+3+q))%nat).
 assert (Qx:p4 q=16*x /\ p4 (lineFront p+2)=262144*(x*(x*x))).
 { unfold q,lineFront. replace (3*p+7+2)%nat with (p+(p+p)+9)%nat by (clear;lia). rewrite !fourS,!p4plus. change (p4 9) with 262144. fold x. clear;split;ring. }
 destruct Qx as (Eq & EC). unfold C in *. clear C. rewrite EC in Room|-*.
 assert (VB:2000*(x*x)<=V /\ V+2000*(x*x)<=70144*(x*(x*x))).
 { assert (EV:15*V=3840*(x*I)-32768*(x*x)+7680*x-112) by (unfold V;rewrite Z.mul_sub_distr_l,Z.mul_shuffle3,fall_price,Eq;ring).
   assert (XI:x*(1000*x)<=x*I<=x*(274*(x*x))) by (split;apply Z.mul_le_mono_nonneg_l;unfold I;clear - B1 EQ Am Big X2;lia).
   clear - EV XI X2 Am Big. lia. }
 pose proof (Tthr_range z) as CB. pose proof (mass_formula q) as Mass. rewrite Eq in Mass.
 pose proof (reads_short q (S p+p+3) (I+2) 0 ltac:(clear;lia) ltac:(unfold V in VB;clear - VB X2 Am Big;lia)) as Reads.
 change (N.to_nat 0) with 0%nat in Reads. cbn [Z.of_N] in Reads. rewrite Z.sub_0_r,Z.add_simpl_r in Reads. fold z V in Reads. change g with (0+g)%nat in H1. rewrite train_zeros in H1.
 destruct (pass_word Reads H1) as (d0 & Run2 & H2).
 destruct (gap_end _ _ _ H2 (Nat.le_0_l _) ltac:(unfold z;clear;lia)
  ltac:(unfold endNeed;clear - CB VB Room Lin Am Big X2;unfold z,q in *;lia)) as (y & Count & Run3).
 unfold endNeed in Run3. unfold endGap in Count. cbn [tofs length] in Count,Run3.
 replace (leftBy K1 0 z) with (leftBy K1 0 (S (lineFront p))) in Run3 by (f_equal;unfold z,q,lineFront;clear;lia). set (R1:=leftBy _ _ _ _) in Run3.
 (* What it has read more than at a regular start enters the first gap. *)
 assert (Ey:Z.of_nat y-visitN (S m) 0=V-E+Z.of_nat b+Z.of_nat (trainMass q)-4*Z.of_nat p-7)
  by (unfold visitN;fold p;unfold I,z,q in *;clear - Count Mass1;lia).
 pose proof (toll_nonneg (P0K (S m+2))) as U0.
 destruct (Z_of_nat_complete (GK (S m+2) 0+Z.of_nat y-visitN (S m) 0-tollL (P0K (S m+2)))) as (gd & Egd);
   [clear - Fee Ey VB EQ B1 X2 Am Big Mass Lin Low;unfold q in *;lia|].
 destruct (row_death (S m) 0 y gd R1 ltac:(clear;pose proof (proj1 (list_count (S m+2)));lia)
   ltac:(clear - Ey VB EQ B1 X2 Am Big Mass Lin;unfold q in *;lia) ltac:(clear - Egd;lia)) as (base & St & Run5).
 exists base. eexists. exists (Z.to_nat (Z.of_nat g-(V+Tthr z+2))). split;[exact St|]. split;[exact (progress_trans _ _ _ _ Pinch (progress_trans _ _ _ _ (evstep_progress_trans _ _ _ _ Run1 (evstep_progress_trans _ _ _ _ Run2 Run3)) Run5))|].
 split;[clear - CB VB Room X2 Lin Am Big;unfold z,q in *;lia|]. exists gd. split;[|reflexivity].
 unfold last_gap. fold p. split.
 + pose proof (bias_four (P0K (S m+2)) ltac:(clear;unfold P0K;lia)) as U4. clear - Egd Ey E4 V4 B4 Mass U4. unfold V,tollL in *. lia.
 + rewrite EC. clear - Egd Ey E1 B1 EQ Mass VB X2 U0 Am Big Lin. unfold q in *. lia.
Qed.
Local Open Scope nat_scope.
(* THE OPENING. The line starts with a short gap, a frozen word, then the gap G that
   pays for every visit up to the contact. The first register takes in
   the short gap, wakes the word and dies in G. On the way back the first
   pair closes in front of two trains and reads them as at a regular opening. *)
Theorem first_register m base G R src Tail : let e:=firstHeight true m in 0<m -> DeathGap m base G R src ->
 replies Tail m (PL (level (S m)) 1) e G (behind true R) ->
 registerAt true (S m) base Tail src.
Proof.
 intros e Pos (gd & Eg & ->) (_ & _ & Reply). set (ka:=S m+2). assert (K:2<=ka) by (unfold ka;lia).
 (* Express all the heights in terms of the counter width z. *)
 set (z:=lp (S m)). pose proof (P0K_real (S m)) as E0. fold ka z in E0.
 pose proof (proj1 (list_count ka)) as Len. set (p0:=P0K ka) in *.
 set (p:=6*z+17). set (t:=7*z+17). set (q:=sizeM ka). set (w:=e+PL ka 1+4).
 assert (Heights:20<=z /\ PK ka=4*z+8 /\ q=8*z+20 /\ PL ka 1=16*z+40 /\ e=5*z+13).
 { pose proof (P0_min ka). change e with (5*z+13). cbn [PL]. unfold q,sizeM,PEof,Pnx,PK. fold p0. lia. }
 destruct (Reply Pos) as (Big & Back). change (128*p4 w<=Z.of_nat G)%Z in Big.
 pose proof (seven_sizes p0 p ltac:(lia)) as Pp.
 pose proof (seven_sizes p t ltac:(lia)) as Pt. pose proof (seven_sizes t q ltac:(lia)) as Tq.
 pose proof (seven_sizes q w ltac:(lia)) as Qw. pose proof (four_pos p0) as P0.
 refine (ascent ka 1 base gd (at_B m G R) (fun y T=>exists h,(priceBand t y /\ Z.of_nat G-32*p4 t<=Z.of_nat h<=Z.of_nat G)%Z /\ T=behind false R false t h)
   _ K (le_n _) _ _).
 - (* The first register wakes the frozen word before it dies. *)
   fold p0. intros s B M (_ & Bs) l c Hold. destruct Eg as (D4 & Dg). fold z in Dg. set (f:=lineFront z) in *.
   assert (F:f=3*z+7) by reflexivity. rewrite p4plus in Dg. change (p4 2) with 16%Z in Dg.
   replace (wide p0) with (4*z+7) in M by (clear - E0;unfold wide;lia).
   pose proof (seven_sizes f (4*z+7) ltac:(clear - F Heights;lia)) as Wide. pose proof (four_pos f) as F0.
   pose proof M as ((V & -> & Res) & _). pose proof (pow_dig (4*z+7) 1 (le_n _)) as Width.
   destruct (take_blanks 3 (p4 (p0-3)) (p4 f) K1 _ V 0 gd B l _ c ltac:(clear;lia) ltac:(clear;pose proof (four_pos (p0-3));lia) M
     ltac:(clear - Wide Dg F0 Width;change (keep K1 (p4 f)) with (32*p4 f)%Z;lia) Hold) as (Held & In).
   replace (bres (V-Z.of_nat gd)) with 2 in In by (clear - Res D4;unfold bres in *;lia).
   pose proof (seven_sizes f t ltac:(clear - F;lia)) as Ft.
   assert (Pass:toGap 8 f KV 1 t l ([S0]^^G *> R) c).
   { eexists _,(K1,2*(4*z+7)+1+1,(V-Z.of_nat gd)%Z),(B+gd),(leftBy K1 (exitHead 1 K1) (S f)). split;[clear - Bs Dg F0 Ft P0 Pp Pt;lia|]. split;[|exact (conj In Held)].
     exact (cross_left 8 f 0 1 K1 K1 (S f) (4*z+7) 2 KV t ltac:(clear - F Heights;lia) (Nat.le_0_l _) (le_n _) ltac:(discriminate) ltac:(clear - F;cbn;f_equal;lia)). }
   destruct (margin_gap Pass (le_n _) ltac:(clear - Heights;lia) ltac:(clear - Tq Qw Big;lia)) as (y & h & Y & Hg & Die).
   exists (behind false R false t h),y. split;[|exact (progress_evstep _ _ _ Die)].
   split;[rewrite fourS;clear - Y P0 Pp Pt;unfold priceBand in Y;lia|exists h;exact (conj (conj Y Hg) eq_refl)].
 - (* The third crosses the train of its parent like the far side of a row, and the pair closes in front of two trains. *)
   fold p0. intros y T b (h & (Y & Hg) & ->) (Hb & _) l c Stop. rewrite fourS in Hb. unfold priceBand in Y.
   set (X:=behind false R false t h) in *. replace (S (PK ka)) with (2*p0+3) in Stop by (unfold PK;fold p0;lia).
   assert (Here:kept b (behind false X) true (S (S p0)) (train Short (S (S p0)) b X)).
   { exists b. split;[pose proof (four_pos (S (S p0)));lia|exact (end_train KE (S (S p0)) b X)]. }
   destruct (rear_turns false X b true (2*p0+3) (S (S p0)) p _ ltac:(lia) ltac:(unfold p;lia) ltac:(clear - Hb Y Pt P0 Pp;lia)
     Here l c Stop) as (Rear & v & (V & a & A & <-) & Fall).
   exists (behind false X false p a),v. split;[|exact Fall]. split;[exact (price_room (PK ka) p v ltac:(clear - Heights;lia) V)|].
   split;[change (2*Z.of_nat v<=p4 q)%Z;unfold priceBand in V;lia|].
   intros l' c' Stopped. unfold X in Stopped. change (PEof (PK (S m+2))) with q in Stopped. clearbody q.
   pose proof (pair_trains false t w (q:=q) (n:=p) (h:=a) (R:=[S0]^^h *> R)
     ltac:(clear - Heights;lia) ltac:(clear - A Y Hb Pt P0 Pp;split;[lia|discriminate]) Stopped) as Ready.
   destruct (margin_gap Ready ltac:(clear;lia) ltac:(clear - Heights;lia) ltac:(clear - Big Hg Tq Qw;lia)) as (u & f & Bm & Bf & Finish).
   exists (behind true R false w f),u. split;[|exact (progress_evstep _ _ _ Finish)].
   apply Back;[exact Bm|]. exists f. split;[change (Z.of_nat G-64*p4 w<=Z.of_nat f<=Z.of_nat G)%Z;lia|reflexivity].
Qed.

(** ** level_child_end: Every last register funds the opening of the following level. *)
Local Open Scope sym_scope.
(* THE END OF A LEVEL IS THE START OF THE NEXT. The last register reads all that is left and ends, and its margin bounds the gap own: the length read and the
   end of this register. Up to C this gap is the first gap of the next level, and it pays for every visit there. On a regular level C pays for the return to
   the left end and the run to the first death. After a child the parent dies as well, and C pays for it and for the first visit of a line. *)
Theorem restart m c : at_level m c -> begins (S m) c.
Proof.
 intros (s & X & (len & s1 & Way & u & j & b & Win & Good) & Begin). unfold begins.
 change (childAt (pred (S m))) with (childAt m). set (C:=p4 (3*lp (S m)+10)).
 set (a:=exitHead (origin (negb (childAt m))) j) in *.
 assert (A:a<=1) by (unfold a,origin;destruct j,(negb _);cbn;lia).
 destruct (window (childAt m) m u j Win) as (Budget & First).
 destruct (margin_end _ 0 j a u b s1 (Z.le_refl _) ltac:(lia) A (le_n _) Good) as (I & -> & Pos & Net & _).
 change (Z.of_nat (S _)) with 257%Z in Net. set (own:=(Z.of_nat len+endGap j u I)%Z).
 pose proof (P0K_real (S m)) as Size. pose proof (four_pos (3*lp (S m)+9)) as C0.
 assert (Cost:(C<=own)%Z /\ forall g,(own-C<=Z.of_nat g<=own+C)%Z -> (p4 (u-6)<=Z.of_nat g<=p4 (u+3))%Z).
 { destruct (begun_rep Begin) as (W & G & Rep). pose proof (way_length Way Rep A) as Len.
   pose proof (scale_p4 6 (u-6) u ltac:(clear - Budget;lia)) as Small. pose proof (scale_p4 3 u (u+3) ltac:(clear;lia)) as Large.
   pose proof (compare_p4 (3*lp (S m)+10) (u-6) ltac:(clear - Size Budget;lia)) as Bound. fold C in Bound.
   pose proof (four_pos (u-6)) as PosI. clear - Net Small Large Len Pos Bound PosI. split;[|intros g H];unfold own in *;lia. }
 destruct Cost as (Cost & Fit). pose proof (fun g H=>First g (Fit g H)) as Pays. assert (V:2<=u) by (clear - Budget;lia).
 clear First Fit Budget Win Good Net Pos.
 set (p:=lp (S m)) in *.
 assert (EC:(C=4*p4 (3*p+9))%Z) by (unfold C;rewrite <-fourS;f_equal;lia). clearbody C. destruct (childAt m) eqn:Kind;cbn [negb origin] in *.
 - destruct m as [|n];[discriminate Kind|]. destruct (trail_ends n) as (_ & Odd & One). rewrite Kind in One. symmetry in One. apply Nat.eqb_eq in One. rewrite One in Odd.
   change (Nat.even n=false) in Odd. clear One Kind Size. destruct Begin as (-> & B & Cnt & Hold). cbn [pred] in *. unfold nextCount in Cnt.
   pose proof (proj1 (level_ratio (S n))) as Q0. pose proof (child_gap n Odd) as Rg. destruct (size_unit (S n)) as (_ & D & _). rewrite fourS in D.
   destruct (child_room n Odd) as (F & Mod & L). cbv zeta in F,Mod,L.
   assert (Size:S p=qE (S n)) by (unfold p;rewrite (lp_S (S n));clear;lia). pose proof (Lp_Z (qE (S n))) as LQ. pose proof (fourS p) as Xq. rewrite Size in Xq.
   pose proof (compare_p4 (qE (S n)+6) (3*p+9) ltac:(clear - Size;lia)) as P. rewrite p4plus in P. change (p4 6) with 4096%Z in P. rewrite fourS in LQ.
   set (q:=qE (S n)) in *. set (T:=landingAt (S n) (gapC n)) in *.
   assert (Hq:64<=q) by (pose proof (lev_pa (S n));pose proof (lev_am (S n));unfold q;lia).
   pose proof (Lp_ge q) as Big. pose proof (cost_range 2 q) as Cl. pose proof (cost_range 3 q) as Cu.
   (* The parent adds or takes at most a part of C. *)
   assert (Bd:(own-p4 (3*p+9)<=own+4*Z.of_nat q-1+topCost 2 q+Z.of_nat (GE n)-10-4*T-8*aL q<=own+p4 (3*p+9))%Z)
    by (unfold q in *;clear - D Q0 Rg L Cl P LQ;lia).
   destruct (parent_dies q T q (GE n) X len j a u I B _ c ltac:(lia) Hold ltac:(unfold bres;clear - Mod;lia) ltac:(lia) ltac:(clear - D L Big Hq LQ;lia)
     ltac:(unfold q in *;clear - Q0 Rg Cl Cu;lia) Way A ltac:(lia) ltac:(clear - Bd Cost EC C0;unfold own in *;lia)) as (Z0 & gg & R1 & EX & EG).
   assert (Ex:(Z.of_nat (Z0-2)-levelT (S (S n))=3*T+12)%Z) by (cbn [levelT];clear - Cnt EX Mod L D Hq LQ Big;lia).
   pose proof (start_gap (S n) (Z0-2) gg (leftBy j a u 0inf)) as Start. cbv zeta in Start. fold p in Start. rewrite Size in Start.
   replace (lineFront p+2) with (3*p+9) in Start by (unfold lineFront;clear;lia).
   destruct (Start ltac:(clear - Ex D L LQ Big Xq;lia) ltac:(clear - Ex Mod;lia) ltac:(clear - EG Bd Cost EC C0;unfold own in *;lia)) as (base & dst & h & St & R3 & Hh & Gap).
   exists base. split;[exact St|].
   refine (opened_after _ _ _ _ _ (progress_trans _ _ _ _ R1 R3) _).
   exact (first_register (S n) base h _ dst _ (Nat.lt_0_succ n) Gap (Pays h ltac:(clear - Hh EG Bd EC C0;unfold own in *;lia))).
 - destruct Begin as (B & Cap & Hold). destruct (credit_limit m) as (_ & Pay & Limit).
   pose proof (compare_p4 (P0K (S m+2)+2) (3*p+9) ltac:(pose proof (lev_pa (S m));lia)) as Fund.
   destruct (pass_word (r:=0inf) Way Hold) as (d & Go & At). destruct (blank_end At A ltac:(lia)) as (g & Price & Read).
   destruct (Z_of_nat_complete (Z.of_nat g-levelRowPrice (S m)) ltac:(unfold own in Cost;lia)) as (gd & Paid).
   pose proof (right_marker j u ltac:(lia)) as Front.
   destruct (pinch_death (S m) g gd _ Front ltac:(lia)) as (base & St & Run). exists base. split;[exact St|].
   refine (opened_after _ _ _ _ _ (progress_trans _ _ _ _ (evstep_progress_trans _ _ _ _ Go Read) Run) _).
   exact (regular_ascent m base _ gd _ (Pays gd ltac:(unfold own;lia))).
Qed.

(** * 6. The start and the induction *)

(** ** start_run: The blank tape is the start of level two: the run to the first row that pays for it, and the opening of its trail. *)
Local Open Scope N_scope.
(* The first row in front of the ground that pays for level 2, and behind it what level 1 has left: a train of 307 markers. *)
Definition row2 : N := 308127534720746733625284364295672194434239590886485678177739004305563896227645822382854658858591259269998781615412769429525414938104732947273537867369785367058091640477411160364951220991.
(* The gaps of a train by powers of four, so that they can be counted out. *)
Fixpoint startGaps (q : nat) : list N := match q with O => [] | S i => Z.to_N (8 * p4 i - 2) :: startGaps i end.
Lemma gaps_train q : startGaps q = dtsN q.
Proof. induction q as [|q IH]; [reflexivity|]. cbn [startGaps dtsN]. rewrite IH, <- six_LZ, N2Z.id. reflexivity. Qed.
Definition runs2 : list run := (S0,row2) :: fold_right (fun g rr => (S1,6)::(S0,g)::rr) [(S1,6);(S0,1);(S1,7)] (startGaps 307).
Lemma runs2_den : den runs2 0inf = [S0]^^(N.to_nat row2) *> farWord false KE 307.
Proof.
 change (farWord false KE 307) with (trailR (dtsN 307) (den [(S1,6);(S0,1);(S1,7)] 0inf)).
 unfold runs2. rewrite gaps_train. cbn [den]. f_equal.
Qed.
(* The blank tape, with as many cells as the tape at the end has. *)
Definition startRuns : rcfg := let '(_,l,_,r) := readyRuns runs2 in let width := fold_right (fun r n => snd r + n) 0 in
 (A,[(S0,1185)],S0,[(S0,width l + width r - 1185)]).
Lemma start_blank : denoteAt startRuns 0inf 0inf = c0.
Proof. unfold startRuns, readyRuns, denoteAt. cbn [den]. rewrite !zeros_inf. reflexivity. Qed.
Lemma run2 : Pos.iter run_step startRuns 4255136 = readyRuns runs2.
Proof. vm_cast_no_check (eq_refl (readyRuns runs2)). Qed.
Local Open Scope Z_scope.
Lemma first_death : exists base gd, stopped 0 base /\ (3*p4 240+40*p4 238<=Z.of_nat gd /\ 64*Z.of_nat gd<=p4 605) /\
 denoteAt (readyRuns runs2) 0inf 0inf -[tm]->+ diesAt 2 base 0 gd (farWord false KE 307).
Proof.
 rewrite readyRuns_den, runs2_den. set (g:=Z.of_N row2-levelRowPrice 0).
 assert (Size:3*p4 240+40*p4 238<=g /\ 64*g<=p4 605)
  by (unfold g,levelRowPrice,turnPrice,startPrice,tollL;rewrite !L_power;split;apply Z.leb_le;vm_compute;reflexivity).
 assert (G:Z.of_nat (Z.to_nat g)=g) by (apply Z2Nat.id;pose proof (four_pos 240);pose proof (four_pos 238);lia).
 destruct (pinch_death 0 (N.to_nat row2) (Z.to_nat g) _ (right_marker KE 307 ltac:(lia)) ltac:(rewrite G;unfold g;lia)) as (base & St & Run).
 exists base,(Z.to_nat g). split;[exact St|]. split;[rewrite G;exact Size|exact Run].
Qed.
Local Open Scope nat_scope.
Local Ltac evaluated := rewrite ?L_power; first [apply Z.leb_le|apply Nat.leb_le|apply Nat.ltb_lt]; vm_compute; reflexivity.
Local Notation R2 := (suffixWidth 0).
(* THE OPENING at level two. The gap is short: the third register takes it into its account and crosses the suffix to blank tape. *)
Theorem first_opening base gd : (3*p4 240+40*p4 238<=Z.of_nat gd /\ 64*Z.of_nat gd<=p4 605)%Z ->
 registerAt false 0 base R2 (diesAt 2 base 0 gd (farWord false KE 307)).
Proof.
 intros (Lo & Hi). unfold registerAt. cbv zeta. refine (regular_opening 2 base _ (40*p4 238)%Z gd _ (le_n _) ltac:(evaluated) Lo _).
 change (2*P0K 2) with 238. change (next_size (P0K 2)) with 605. intros g (Low & High).
 apply (first_cross 240 913 _ R2 ltac:(evaluated) ltac:(evaluated) ltac:(evaluated) ltac:(change (Pnx 240) with 968;unfold suffixWidth;lia)). intros l x Pass.
 exact (open_gap false KE 307 Pass ltac:(clear;lia) ltac:(discriminate) ltac:(split;evaluated) ltac:(clear - Low High Hi;lia)).
Qed.
(* So the blank tape already is the start of level two. *)
Theorem blank_start : begins 0 c0.
Proof.
 destruct first_death as (base & gd & St & Gap & Death). rewrite <-start_blank. exists base. split;[exact St|].
 exact (opened_after _ _ _ _ _ (evstep_progress_trans _ _ _ _ (steps_ok _ _ _ _ _ run2) Death) (first_opening base gd Gap)).
Qed.

(** ** start_number: Level two from its start to its end: its one row, which is the trail, and the last register that reads it. *)
Local Open Scope sym_scope.
(* Nine full visits at this scale. The tenth pays the toll at its fourth marker. *)
Definition q2 := rowPrice (trailRow 2) (trailSeed 2 0).
Definition hold2 := Z.to_N (q2 9-tollL 240).
Definition last2 := (level_kind_last_row 2 0 9 4 (le_n _) ltac:(lia) (le_n _) eq_refl)%nat.
(* The number of words of size 240 is too large to count out. The bounds take it, and the first price of the trail, by powers of four. *)
Lemma seed_power k s : trailSeed k s =
  ((17*493*(15*GK k (4+s)+dK k)*(30*FF (P0K k)-1)-crK k)/255)%Z.
Proof. pose proof (first_mass k (6+s) ltac:(lia)) as M. unfold vL in M. unfold trailSeed. cbn [Nat.add Nat.sub] in *. lia. Qed.
Local Ltac bound := unfold hold2,q2,tollL; rewrite ?L_power,?seed_power; first [apply Z.leb_le|apply Nat.leb_le|apply Z.ltb_lt|apply Nat.ltb_lt]; vm_compute; reflexivity.
Section LevelTwo.
Local Notation R2 := (suffixWidth 0).
(* THE READING at level two. The trail is the contact row, so the scale changes only in front of the fee: the last markers of the trail and the train that the
   toll leaves stand there alone, then the fee and the older word of size 483. *)
Lemma read2 gs fee old g T : length gs=4%nat -> Forall (ranged 240) gs -> tailAt R2 T -> ranged 1937 g -> readBounds 240 (Bare fee,Some old) ->
 forall s,arrived (fun st=>fst st=K1) 2 244 240 0 s ->
 reads_to s (tapeOf ((marksOf gs++[Trn 240 hold2])++slotList 240 (Bare fee,Some old)++singleton 968 g) T) 0inf (ended true 0).
Proof.
 intros Four Marks (kind & p & <- & First) G (Fee & _ & Paid) s At. unfold suffixWidth in First.
 assert (Cells:cellsOf (marksOf gs++[Trn 240 hold2])=(4+242)%nat) by (rewrite cellsOf_app,cellsOf_marks,Four;reflexivity).
 change (slotList 240 _) with ([gapMark fee]++[Word 483 old]). rewrite <-(app_assoc [gapMark fee]),app_assoc,tapeOf_app.
 refine (read_level (c:=true) (n:=0) (r:=2) (d:=2) (e:=3) (lo:=244) (P:=240) (T:=240) (a:=marksOf gs++[Trn 240 hold2]) (b:=[]) (q:=[gapMark fee]) (g:=old) (z:=g) (kind:=kind) (p:=p)
   (fun st=>fst st=K1) (fun st=>fst st=KE) ltac:(bound) ltac:(bound) ltac:(bound) (leads_app _ _ _ _ _ _ (K1_gaps _ _ Marks) _) (leads_nil _ _ _ (fun _ H=>H)) _ _ _ _ Paid G _ _ s At).
 - apply slot_train;[split;bound|split;bound|]. intros [f i] F. cbn [fst] in F. subst f. reflexivity.
 - apply mark_one;[exact Fee|]. intros [f i] F i1 _. cbn [fst] in F. subst f. split;discriminate.
 - rewrite Cells. bound.
 - rewrite app_nil_r,Cells. bound.
 - rewrite cellsOf_app,Cells. bound.
 - clear - First. change (11<=p<=1938)%nat. lia.
 - rewrite cellsOf_app,Cells. intros w v Lo Hi Z. change (244+247<=w)%nat in Lo. change (2*w<=2*740+3*247)%nat in Hi. change (0+w+483+968+p+6<=v<=0+w+483+968+p+9)%nat in Z.
   unfold endWin. change (room 0) with (N.to_nat 3412). lia.
Qed.
Local Open Scope nat_scope.

Local Notation d := (trailRow 2).
Local Notation r := (trailSeed 2 0).
(* THE LEVEL. The trail is the contact row and goes one visit further, to its last pair. *)
Theorem first_level c : begins 0 c -> exists f,c -[tm]->+ f /\ at_level 0 f.
Proof.
 intros (base & St & Opened).
 (* Nine visits are ordinary, and the list has pairs for ten. *)
 pose proof (proj1 (visit_budget 2 0 (le_n _) 8) ltac:(bound)) as Pay.
 pose proof (trail_service 2 0 (le_n _) base 10 ltac:(intros j J;change (S (pairAt 0 j)<=26);unfold pairAt;lia)) as Walk.
 destruct (tenth_contact d r 9 R2 (trailState 2 0 base) _ Pay ltac:(lia) Walk Opened) as (R & u & Left & Band2 & (_ & Read) & _ & e & Run & Nine).
 set (A:=tapeOf (slotList 240 (returnFields d r 1 0 9)) (tapeOf (singleton 968 u) R)).
 change (trailState 2 0 base (rowAt d r 9 (returnFields d r 1 0 9) (tapeOf (singleton 968 u) R)) 9 e) in Nine.
 unfold rowAt,rowTape in Nine. fold A in Nine.
 pose proof (proj2 (emitted_tags d r 9 (proj1 Pay)) A) as Pass9.
 rewrite (proj1 last2) in Pass9.
 pose proof (passes_turn Pass9 (toll_turn 240 (q2 9) A ltac:(bound) ltac:(bound))) as Turn.
 destruct (visit (proj2 (Walk 9 (le_n _) _ _ Nine)) Turn) as (dst & Up & Last).
 assert (Tail:trailTailAt 2 0 9 4 base (objTape (Trn 240 hold2) A) dst).
 { unfold trailTailAt,marksLeft. rewrite trailR_app. exact Last. }
 pose proof (fold 0 base 0 9 3 _ dst St eq_refl eq_refl Tail) as Wake. rewrite <-tapeOf_marks in Wake. change (objTape ?a ?t) with (tapeOf [a] t) in Wake. unfold A in Wake. rewrite <-!tapeOf_app,<-app_assoc in Wake.
 destruct (reaches_step true 0 _ (ended true 0) _ 0inf dst (read2 (tl (marksLeft 2 0 9 4)) _ _ u R eq_refl (Forall_inv_tail (proj2 last2)) Left Band2 Read) Wake) as (f & Go & End).
 exists f. split;[|exact End].
 exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Up Go)).
Qed.
End LevelTwo.

(** ** level_induction: The induction goes from the start of one level to the start of the next, and the blank tape is the start of level two. *)
Local Open Scope nat_scope.
(* Level n+2 runs to the start of its last register, and there the next level begins. *)
Theorem next_level n c : begins n c -> exists d,c -[tm]->+ d /\ begins (S n) d.
Proof.
 intro Start. assert (Level:exists d,c -[tm]->+ d /\ at_level n d)
   by (destruct n as [|m];[exact (first_level c Start)|exact (over_contact m c Start)]).
 destruct Level as (d & Run & End). exists d. exact (conj Run (restart n d End)).
Qed.
Theorem nonhalt: ~halts tm c0.
Proof.
 apply (progress_nonhalt tm (fun c=>exists n,begins n c) _).
 - intros c [n At]. destruct (next_level n c At) as (d & Run & Next). exists d. split;[exists (S n);exact Next|exact Run].
 - exact (ex_intro _ 0 blank_start).
Qed.
(* The same for the machine as its text, with the words of BusyCoq alone. *)
Theorem nonhalt_of_text: ~halts (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC"%string) c0.
Proof. exact nonhalt. Qed.

Print Assumptions nonhalt.
Print Assumptions nonhalt_of_text.
