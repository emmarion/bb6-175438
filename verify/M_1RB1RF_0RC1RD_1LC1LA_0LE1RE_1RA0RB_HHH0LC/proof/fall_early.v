(* A register of an early level falls through the markers of a train and climbs at the last one; its value and the word that it leaves. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require contact_word frozen_word train_left machine_rules price_register raw_register register_cost register_jump register_round sweep_round sweep_tape word_block word_cell_count word_top word_value register_head tape_walk.
From L3 Require Import register_size.
Import ListNotations.
Import register_round register_jump price_register word_block word_value(Ew, edg) contact_word machine_rules sweep_tape sweep_round register_cost word_cell_count register_head.
Local Open Scope N_scope.
(* The price Y in front of a train of p markers goes on to 4^p Y - 8 (16^p - 1) / 15 behind it. *)
Definition afterValue p (Y : Z) : Z := (frozen_word.contact_child_words.absI (Y - 2) (train_left.dtsN p) + 2)%Z.
Lemma fall_price p Y : (15 * afterValue p Y = 15 * (p4 p * Y) - 8 * (p4 p * p4 p) + 8)%Z.
Proof.
  unfold afterValue. pose proof (frozen_word.frozen_word.absI_train p (Y - 2)) as E. cbv zeta in E. lia.
Qed.
(* The value of the shorter register that a register of M letters leaves behind q markers, from the price Y in front of them. *)
Definition exitV (q M : nat) (Y : Z) : Z := (64 * p4 (S (M + q)) + 12 - 32 * afterValue q Y)%Z.
Lemma exitV_15 q M Y : (15 * exitV q M Y = 960 * p4 (S (M + q)) - 480 * p4 q * Y + 256 * (p4 q * p4 q) - 76)%Z.
Proof. unfold exitV. pose proof (fall_price q Y). lia. Qed.
(* What a fall leaves. In front of g blanks and a tape rr, X becomes a register of PE letters in front of almost the whole gap. Its value is V + 4 less the gap,
   and B counts its cells. No digit of it is known. Whoever comes next reads V, B and g only: the register overflows (leaves_ovf), or it wakes the child of an
   overflowed word (child_lives.leaves_child), or it reads the next marker. *)
Definition leaves (PE : nat) (V B : Z) (X : N -> side -> side -> Q * tape) : Prop :=
  (24 * Z.of_nat PE + 44 <= V)%Z /\ forall g, 24 * N.of_nat PE + 40 <= g -> let s := (register_state.KE, [], PE, V + 4 - Z.of_N g)%Z in exists x n G,
    raw_register.Rep s x G /\ g <= G + 9 /\ (Z.of_nat (n + raw_register.clS s x) + Z.of_N G = B + 6 * Z.of_nat PE + 11 + Z.of_N g)%Z /\
    forall l rr, X g l rr -[tm]->* raw_register.cfgS s x l n ([S0]^^(N.to_nat G) *> rr).
(* Whatever comes to such a place leaves the same. *)
Lemma leaves_from PE V B V' B' X X' : leaves PE V B X -> V' = V -> B' = B -> (forall g l rr, X' g l rr -[tm]->* X g l rr) -> leaves PE V' B' X'.
Proof.
  intros (Low & R) -> -> Come. split; [exact Low|]. intros g Hg. destruct (R g Hg) as (x & n & G & Rx & GG & C & Run). exists x, n, G. do 3 (split; [assumption|]).
  intros l rr. exact (evstep_trans _ _ _ _ (Come g l rr) (Run l rr)).
Qed.
(* At the price of at most 8 PE + 13 blanks it is a word of letters. *)
Lemma leaves_word {PE V B X} : leaves PE V B X -> forall {g}, 24 * N.of_nat PE + 40 <= g -> exists w n G, okG w /\ length w = PE /\ g <= G + 8 * N.of_nat PE + 13 /\
  (Ew w = V + 4 - Z.of_N g + Z.of_N G)%Z /\ (Z.of_nat n + Z.of_N (cellsW w) + Z.of_N G = B + 3 + Z.of_N g)%Z /\
  forall l rr, X g l rr -[tm]->* cfgR l n (regP [] w) (tc tE *> [S0]^^(N.to_nat G) *> rr).
Proof.
  intros (_ & R) g Hg. destruct (R g Hg) as (x & n & G & Rx & GG & C0 & R0).
  destruct (raw_register.letters _ _ _ _ _ _ Rx ltac:(lia)) as ([|? ?] & w & c & j & LH & Hw & C & (_ & L & _ & EV) & Run & Cost); [|discriminate LH].
  unfold register_head.Eh in EV. cbn [register_head.hv] in EV. rewrite Z.mul_0_l in EV. unfold register_cells.cl in Cost. cbn [register_state.isV register_head.rin register_head.tin register_state.kT tlen tc length] in Cost.
  rewrite (register_head.rl_regP [] w eq_refl), L in Cost. cbn [register_head.hc] in Cost. exists w, (j + n)%nat, (G - N.of_nat c). do 5 (split; [first [assumption|lia]|]).
  intros l rr. rewrite N2Nat.inj_sub, Nat2N.id. exact (evstep_trans _ _ _ _ (R0 l rr) (Run l n rr)).
Qed.
(* What a register of PE letters reads besides its value, to its overflow: the constant of its size. *)
Definition spill (PE : nat) : Z := (Tthr PE + 6)%Z.
(* A register that finds room for its whole life overflows. The other f blanks stay behind the overflow. *)
Lemma leaves_ovf PE V B X (g : N) f : leaves PE V B X -> Z.of_N g = (V + spill PE + Z.of_nat f)%Z ->
  exists k, (5 + Z.of_nat k = V + 2 * Z.of_nat PE + B + 12)%Z /\
    forall l K rr, X g (ls l K) rr -[tm]->+ sweep_round.CHr l K (repeat Tp (S (3 + k))) (WOv PE *> [S0]^^f *> rr).
Proof.
  intros (Low & R) Room. unfold spill in Room. assert (K1 : (0 <= k1 PE)%Z) by (unfold k1; rewrite word_top.kapZ_eq; lia). unfold Tthr in Room.
  destruct (R g ltac:(lia)) as (x & n & G & Rx & GG & C & Run).
  destruct (raw_register.life_ends _ _ _ _ _ f Rx ltac:(lia) ltac:(unfold Tthr; lia)) as (y & Y & End). cbn [register_cells.tofs] in Y.
  exists (n + y - 3)%nat. split; [lia|]. intros l K rr. eapply evstep_progress_trans; [apply Run|]. eapply progress_trans; [exact (End (ls l K) n rr)|].
  replace (3 + (n + y - 3))%nat with (n + y)%nat by lia. unfold WOv. rewrite Str_app_assoc, <- rs_flat. exact (tape_walk.ovf_pp_wipe l K _ _ ([S0]^^f *> rr)).
Qed.
