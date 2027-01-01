(* How a register goes on in its gap to a later word (jump_word). The rule serves both endings, tE and t1 or the low digit of the last letter,
   and any of the three heads. The evaluated start (start_train_move) and the general fall (fall_train) use it. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List ZArith Lia.
From L3 Require sweep_round.
From L3 Require Import word_value register_head register_size.
From L3 Require register_jump word_block.
Import machine_rules sweep_round register_round register_jump word_block.
Local Open Scope N_scope.
Definition tail (T : tailT) : Prop := T = tE \/ T = t1.
(* A word of the register that lies k rounds on is the word after k rounds. *)
Lemma itw_to w X (c k : nat) : okG w -> okG X -> length X = length w -> (Z.of_nat k = ix w - ix X + Z.of_nat c * Z.of_nat (Lp (length w)))%Z ->
  itw k w = X /\ cc k w = c.
Proof.
  intros Kw KX L K. destruct (ix_ok _ (okG_itw k _ Kw)) as [B E]. destruct (ix_ok _ KX) as [BX EX]. pose proof (ix_itw k w) as I.
  rewrite itw_length in B, E. rewrite L in BX, EX.
  assert (C : cc k w = c).
  { set (l := Z.of_nat (Lp (length w))) in *. assert (D : (- l < (Z.of_nat (cc k w) - Z.of_nat c) * l < l)%Z) by lia.
    clear - D. assert (-1 < Z.of_nat (cc k w) - Z.of_nat c < 1)%Z by (split; [apply (Z.mul_lt_mono_pos_r l)|apply (Z.mul_lt_mono_pos_r l)]; lia). lia. }
  split; [|exact C]. rewrite <- E, <- EX, I, C. do 2 f_equal. lia.
Qed.
(* A register goes on in its gap to a later word. Its value less the gap stays the same, and so do the cells. *)
Theorem jump_word v T Hd Hd' w X (G G' : N) : inOK v T w -> w <> [] -> hok Hd = true -> hok Hd' = true -> length Hd' = length Hd -> okG w -> okG X -> length X = length w ->
  (Eh Hd' X - Z.of_N G' = Eh Hd w - Z.of_N G)%Z ->
  G' < G \/ (hv Hd < hv Hd')%Z \/ Hd = Hd' /\ (ix X <= ix w)%Z ->
  exists d, N.of_nat (d + hc Hd') + cellsW X + G' = cellsW w + N.of_nat (hc Hd) + G /\
  forall l n r, cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^(N.to_nat G) *> r) -[tm]->*
    cfgR l (d + n) (rin v Hd' X) (tc (tin v T X) *> [S0]^^(N.to_nat G') *> r).
Proof.
  intros HI NE O O' Par Kw KX L E Down. unfold Eh in E. rewrite L in E. pose proof (proj1 (ix_ok _ Kw)) as Bw. pose proof (proj1 (ix_ok _ KX)) as BX. rewrite L in BX.
  pose proof (ix3 w) as Iw. pose proof (ix3 X) as IX. rewrite L in IX.
  pose proof (Lp_Z (length w)) as Q.
  (* Backwards there is no way: the run would only lower the value. *)
  assert (Back : forall c : nat, (0 <= ix X - ix w + Z.of_nat c * Z.of_nat (Lp (length w)))%Z -> (Ew w <= Ew X + Z.of_nat c * p4 (S (length w)))%Z).
  { intros c K. destruct (itw_to X w c (Z.to_nat (ix X - ix w + Z.of_nat c * Z.of_nat (Lp (length w)))) KX Kw ltac:(congruence) ltac:(rewrite L; lia)) as [J C].
    pose proof (proj1 (itw_law (Z.to_nat (ix X - ix w + Z.of_nat c * Z.of_nat (Lp (length w)))) X)) as V. rewrite J, C, L in V. lia. }
  assert (H : exists c, Hd' = hdc (Nat.leb 1 c) Hd /\ (c <= 1)%nat /\ hv Hd' = (hv Hd + Z.of_nat c)%Z /\ hc Hd' = (hc Hd + c)%nat /\ (c = 1%nat -> Hd = [0%nat]) /\ (c = 0%nat -> (ix X <= ix w)%Z)).
  { assert (Lo : Hd = Hd' -> (ix X <= ix w)%Z).
    { intros <-. destruct Down as [D|[D|[_ D]]]; [|lia|exact D]. destruct (Z.le_gt_cases (ix X) (ix w)) as [A|A]; [exact A|specialize (Back 0%nat ltac:(lia)); lia]. }
    destruct (hok_cases Hd O) as [->|[->| ->]], (hok_cases Hd' O') as [->|[->| ->]]; try discriminate Par; cbn [hv] in *;
      try (exists 0%nat; repeat split; first [lia|exact (fun _ => Lo eq_refl)]); [exists 1%nat; repeat split; lia|].
    exfalso. specialize (Back 1%nat ltac:(lia)). destruct Down as [D|[D|[D _]]]; [lia|lia|discriminate]. }
  destruct H as (c & -> & C1 & Hv & Hh & Hc & H0). set (k := Z.to_nat (ix w - ix X + Z.of_nat c * Z.of_nat (Lp (length w)))).
  assert (K : (Z.of_nat k = ix w - ix X + Z.of_nat c * Z.of_nat (Lp (length w)))%Z).
  { unfold k. rewrite Z2Nat.id; [reflexivity|]. destruct c as [|[|c]]; [|lia|lia]. specialize (H0 eq_refl). lia. }
  clearbody k. destruct (itw_to w X c k Kw KX L K) as [J C].
  destruct (runs_word k w (Nat.leb 1 c) NE ltac:(rewrite C; destruct c as [|[|c]]; cbn; lia)) as (b & Hb & _ & V & R). rewrite J, C in *. subst b.
  assert (B : b2z (Nat.leb 1 c) = Z.of_nat c) by (destruct c as [|[|c]]; [reflexivity|reflexivity|lia]). rewrite ?B in V.
  exists (3 * k)%nat. split; [lia|]. intros l n r. replace (N.to_nat G) with (readW k w + N.to_nat G')%nat by lia. rewrite zeros_add.
  apply R; [exact (hok_le _ O)|exact HI|]. destruct c as [|c]; [discriminate|]. intros _. apply Hc. lia.
Qed.
