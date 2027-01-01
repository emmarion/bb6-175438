(* A REGISTER AND ONE MARKER, then the register is used up. This is the step of the round trips at the left end of a level.
   A register of size P takes a marker (visit_landing.contact), has one letter more, uses up that size in the blanks behind the marker, and is fresh again with
   size P. It leaves its token on its left. Token and rest follow from its price, its old token and the gap, whatever its word is. *)
From L3 Require digit_pass fall_early_word register_marker_climb.
From L3 Require start_train_cross size_costs tape_walk register_climb price_register sweep_round.
From L3 Require Import row_visit.
From L3 Require Import row_gaps visit_landing word_value word_cell_count contact_word.
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.

Import machine_rules sweep_tape sweep_round register_round digit_pass register_jump tape_walk word_block register_climb price_register size_costs
 register_head register_state register_cells raw_register row_gaps row_visit.
Local Open Scope Z_scope.
(* The register takes the marker and uses up the size that it has gained: it is fresh again at its old size, with the price that the rest of the gap tells. *)
Theorem one_marker {M Y X C} (H : N) : let P := S M in let d := if Z.odd Y then 24 else 0 in let Y1 := 4 * Y + d + 6 * LN_ P - Z.of_N H in
  fits P Y (Z.of_N H) -> stands M Y X C -> Y1 <= AP P + 2 ->
  forall l R, C l (trailR [H] R) -[tm]->* freshReg P Y1 (ls l [2; Z.to_nat (X + 3 * Y + d)]%nat) R.
Proof.
  intros P d Y1 F B R0 l R. destruct (contact H F B) as (C' & W & Run). fold d P in W.
  exact (evstep_trans _ _ _ _ (Run l R) (stands_fresh (P := P) (y := 4 * Y - 2 + d - Z.of_N H) Y1 ltac:(unfold P; lia) ltac:(unfold Y1, LN_; ring) R0 W l R)).
Qed.
(* An even price with 6 P + 16 to spare needs no more than the room for the life that follows. *)
Theorem even_marker {M Y X C} (H : nat) : let P := S M in let Y1 := 4 * Y + 6 * LN_ P - Z.of_nat H in 6 * Z.of_nat P + 16 <= Y -> Z.even Y = true ->
  Y1 <= AP P + 2 -> stands M Y X C -> forall l R, C l (trailR [N.of_nat H] R) -[tm]->* freshReg P Y1 (ls l [2; Z.to_nat (X + 3 * Y)]%nat) R.
Proof.
  intros P Y1 He Ev Hh B. pose proof (size_costs.room_bounds P) as Q.
  assert (Od : Z.odd Y = false) by (rewrite <- Z.negb_even, Ev; reflexivity).
  pose proof (one_marker (N.of_nat H) (M := M) (Y := Y) (X := X) (C := C)) as O. cbv zeta in O. fold P in O.
  rewrite Od, !Z.add_0_r, nat_N_Z in O.
  refine (O _ B Hh). split; [lia|]. split; [unfold Y1 in *; lia|rewrite Od; discriminate].
Qed.
(* The row that a block of the stack puts in front of the next marker: the mark of a fresh register that has spent Y. *)
Definition mark P Y : N := Z.to_N (6 * LN_ P + 3 * Y).
(* The round trip: a fresh register does it. *)
Theorem comp1 P Y l (H : nat) r : let Y1 := 4 * Y + 6 * LN_ P - Z.of_nat H in (1 <= P)%nat -> 6 * Z.of_nat P + 16 <= Y -> Z.even Y = true ->
  Y <= AP P + 2 -> Y1 <= AP P + 2 ->
  freshReg P Y l (mk6 *> [S0]^^H *> r) -[tm]->* freshReg P Y1 (register_view.pushMark l (mark P Y)) r.
Proof.
  intros Y1 HP He Ev HG Hh. destruct P as [|M]; [lia|].
  pose proof (even_marker H He Ev Hh (fresh_stands M Y HG) l r) as O. cbn [trailR] in O. rewrite Nat2N.id in O.
  unfold register_view.pushMark. replace (2 + N.to_nat (mark (S M) Y))%nat with (Z.to_nat (6 * Z.of_N (LpN (S M)) + 2 + 3 * Y)); [exact O|].
  unfold mark, LN_. lia.
Qed.
(* A SIZE IS LOST. The price is below zero, so the register of size P = S p meets the marker at one of its P lowest words (low_word), below the price of a normal word.
   The longer word overflows soon (climb). Its first letter is then an A, because its value is near the top. The overflow leaves a block, and the letters
   behind the A are a word of size P, with any marks. The gap settles it, and it uses up its size. Only value and cells are counted: no word is read. *)
(* The words below index P take every negative value of the size, and the first one with a given value is reached by every word above it. *)
Lemma low_word P V : V mod 4 = 0 -> - Tthr P - 2 < V < 0 -> exists rho, (rho < P)%nat /\ Ew (blk P rho) = V /\ forall r, (r < rho)%nat -> Ew (blk P r) < V.
Proof.
  intros M [Lo Hi]. pose proof (register_climb.Lp_ge P) as LP.
  assert (Top : Ew (blk P (P - 1)) = - 4 \/ P = 0%nat).
  { destruct P as [|p]; [right; reflexivity|left]. rewrite (register_climb.blk_late (S p - 1) (S p)) by lia. replace (S p - (S p - 1) - 1)%nat with 0%nat by lia.
    change (blk 0 (Lp 0 - 1)) with (@nil ps). induction (S p - 1)%nat as [|j IH]; [reflexivity|]. cbn [repeat app Ew edg]. exact IH. }
  destruct P as [|p]; [change (Tthr 0) with 2 in Lo; lia|]. destruct Top as [Top|]; [|discriminate].
  assert (Lo0 : Ew (blk (S p) 0) <= V).
  { destruct (rnd_blk (S p) 0 ltac:(lia)) as [e R]. destruct (rnd_law _ _ _ _ R) as (_ & _ & C). destruct (ew_blk (S p) 0 ltac:(lia)) as [_ E]. destruct (Ew_mod4 (blk (S p) 0)) as [k K].
    change (predw (S p) 0) with (Lp (S p) - 1)%nat in C. unfold Tthr, k1 in Lo. rewrite word_top.kapZ_eq in Lo. unfold kapG in Lo. rewrite (top_blk 1) in Lo. cbn [b2n Nat.eqb] in C. clear - C E K Lo M. lia. }
  destruct (fall_early_word.first_word (S p) V M Lo0 (S p - 1) ltac:(lia)) as [(rho & A & B)|Low]; [exists rho; split; [lia|exact B]|].
  specialize (Low _ (Nat.le_refl _)). lia.
Qed.
(* Below zero the gap makes letters of the digits. This is the only place where a register is asked for its word. *)
Lemma stands_word {p y X C} : y < 0 -> stands p y X C -> forall l R, exists hb w (G : N) n, okG w /\ length w = S p /\ Ew w + bank hb (S p) - Z.of_N G + 2 = y /\
  y + Z.of_N G + Z.of_N (cellsW w) + Z.of_nat (hdd hb) + Z.of_nat n + 2 * Z.of_nat p + 8 = X /\
  C l R -[tm]->* cfgR l n (contact_word.reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> R).
Proof.
  intros Neg (x & G & n & R & Room & Cn & At) l R1. specialize (Room Neg). unfold priced in *.
  destruct (letters _ _ _ _ _ _ R Room) as ([|h [|? ?]] & W & c & j & LH & K & C0 & (NE & L & HH & E) & Run & Cost); try discriminate LH.
  cbn [hok] in HH. apply Nat.leb_le in HH. destruct (digit_hdd h HH) as (hb & ->). unfold Eh in E. rewrite L in E. cbn [hv] in E.
  pose proof (cl_offset K1 [hdd hb] W ltac:(destruct hb; reflexivity) NE) as CC. rewrite L in CC. cbn [tofs hc] in CC.
  exists hb, W, (G - N.of_nat c)%N, (j + n)%nat. split; [exact K|]. split; [exact L|]. unfold bank. split; [destruct hb; cbn [hdd] in E; lia|]. split; [clear - CC Cost Cn; lia|].
  rewrite At. replace (N.to_nat (G - N.of_nat c)) with (N.to_nat G - c)%nat by lia. exact (Run l n R1).
Qed.
Theorem lost_size {p Y X C} (H : nat) : let P := S p in let Y1 := 4 * Y + 6 * LN_ P - Z.of_nat H + 6 * LN_ p + 2 in
  (1 <= p)%nat -> 24 * Z.of_nat P + 24 <= p4 (S P) -> - Tthr P < Y < 0 -> Y mod 4 = 2 ->
  12 * Z.of_nat P + 20 <= Z.of_nat H -> Y1 <= AP p + 2 -> stands p Y X C ->
  forall l R, C l (trailR [N.of_nat H] R) -[tm]->+ freshReg p Y1 (register_view.pushMark (ls l [2; Z.to_nat X]%nat) (mark P Y)) R.
Proof.
  intros P Y1 Hp Big YR E4 HH Room St l R. destruct (stands_word (proj2 YR) St l (trailR [N.of_nat H] R)) as (hb1 & w0 & G1 & n & OK1 & L1 & Er & Ex & First).
  eapply evstep_progress_trans; [exact First|]. clear First St C. unfold freshReg. set (h := Z.to_nat (AP p + 2 - Y1)).
  set (e := - Tthr P - Y). assert (Eh : Z.of_nat h = 4 * e + (Z.of_nat H - 2 * p4 (S P)) + 4 * Tthr P + 2 + priceOf p 0).
  { pose proof (register_size.Lp_Z P). rewrite <- (Nat2N.id (Lp P)), <- LpN_eq, N_nat_Z in *. unfold h, Y1, e, priceOf, LN_ in *. lia. }
  unfold register_view.pushMark. replace (2 + N.to_nat (mark P Y))%nat with (Z.to_nat (2 * p4 (S P) - 3 * Tthr P - 3 * e)).
  2: { pose proof (register_size.Lp_Z P). pose proof (Tthr_range P). unfold mark, e, LN_. rewrite LpN_eq. lia. }
  destruct (low_word P (Y - 2) ltac:(lia) ltac:(lia)) as (rho & Bs & U & Low). replace (Y - 2) with (- Tthr P - e - 2) in U, Low by (unfold e; lia).
  replace Y with (- Tthr P - e) in Er, Ex by (unfold e; lia). assert (En : e < 0) by (unfold e; lia). clearbody h e. clear Room Y1 E4 YR Y.
  pose proof (register_climb.Lp_ge P) as LP. destruct (ew_blk P rho ltac:(lia)) as [K Iw]. pose proof (blk_len P rho) as Lw. fold P in L1, Er, Ex.
  (* the gap takes the register down to the word rho *)
  assert (Down : (0 < G1)%N \/ register_head.hv [hdd hb1] < register_head.hv [1%nat] \/ [hdd hb1] = [1%nat] /\ ix (blk P rho) <= ix w0).
  { destruct hb1; [right; left; reflexivity|]. destruct (N.eq_0_gt_0_cases G1) as [G0|]; [|left; assumption]. right. right. split; [reflexivity|].
    destruct (ix_ok w0 OK1) as [B0 E0]. rewrite L1 in E0. pose proof (ix3 (blk P rho)) as I. rewrite Lw in I. destruct (Z.le_gt_cases (ix (blk P rho)) (ix w0)) as [|Gt]; [assumption|].
    specialize (Low (Z.to_nat (ix w0)) ltac:(lia)). rewrite E0 in Low. cbn [bank] in Er. lia. }
  destruct (start_train_cross.jump_word false t1 [hdd hb1] [1%nat] w0 (blk P rho) G1 0 (or_intror eq_refl) ltac:(intros ->; discriminate L1) ltac:(destruct hb1; reflexivity) eq_refl eq_refl OK1 K ltac:(congruence)
    ltac:(unfold register_head.Eh; rewrite L1, Lw; destruct hb1; cbn [hdd register_head.hv bank] in *; lia) Down) as (d & Cd & J). clear Low Down.
  assert (Et : Z.to_nat X = (6 + (3 * S rho + (d + n)))%nat) by (destruct hb1; cbn [register_head.hc bank hdd] in *; lia).
  rewrite Et. clear Et Ex Er Cd OK1 L1 X. cbn [trailR]. rewrite Nat2N.id. revert R. intro r. specialize (J l n (mk6 *> [S0]^^H *> r)).
  set (w := blk P rho) in *. set (m := (d + n)%nat) in *. clearbody m. set (s := S rho) in *.
  pose proof (Tthr_range P) as C5.
  (* rho rounds and one more, then the overflow *)
  assert (Ov : cc rho (w ++ [pC]) = 0%nat /\ cyo (itw rho (w ++ [pC])) = true).
  { unfold w. rewrite (register_climb.blk_late rho P) by lia. rewrite <- app_assoc. cbn [app].
    match goal with |- context [pDp :: ?z] => destruct (register_climb.climb rho z) as [O (z' & Oz & Oc)] end. rewrite O, Oz. split; [reflexivity|exact Oc]. }
  destruct Ov as [O1 O2].
  destruct (runs_word rho (w ++ [pC]) false ltac:(intro N; apply app_eq_nil in N as [_ N]; discriminate N) ltac:(rewrite O1; exact (le_n 0))) as (c & Ec & _ & _ & Rounds).
  rewrite O1 in Ec. subst c. specialize (Rounds false t1 [1%nat] ltac:(repeat constructor) (or_intror eq_refl) ltac:(discriminate)).
  pose proof (digit_pass.bridge [1%nat] (itw rho (w ++ [pC])) t1 ltac:(repeat constructor) (or_intror eq_refl)) as Last.
  pose proof (readW_S rho (w ++ [pC])) as Ru. fold s in Ru.
  assert (Next : fst (rnd (itw rho (w ++ [pC]))) = (itw s (w ++ [pC]), true)) by (unfold s; rewrite itw_S; unfold rw, cyo in *; destruct (rnd (itw rho (w ++ [pC]))) as [[? ?] ?]; cbn [fst snd] in *; congruence).
  destruct (rnd (itw rho (w ++ [pC]))) as [W0 e0]. cbn [fst snd] in Next, Ru. subst W0. cbv beta iota in Last. set (W := itw s (w ++ [pC])) in *.
  pose proof (itw_law s (w ++ [pC])) as [VW CW]. fold W in VW, CW.
  assert (C1 : cc s (w ++ [pC]) = 1%nat) by (unfold s; rewrite cc_S, O1, O2; reflexivity). rewrite C1 in VW, CW.
  assert (LY : length (w ++ [pC]) = S P) by (rewrite length_app, Lw; apply Nat.add_1_r).
  assert (LW : length W = S P) by (unfold W; rewrite itw_length; exact LY).
  rewrite LY, Ew_app in VW. rewrite cellsW_app in CW. cbn [length Ew edg cellsW ccl] in VW, CW. change (p4 1) with 4 in VW.
  pose proof (readW_le s (w ++ [pC])) as Rd. set (u0 := readW s (w ++ [pC])) in *. pose proof (register_size.fourS (S P)) as Q4.
  clearbody W. destruct W as [|x w1]; [discriminate|]. cbn [length] in LW. injection LW as L1. pose proof (Ew_ub w1) as Ub. rewrite L1 in Ub.
  cbn [Ew cellsW] in VW, CW. rewrite L1 in VW.
  assert (x = pA) as -> by (destruct x; [reflexivity|exfalso; cbn [edg] in VW; clear - VW Rd Ub U C5 Big Bs Q4 En; lia..]).
  cbn [edg ccl] in VW, CW.
  (* the block is shed, and one round of the letters behind the A *)
  pose proof (digit_pass.bridge [0%nat] w1 t1 ltac:(repeat constructor) (or_intror eq_refl)) as Rn. destruct (rnd w1) as [[w2 c2] e2] eqn:E2. destruct (rnd_law _ _ _ _ E2) as (L2 & V2 & C2). rewrite L1 in L2, V2.
  set (r2 := if e2 then 4%nat else 0%nat) in *. assert (R4 : Z.of_nat r2 = 4 * b2z e2) by (unfold r2; destruct e2; reflexivity).
  assert (AL : (addLast c2 [2; 0] = [2; hdd (negb c2)])%nat) by (destruct c2; reflexivity). change (2 :: [0])%nat with [2;0]%nat in Rn. rewrite AL in Rn.
  (* these letters stand in the rest of the gap *)
  set (G2 := (H - u0 - r2)%nat). assert (EH : H = (u0 + (r2 + G2))%nat /\ (8 * P + 4 <= G2)%nat) by (unfold G2; clear - Rd HH R4 Bs; destruct e2; cbn [b2z] in *; lia). destruct EH as [EH RG]. clearbody G2.
  set (X := Z.to_nat (2 * p4 (S P) - 3 * Tthr P - 3 * e)). set (l1 := ls l [2; 6 + (3 * s + m)]%nat). set (d2 := hdd (negb c2)).
  pose proof (eq_refl : P = S p) as Ep. rewrite priceOf_sub in *.
  assert (V : Ew w2 + bank (negb c2) P - Z.of_nat G2 + 2 = priceOf p 0 - Z.of_nat h) by (clear - Eh EH V2 VW U R4 Q4; destruct c2; cbn [negb bank b2z] in *; lia).
  assert (NE : w2 <> []) by (intros ->; discriminate L2).
  assert (Lt : Letters (K1, [d2], P, priceOf p 0 - Z.of_nat h - 2 - p4 (S P)) w2 (N.of_nat G2)).
  { split; [exact NE|]. split; [exact L2|]. split; [unfold d2; destruct c2; reflexivity|]. unfold register_head.Eh. rewrite L2. clear - V. unfold d2. destruct c2; cbn [negb hdd bank hv] in *; lia. }
  destruct (of_word _ _ _ _ _ _ Lt) as (x & Rx & At & Cx).
  { unfold whole. cbn [length]. clear - V V2 VW Rd U C5 Big Bs Q4 En. destruct c2, e2; cbn [negb bank b2z] in *; lia. }
  pose proof (cl_offset K1 [d2] w2 ltac:(unfold d2; destruct c2; reflexivity) NE) as CC. rewrite L2 in CC. cbn [tofs hc] in CC.
  assert (St : stands p (priceOf p 0 - Z.of_nat h) (Z.of_nat X) (fun l R => cfgS (priced K1 P (priceOf p 0 - Z.of_nat h)) x l 2 ([S0]^^(N.to_nat (N.of_nat G2)) *> R))).
  { exists x, (N.of_nat G2), 2%nat. split; [exact (conj eq_refl (proj2 Rx))|]. split; [intros _; fold P; clear - RG; lia|]. split; [|reflexivity].
    change (clS _ x) with (clS (K1, [d2], P, priceOf p 0 - Z.of_nat h - 2 - p4 (S P)) x). rewrite Cx. unfold X.
    clear - CC V V2 VW CW C2 U Iw Q4 C5 Big En. unfold d2 in *. destruct C2 as [(-> & _ & C2)|(-> & _ & C2)]; destruct c2; cbn [negb hdd bank b2z b2n] in *; lia. }
  eapply evstep_progress_trans; [exact J|]. change (rin false [1%nat] w) with (enc (2 :: [1] ++ dg w ++ [0])%nat). change (tc (tin false t1 w)) with (tc t1). change (N.to_nat 0) with 0%nat.
  rewrite register_climb.t1_g0_pair, EH, zeros_add.
  rewrite Ru, zeros_add. eapply evstep_progress_trans; [exact (Rounds l m _)|]. eapply progress_trans; [exact (roundT_sound _ _ _ _ _ l _ _ Last)|].
  replace (3 + (3 * rho + m))%nat with (3 * s + m)%nat by (unfold s; lia). eapply progress_trans; [exact (roundT_sound _ _ _ _ _ l _ _ (register_climb.round_22 _ t1))|].
  rewrite zeros_add. change (enc (1 :: 0 :: dg (pA :: w1) ++ [0])%nat) with (T1 :: T0 :: T1 :: T0 :: enc (dg w1 ++ [0]%nat)).
  eapply progress_evstep_trans; [exact (shedT_sound l _ (0%nat :: dg w1 ++ [0]%nat) _ t1 t1 r2 _ Rn)|].
  replace (3 + (3 + (3 * s + m)))%nat with (6 + (3 * s + m))%nat by reflexivity.
  pose proof (stands_fresh (y := priceOf p 0 - Z.of_nat h) (AP p + 2 - Z.of_nat h) Hp ltac:(unfold priceOf; ring) ltac:(clear; lia) St l1 r) as Q. cbv beta in Q. change (cfgS _ x) with (cfgS (K1, [d2], P, priceOf p 0 - Z.of_nat h - 2 - p4 (S P)) x) in Q.
  rewrite At, !Nat2Z.id, Nat2N.id in Q. unfold freshReg in Q. replace (AP p + 2 - (AP p + 2 - Z.of_nat h)) with (Z.of_nat h) in Q by ring. rewrite Nat2Z.id in Q. exact Q.
Qed.
Lemma Lp_wide p : (3 <= p)%nat -> (64 * p <= Lp p + 107)%nat.
Proof. destruct p as [|[|[|k]]]; try lia. intros _. pose proof (register_climb.Lp_ge k). change (Lp (S (S (S k)))) with (4 * (4 * (4 * Lp k + 1) + 1) + 1)%nat. lia. Qed.
