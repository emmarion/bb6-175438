(* A register as the digits that stand on the tape, with its value and its length. No digit is repaired between two contacts. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require register_cells.
From L3 Require Import digit_repair fall_free.
Import ListNotations.
Import sweep_tape machine_rules sweep_round register_round register_jump digit_pass digit_sum word_block register_head register_state register_cells
 digit_repair word_value.
Local Open Scope nat_scope.
Notation "'pow' n" := (2 ^ Z.of_nat n)%Z (at level 10).
(* A register is a string of raw digits, for the kind KV without its last digit 0 and with the digit before it on the tape. val : its value. *)
Definition reg := (list nat * nat)%type.
Definition dig k (x : reg) := bodyD (isV k) (fst x) (snd x).
Definition val k x := (2 * fs (dig k x))%Z.
Definition cfgD k (x : reg) l n r := cfgR l n (enc (2 :: fst x)) (tc (tipD (isV k) (kT k) (snd x)) *> r).
Definition Raw k n x := snd x <= 2 /\ length (dig k x) = n /\ Inv (dig k x).
(* A run of the machine; with p it makes at least one step. *)
Definition moves (p : bool) c c' := if p then c -[tm]->+ c' else c -[tm]->* c'.
Lemma moves_any p c c' : moves p c c' -> c -[tm]->* c'.
Proof. destruct p; [apply progress_evstep|exact (fun H => H)]. Qed.
Definition Go p k x (obj : side -> side) k' x' (beh : side -> side) := exists j, forall l n r, moves p (cfgD k x l n (obj r))
  (cfgD k' x' l (3 * j + n) (beh r)).
Lemma go_trans p k x A k1 x1 B k2 x2 C : Go p k x A k1 x1 B -> Go true k1 x1 B k2 x2 C -> Go true k x A k2 x2 C.
Proof. intros [i R] [j S]. exists (j + i). intros l n r. eapply evstep_progress_trans; [exact (moves_any p _ _ (R l n r))|].
replace (3 * (j + i) + n) with (3 * j + (3 * i + n)) by lia. apply S. Qed.
(* Passes that read c blanks. *)
Lemma passes_go k n x c j D : Raw k n x -> pass_to j c (dig k x) D -> exists y, dig k y = D /\ snd y <= 2 /\
  forall r0, Go false k x (fun r => [S0]^^c *> r0 r) k y r0.
Proof.
  intros (H & _) P. destruct x as [B lo].
  destruct (passes_run (isV k) (kT k) [] (Forall_nil _) _ _ _ _ P ltac:(right; destruct k; auto) B lo H eq_refl) as (B' & lo' & -> & H' & R).
  exists (B', lo'). split; [reflexivity|]. split; [exact H'|]. intro r0. exists j. intros. apply R.
Qed.
(* The stack behind the turns that read nothing. Its first digit is the low bit of the value. *)
Definition Stack n V K := AK K /\ (2 * fst (st K) = V /\ 2 * snd (st K) = 2 * pow n - 2 - V /\ 0 <= fst (st K) /\ 0 <= snd (st K))%Z /\ length K = n /\
  match K with [] => False | f :: _ => (V mod 4 = 2 * Z.of_nat f)%Z end.
Lemma to_stack n D : Inv D -> length D = S n -> exists j D' K, pass_to j 0 D D' /\ dsc [] D' = DEnd K /\ Stack (S n) (2 * fs D) K.
Proof.
  intros H L. destruct (sums D H) as (P0 & P & S). rewrite L in S.
  destruct (to_end D H ltac:(intros ->; discriminate L)) as (j & D' & K & R & E & A & F & LK & _). exists j, D', K.
  split; [exact R|]. split; [exact E|]. unfold fs. rewrite <- F in *.
  split; [exact A|]. split; [lia|]. split; [lia|]. destruct K as [|f K]; [rewrite L in LK; discriminate LK|].
  pose proof (end_bit [] D' f K ltac:(intros ->; discriminate E) E). cbn [st]. unfold step. cbn [fst]. lia.
Qed.
(* From a value V the register reads any c <= V blanks with 4 | V - c. *)
Lemma eats n m : forall c D, c <= m -> Inv D -> length D = S n -> (Z.of_nat c <= 2 * fs D)%Z -> ((2 * fs D - Z.of_nat c) mod 4 = 0)%Z ->
  exists j D', pass_to j c D D' /\ Inv D' /\ length D' = S n /\ (2 * fs D' = 2 * fs D - Z.of_nat c)%Z.
Proof.
  induction m as [|m IH]; intros c D Hc I L C M; [exists 0, D; replace c with 0 by lia; repeat (split; [first [constructor|assumption]|]); lia|].
  destruct (Nat.eq_dec c 0) as [->|NZ]; [exists 0, D; repeat (split; [first [constructor|assumption]|]); lia|].
  destruct (next_read D I ltac:(intros ->; discriminate L)) as [(Z0 & _)|(j & a & D1 & R & A & Ma & I1 & L1 & V1 & _)]; [lia|].
  destruct (IH (c - a) D1 ltac:(lia) I1 ltac:(lia) ltac:(lia) ltac:(rewrite V1; replace (_ - _ - _)%Z with (2 * fs D - Z.of_nat c)%Z by lia; exact M)) as (i & D2 & R2 & I2 & L2 & V2).
  exists (j + i), D2. split; [|split; [exact I2|split; [exact L2|lia]]]. replace c with (a + (c - a)) by lia. exact (pass_trans _ _ _ _ R _ _ _ R2).
Qed.
(* A CONTACT is one step of the machine at the end of the stack K, which leaves the register aft K. *)
Theorem touches k k' n n' obj beh (aft : list nat -> reg) (P : Z -> Prop) V x :
  (forall y K l m r, Stack (S n) V K -> snd y <= 2 -> dsc [] (dig k y) = DEnd K -> cfgD k y l m (obj r) -[tm]->+ cfgD k' (aft K) l (3 + m) (beh r)) ->
  Raw k (S n) x -> val k x = V -> (forall K, Stack (S n) V K -> Raw k' n' (aft K) /\ P (val k' (aft K))) ->
  exists x', Raw k' n' x' /\ P (val k' x') /\ Go true k x obj k' x' beh.
Proof.
  intros T H <- F. pose proof H as (_ & L & I). destruct (to_stack n _ I L) as (j & D & K & R & E & S).
  destruct (F K S) as [R' HP]. destruct (passes_go k _ x 0 j D H R) as (y & <- & Hy & G).
  exists (aft K). split; [exact R'|]. split; [exact HP|]. apply (go_trans false k x obj k y obj _ _ _ (G obj)). exists 1. intros. apply T; assumption.
Qed.
(* The digits F behind the stack K *)
Lemma stack_sums K F : AK K /\ AD (st K) F -> Inv (rev K ++ F) /\ fs (rev K ++ F) = fst (stD (st K) F).
Proof. intro H. destruct (J_unzip K F H) as [I V]. split; [exact I|]. unfold fs. rewrite V. reflexivity. Qed.
Ltac halves := repeat match goal with
  | |- context[hf ?d] => lazymatch goal with _ : (2 * hf d <= _ <= _)%Z |- _ => fail | _ => pose proof (hf_spec d) end
  | _ : context[hf ?d] |- _ => lazymatch goal with _ : (2 * hf d <= _ <= _)%Z |- _ => fail | _ => pose proof (hf_spec d) end end.
(* The sums of written digits as numbers; crunch : conditions on digits and their sums, by linear arithmetic *)
Ltac totals := cbn [st stD AK AD] in *; unfold step in *; cbn [fst snd Z.of_nat Pos.of_succ_nat Pos.succ] in *;
  change (hf 0) with 0%Z in *; change (hf 1) with 0%Z in *; change (hf 2) with 1%Z in *.
Ltac crunch := totals; halves; repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; first [assumption|lia].
(* THE STATE: of the head digits only their number counts. *)
Definition whole (Hd : list nat) q (I : Z) : Z := (I + Z.of_nat (length Hd) * p4 (S q))%Z.
Definition Rep (s : sst) x (G : N) := let '(k, Hd, q, Iv) := s in
  hok Hd = true /\ 1 <= q /\ (whole Hd q (Iv + Z.of_N G) mod 4 = 0)%Z /\ Raw k (2 * q + 1 + length Hd) x /\ val k x = whole Hd q (Iv + Z.of_N G).
Definition kindS (s : sst) := let '(k, _, _, _) := s in k.
Definition cfgS (s : sst) := cfgD (kindS s).
Definition clS (s : sst) (x : reg) := rl (enc (2 :: fst x)) + tlen (tipD (isV (kindS s)) (kT (kindS s)) (snd x)).
(* The cells of a run, for a register in any form *)
Lemma conserve n X T (A : list sym) n' Y T' (B : list sym) : (forall l r, cfgR l n X (tc T *> A *> r) -[tm]->* cfgR l n' Y (tc T' *> B *> r)) ->
  n' + (rl Y + tlen T') + length B = n + (rl X + tlen T) + length A.
Proof.
  intro H. pose proof (conserve_R n X (tc T ++ A) n' Y (tc T' ++ B) ltac:(intros l r; rewrite !Str_app_assoc; apply H)) as C.
  rewrite !length_app in C. unfold tlen. change Sym with sym in *. lia.
Qed.
(* THE COUNT OF A RUN. A run makes no cells: if it turns the word obj of A cells into beh of B cells, the cells of register, gap and word keep their sum. *)
Theorem run_cells s x G obj A s' x' G' beh B n n' : isWord obj A -> isWord beh B ->
  (forall l r, cfgS s x l n ([S0]^^G *> obj r) -[tm]->* cfgS s' x' l n' ([S0]^^G' *> beh r)) -> n' + clS s' x' + G' + B = n + clS s x + G + A.
Proof.
  intros (w & E & <-) (v & F & <-) H. pose proof (conserve n _ _ ([S0]^^G ++ w) n' _ _ ([S0]^^G' ++ v)
    (fun l r => ltac:(rewrite !Str_app_assoc, <- E, <- F; exact (H l r)))) as C.
  rewrite !length_app, !tape_width.len_p1 in C. unfold clS. lia.
Qed.
(* The length 2q + 1 + h of a register as a power of two *)
Lemma pow_dig q h : h <= 1 -> (pow (2 * q + 1 + h) = 2 * (Z.of_nat h + 1) * p4 q)%Z.
Proof.
  intro H. rewrite p4_eq, !Nat2Z.inj_add, !Z.pow_add_r, Nat2Z.inj_mul, Z.pow_mul_r by lia. destruct h as [|[|h]]; [| |lia];
    change (2 ^ Z.of_nat 2)%Z with 4%Z; change (2 ^ Z.of_nat 1)%Z with 2%Z; change (2 ^ Z.of_nat 0)%Z with 1%Z; lia.
Qed.
(* A word of letters is a string of digits. *)
Theorem of_word k Hd q I W G : Letters (k, Hd, q, I) W G -> (0 <= whole Hd q (I + Z.of_N G))%Z ->
  exists x, Rep (k, Hd, q, I) x G /\ (forall l n r, cfgS (k, Hd, q, I) x l n r = cfgK k Hd W l n r) /\ clS (k, Hd, q, I) x = cl k Hd W.
Proof.
  intros (NE & L & HH & E) P.
  pose proof (head_string Hd W HH ltac:(unfold whole, Eh in *; rewrite L,<- ?fourS in *; lia)) as I1.
  pose proof (head_sums Hd W HH) as V. fold (fs (Hd ++ dg W ++ [0])) in V.
  assert (Q : 1 <= q) by (destruct W; [contradiction|cbn in L; lia]).
  assert (F : exists x, dig k x = Hd ++ dg W ++ [0] /\ snd x <= 2 /\ enc (2 :: fst x) = rin (isV k) Hd W /\ tipD (isV k) (kT k) (snd x) = tin (isV k) (kT k) W).
  { unfold dig. destruct (isV k); cbn [bodyD tipD rin tin].
    - destruct (regV_form W NE) as (B & lo & EB & Hl & ER & ET). exists (Hd ++ B, lo). cbn [fst snd]. rewrite EB, <- app_assoc. auto.
    - exists (Hd ++ dg W ++ [0], 0). cbn [fst snd]. auto. }
  destruct F as (x & D & Hl & A & B). exists x. unfold Rep, Raw, val, cfgS, clS, cfgD, kindS, cfgK, cl. rewrite D, A, B.
  unfold Eh in E. rewrite L in E. rewrite L,<- !fourS in V. destruct (word_value.Ew_mod4 W) as [m M].
  unfold whole. rewrite fourS in *. rewrite !length_app, word_cell_count.dg_len', L. cbn [length].
  split; [|auto]. split; [exact HH|]. split; [exact Q|]. split; [|split; [split; [exact Hl|split; [lia|exact I1]]|]]; nia.
Qed.
Corollary of_letters k Hd q I W G : Letters (k, Hd, q, I) W G -> (0 <= Ew W)%Z ->
  exists x, Rep (k, Hd, q, I) x G /\ (forall l n r, cfgS (k, Hd, q, I) x l n r = cfgK k Hd W l n r) /\ clS (k, Hd, q, I) x = cl k Hd W.
Proof.
  intros L P. apply (of_word _ _ _ _ _ _ L). destruct L as (_ & L & HH & E). unfold whole, Eh in *. rewrite L in E. pose proof (four_pos (S q)).
  destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn [hv length] in *; lia.
Qed.
(* THE WAY BACK. In front of a wide gap the digits become letters again, at a price linear in q.
   The head digit is whatever the digits give: nothing at the end of a register depends on it. *)
Theorem letters k Hd q I x G : Rep (k, Hd, q, I) x G -> (8 * Z.of_nat q + 4 <= Z.of_N G)%Z ->
  exists Hd' W c j, length Hd' = length Hd /\ okG W /\ c <= 8 * q + 4 /\ Letters (k, Hd', q, I) W (G - N.of_nat c) /\
    (forall l n r, cfgS (k, Hd, q, I) x l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd' W l (j + n) ([S0]^^(N.to_nat G - c) *> r)) /\
    j + cl k Hd' W + (N.to_nat G - c) = clS (k, Hd, q, I) x + N.to_nat G.
Proof.
  intros (HH & Q & M & (Hl & L & HI) & HV) HG. assert (EH : length Hd <= 1) by (destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn; lia). destruct x as [B lo].
  destruct (finish (isV k) (kT k) [] B lo q (length Hd) ltac:(destruct k; auto) Hl eq_refl EH Q HI L) as (Hd' & W & i & c & O1 & O2 & _ & O3 & O4 & O5 & O6 & Run).
  assert (Go : forall l n r, cfgS (k, Hd, q, I) (B, lo) l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd' W l (3 * i + n) ([S0]^^(N.to_nat G - c) *> r)).
  { intros. replace (N.to_nat G) with (c + (N.to_nat G - c)) at 1 by lia. rewrite zeros_add. apply Run. }
  exists Hd', W, c, (3 * i). split; [cbn [length] in O2; lia|]. split; [exact O3|]. split; [lia|]. split; [|split; [exact Go|]].
  - split; [intros ->; cbn in O4; lia|]. split; [exact O4|]. split; [exact O1|]. unfold val, whole, dig in HV. cbn [fst snd] in HV.
    rewrite fourS in HV. rewrite fourS in O5. cbn [hv] in O5. lia.
  - pose proof (conserve _ _ _ ([S0]^^(N.to_nat G)) _ _ _ ([S0]^^(N.to_nat G - c)) (fun l r => Go l 0 r)) as C.
    rewrite !tape_width.len_p1 in C. unfold clS, cl. cbn [kindS] in *. lia.
Qed.
(* So the register goes on to any word W of its size and value, if the gap G' behind W leaves it room for the letters. *)
Theorem reaches_word k Hd Hd' q I x G W G' : Rep (k, Hd, q, I) x G -> okG W -> length Hd' = length Hd -> Letters (k, Hd', q, I) W G' -> (G' + N.of_nat (8 * q + 4) < G)%N ->
  exists j, j + cl k Hd' W + N.to_nat G' = clS (k, Hd, q, I) x + N.to_nat G /\
  forall l n r, cfgS (k, Hd, q, I) x l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd' W l (j + n) ([S0]^^(N.to_nat G') *> r).
Proof.
  intros R K LH (_ & L & H & E) B. destruct (letters _ _ _ _ _ _ R ltac:(lia)) as (Hd1 & W1 & c & i & L1 & K1 & C & (NE & LW & H1 & E1) & Run & _).
  destruct (start_train_cross.jump_word (isV k) (kT k) Hd1 Hd' W1 W (G - N.of_nat c) G') as (d & _ & Jump);
    [destruct k; [left; reflexivity|right; reflexivity|exact NE]|exact NE|exact H1|exact H|congruence|exact K1|exact K|congruence|lia|left; lia|].
  assert (Go : forall l n r, cfgS (k, Hd, q, I) x l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd' W l (d + i + n) ([S0]^^(N.to_nat G') *> r)).
  { intros l n r. eapply evstep_trans; [exact (Run l n r)|]. replace (N.to_nat G - c) with (N.to_nat (G - N.of_nat c)) by lia. rewrite <- Nat.add_assoc. exact (Jump l (i + n) r). }
  exists (d + i). split; [|exact Go].
  pose proof (conserve _ _ _ ([S0]^^(N.to_nat G)) _ _ _ ([S0]^^(N.to_nat G')) (fun l r => Go l 0 r)) as Cn. rewrite !tape_width.len_p1 in Cn. unfold clS, cl. cbn [kindS] in *. lia.
Qed.
(* THE LIFE TO THE END. A register without a head digit overflows when its gap holds its value and the constant of its size. Nothing else of it is asked. *)
Definition overW k q := regD (ending (isV k) (kT k)) [3] (child_collision.child_collision_stack.WP q).
Theorem life_ends k q I x G g : Rep (k, [], q, I) x G -> (8 * Z.of_nat q + 4 <= Z.of_N G)%Z -> (I + word_cell_count.Tthr q + 2 + Z.of_nat g = 0)%Z ->
  exists y, (Z.of_nat y = Z.of_nat (clS (k, [], q, I) x + N.to_nat G) + I - 4 * Z.of_nat q + tofs k - 2)%Z /\
  forall l n r, cfgS (k, [], q, I) x l n ([S0]^^(N.to_nat G) *> r) -[tm]->+ cfgR l (n + y) (enc (fst (overW k q))) (tc (snd (overW k q)) *> [S0]^^g *> r).
Proof.
  intros R L Room. pose proof (proj1 (proj2 R)) as Q. destruct (letters k [] q I x G R L) as ([|? ?] & W & c & j & LH & OK & C & (NE & LW & _ & E) & Run & Cost); [|discriminate LH].
  unfold Eh in E. cbn [hv] in E. pose proof (cl_offset k [] W eq_refl NE) as CW. rewrite LW in CW. cbn [hc] in CW.
  destruct (ew_blk q (Lp q - 1) ltac:(pose proof (Lp_pos q); lia)) as [_ U]. pose proof (Lp_Z q) as P4. pose proof (Lp_pos q) as P1.
  assert (TU : word_cell_count.Tthr q = (2 * Z.of_nat q + 2 + Z.of_N (cellsW (blk q (Lp q - 1))))%Z) by (unfold word_cell_count.Tthr, word_cell_count.k1; rewrite word_top.kapZ_eq; unfold kapG; rewrite (top_blk 1); reflexivity).
  destruct (runs_out (isV k) (kT k) [] W (N.to_nat G - c) g (kT_ok k) NE OK eq_refl) as (d & D & Out).
  { rewrite LW. unfold Eh. cbn [hv length]. unfold child_collision.child_collision_stack.WP. lia. }
  rewrite LW in D, Out. unfold Eh in D. cbn [hv hc length] in D.
  exists (d + j). split; [lia|]. intros l n r. eapply evstep_progress_trans; [exact (Run l n r)|].
  replace (n + (d + j)) with (d + (j + n)) by lia. exact (Out l (j + n) r).
Qed.
(* A SIZE IS LOST. A register with a head digit whose gap is long enough leaves its count on the left and is the fresh register one size below. *)
(* Removing the head always adds 5*4^q to the represented value.
   The single gap below is what remains after writing the fresh word. *)
Definition bk q := (5*p4 q - Ew (wFresh (q-1)))%Z.
Lemma back_cost q : 2<=q ->
  bk q=(p4 (S q)+2*Z.of_nat q+8+Z.of_N (cellsW (wFresh (q-1))))%Z.
Proof.
  intro H. destruct (fresh_word (q-1) ltac:(lia)) as (_ & _ & _ & E).
  replace (S (q-1)) with q in E by lia. unfold bk. rewrite fourS. lia.
Qed.
Theorem backoff k h q Iv x G : 2 <= q -> Rep (k, [h], q, Iv) x G -> (8 * Z.of_nat q + 4 <= Z.of_N G)%Z -> (Iv + bk q <= 0)%Z ->
  let s := (k, [h], q, Iv) in let G' := Z.to_nat (- (Iv + bk q)) in
  forall l n r, exists X, 6 <= X /\
    cfgS s x l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k [0] (wFresh (q - 1)) (ls l [2; X]) 2 ([S0]^^G' *> r) /\
    (Z.of_nat X = Z.of_nat (n + clS s x) + Iv + Z.of_N G + p4 (S q) - 4 * Z.of_nat q + tofs k)%Z /\
    (X + 4) + 2 + cl k [0] (wFresh (q - 1)) + G' = n + clS s x + N.to_nat G.
Proof.
  intros Hq HR HL HB s G' l n r. unfold G'. rewrite (back_cost q Hq) in HB |- *.
  destruct (letters k [h] q Iv x G HR ltac:(lia)) as ([|h' [|? ?]] & w & c & j & LH & K & C & (NE & L & H & E) & Run & Cost); try discriminate LH.
  cbn [hok] in H. apply Nat.leb_le in H.
  destruct q as [|p]; [lia|]. replace (S p - 1) with p in * by lia. destruct (fresh_word p ltac:(lia)) as (_ & N & LF & _).
  pose proof (cl_offset k [h'] w (proj2 (Nat.leb_le _ _) H) NE) as C1. pose proof (cl_offset k [0] (wFresh p) eq_refl N) as C2. rewrite L in C1. rewrite LF in C2.
  cbn [hv hc] in *. fold s in Run, Cost. clear HR NE N LH.
  exists (Z.to_nat (Eh [h'] w + p4 (S (S p)) + Z.of_N (cellsW w) + Z.of_nat h' + 2 * Z.of_nat p + 10 + Z.of_nat (j + n))).
  assert (B0 : (0 <= Eh [h'] w + p4 (S (S p)) - Ew w)%Z) by (pose proof (four_pos (S (S p))); unfold Eh; rewrite L; clear - H H0; destruct h' as [|[|]]; cbn [hv]; lia).
  pose proof (Ew_lb w) as LB. pose proof (ix_ok w K) as [IX _]. pose proof (ix3 w) as I3. rewrite L in I3.
  split; [clear - IX I3 B0; lia|]. split; [|clear - E HB C IX I3 B0 C1 C2 Cost; lia].
  refine (evstep_trans _ _ _ _ (Run l n r) (progress_evstep _ _ _ (lose_size (isV k) (kT k) p h' w (j + n) (N.to_nat G - c) _ _ (kT_ok k) ltac:(clear - Hq; lia) H K L _ _ l r))); clear - E HB C IX I3 B0; lia.
Qed.
Local Open Scope Z_scope.
(* A register with a head digit, by its price Y. Only the number of the head digits counts, so the digit is always written as 1. *)
Definition priced k M Y : sst := (k, [1%nat], M, Y - 2 - p4 (S M)).
(* A REGISTER THAT STANDS in a gap, with P+1 pairs of digits. All that anyone reads of it are two numbers: its price y and the label X, which it leaves when it
   moves on. Its digits x, its count n and its gap G show no more than these two. Below zero the gap has room to bring the digits back to letters.
   C l R is the machine with the tape l on its left and R behind the gap. *)
Definition stands P y X (C : side -> side -> Q * tape) := let s := priced K1 (S P) y in exists x G n,
  Rep s x G /\ (y < 0 -> 8 * Z.of_nat (S P) + 4 <= Z.of_N G) /\ Z.of_nat (n + clS s x) + Z.of_N G = X - y + 4 * Z.of_nat P + 10 /\
  forall l R, C l R = cfgS s x l n ([S0]^^(N.to_nat G) *> R).
Lemma stands_two {P y X C} : stands P y X C -> 2 <= X.
Proof.
  intros (x & G & n & R & _ & E & _). destruct R as (_ & _ & _ & (_ & L & I) & V). pose proof (proj1 (sums _ I)) as V0. unfold val, fs, whole in V.
  change (clS _ x) with (rl (enc (2 :: fst x)%nat) + tlen t1)%nat in E. change (dig K1 x) with (fst x) in *. rewrite rl_enc in E. cbn [length dsum] in *. lia.
Qed.
